// All children inherit the parent's entire affinity mask. Only read access
// to affinity, scheduling attributes and statistics. No busy observer.
#define _GNU_SOURCE
#include <assert.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <sched.h>
#include <unistd.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <fcntl.h>
typedef long long ll;
enum { LIMIT=150, SECS=100 };
struct mark {ll wall,service,stop,migrations,voluntary,prio,policy,weight,slice;int cpu;};
static struct mark (*data)[SECS+1];
static cpu_set_t mask;
static ll ns(clockid_t c){
    struct timespec t;
    assert(!clock_gettime(c,&t));
    return (ll)t.tv_sec*1000000000+t.tv_nsec;
}
static ll field(const char *buf,const char *key){
    const char *p=strstr(buf,key);
    assert(p);
    p=strchr(p,':'); assert(p);
    return strtoll(p+1,NULL,10);
}
static void record(struct mark *m,ll start,int fd){
    cpu_set_t seen;
    m->wall=ns(CLOCK_MONOTONIC)-start;
    m->service=ns(CLOCK_THREAD_CPUTIME_ID);
    m->cpu=sched_getcpu();
    m->stop=ns(CLOCK_MONOTONIC)-start;
    char buf[16384];
    ssize_t len=pread(fd,buf,sizeof(buf)-1,0);
    assert(len>0);
    buf[len]=0;
    m->migrations=field(buf,"se.nr_migrations");
    m->voluntary=field(buf,"nr_voluntary_switches");
    m->prio=field(buf,"\nprio ");
    m->policy=field(buf,"\npolicy ");
    m->weight=field(buf,"se.load.weight");
    m->slice=field(buf,"se.slice ");
    assert(!sched_getaffinity(0,sizeof(seen),&seen) && CPU_EQUAL(&seen,&mask));
}
static void worker(int id,ll start,int duration){
    alarm(duration+8);
    int fd=open("/proc/self/sched",O_RDONLY);
    assert(fd>=0);
    volatile unsigned long acc=(unsigned long)id+1;
    for(int i=-1;i<=duration;i++){
        ll goal=start+(i<0?-500000000LL:i*1000000000LL);
        do {
            for(int j=0;j<2048;j++)acc=acc*1664525+1013904223;
        }while(ns(CLOCK_MONOTONIC)<goal);
        record(&data[id][i<0?0:i],start,fd);
    }
    // Keep the population intact at all earlier common endpoints.
    while(ns(CLOCK_MONOTONIC)<start+duration*1000000000LL+150000000LL)
        for(int j=0;j<2048;j++)acc=acc*1664525+1013904223;
    _exit(0);
}
int main(int argc,char **argv){
    assert(argc==3);
    int n=atoi(argv[1]),duration=atoi(argv[2]);
    assert(n>1 && n<=LIMIT && duration>0 && duration<=SECS);
    assert(!sched_getaffinity(0,sizeof(mask),&mask));
    data=mmap(NULL,n*sizeof(*data),PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0);
    assert(data!=MAP_FAILED);
    ll start=ns(CLOCK_MONOTONIC)+1000000000LL;
    for(int i=0;i<n;i++){
        pid_t pid=fork();
        assert(pid>=0);
        if(!pid)worker(i,start,duration);
    }
    for(int i=0;i<n;i++){
        int st;
        assert(wait(&st)>0 && WIFEXITED(st) && !WEXITSTATUS(st));
    }
    printf("worker,second,wall_ns,service_ns,stop_ns,cpu,migrations,voluntary,priority,policy,weight,slice,allowed\n");
    for(int i=0;i<n;i++)for(int s=0;s<=duration;s++){
        struct mark m=data[i][s];
        printf("%d,%d,%lld,%lld,%lld,%d,%lld,%lld,%lld,%lld,%lld,%lld,%d\n",
           i,s,m.wall,m.service,m.stop,m.cpu,m.migrations,m.voluntary,
           m.prio,m.policy,m.weight,m.slice,CPU_COUNT(&mask));
    }
}
