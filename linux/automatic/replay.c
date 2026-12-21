// SPDX-License-Identifier: GPL-2.0-only
// Two equal non-SMT CPUs, one ordinary fair queue per CPU. All calls to
// destination selection are WF_FORK with a brand new nice-0 child.
#include <stdint.h>
#include <stdlib.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include <stdbool.h>
#include <assert.h>
typedef uint64_t u64;
typedef int64_t s64;
typedef uint32_t u32;
#define __maybe_unused
#define fallthrough __attribute__((fallthrough))
#define min(a,b) ((a)<(b)?(a):(b))
#define max(a,b) ((a)>(b)?(a):(b))
#define max_t(t,a,b) max((t)(a),(t)(b))
#define likely(a) (a)
#define unlikely(a) (a)
#define READ_ONCE(a) (a)
#define WRITE_ONCE(a,b) ((a)=(b))
#define rcu_dereference(a) NULL
#define div_u64(a,b) ((a)/(b))
#define mul_u64_u32_shr(x,y,z) ((u64)(((__uint128_t)(x)*(y))>>(z)))
#define SCHED_CAPACITY_SHIFT 10
#define SCHED_CAPACITY_SCALE 1024UL
#define NICE_0_LOAD 1048576UL
#define scale_load_down(x) ((x)>>10)
struct sched_avg {u64 last_update_time,load_sum,runnable_sum;u32 util_sum,period_contrib;unsigned long load_avg,runnable_avg,util_avg;};
struct load_weight {unsigned long weight;};
struct cfs_rq {unsigned long h_load;struct sched_avg avg; struct load_weight load; unsigned h_nr_runnable; void *curr;};
struct rq {struct cfs_rq cfs; unsigned nr_running; unsigned long misfit_task_load;};
static struct rq machines[2];
struct sched_entity {int on_rq;struct sched_avg avg; struct load_weight load; struct cfs_rq *home;};
struct task_struct {struct sched_entity se; const int *sched_class;};
#define entity_is_task(s) true
#define se_weight(s) scale_load_down((s)->load.weight)
#define cfs_rq_of(s) ((s)->home)
#define arch_scale_cpu_capacity(c) 1024L
static const int fair_sched_class=1;
#define cfs_rq_clock_pelt(q) (abort(),0)
#define add_tg_cfs_propagate(...) ((void)0)
#define cfs_rq_util_change(...) ((void)0)
#define trace_pelt_cfs_tp(...) ((void)0)
struct capacity {unsigned long capacity,min_capacity,max_capacity; int imbalance;};
struct sched_group {struct sched_group *next;struct capacity *sgc;int id,group_weight,cores,flags;};
struct sched_domain {struct sched_group *groups;void *parent;int flags;unsigned imbalance_pct,balance_interval,busy_factor;};
struct lb_env {struct sched_domain *sd;int dst_cpu,migration_type,idle,dst_core_idle,fbq_type;long imbalance;};
#define SD_ASYM_CPUCAPACITY 1
#define SD_SHARE_LLC 2
#define SD_SHARE_CPUCAPACITY 4
#define SD_PREFER_SIBLING 8
#define SD_NUMA 16
#define CPU_NEWLY_IDLE 2
#define sched_group_span(g) ((g)->id)
#define for_each_cpu_and(i,g,mask) for(i=(g);i==(g);++i)
#define cpumask_intersects(x,y) true
#define cpumask_test_cpu(c,g) ((c)==(g))
#define cpu_rq(i) (&machines[i])
#define cpu_load(r) ((r)->cfs.avg.load_avg)
#define cpu_runnable(r) ((r)->cfs.avg.runnable_avg)
#define cpu_util_cfs(i) min(1024UL,machines[i].cfs.avg.util_avg)
#define cpu_load_without(r,p) cpu_load(r)
#define cpu_runnable_without(r,p) cpu_runnable(r)
#define cpu_util_without(i,p) cpu_util_cfs(i)
#define task_running_on_cpu(i,p) 0
#define idle_cpu(i) (!machines[i].nr_running)
#define idle_cpu_without(i,p) idle_cpu(i)
#define cpu_overutilized(i) (cpu_util_cfs(i)>819)
#define lsub_positive(ptr,n) (*(ptr)-=min(*(ptr),(n)))
#define sched_group_cookie_match(...) true
#define sched_reduced_capacity(...) false
#define sched_group_asym(...) false
#define smt_balance(...) false
#define smt_vs_nonsmt_groups(...) false
#define sched_asym_prefer(...) false
#define task_fits_cpu(...) true
#define capacity_greater(...) false
#define sched_smt_active() false
#define is_core_idle(...) true
#define time_after_eq(...) true
#define update_group_capacity(...) ((void)0)
#define fbq_classify_group(...) 0
#define set_rd_overloaded(...) ((void)0)
#define set_rd_overutilized(...) ((void)0)
#define update_idle_cpu_scan(...) ((void)0)
#define is_rd_overutilized(...) true
#define BITS_PER_TYPE(t) (8*sizeof(t))
#define min_t(t,a,b) min((t)(a),(t)(b))
#define msecs_to_jiffies(i) (((i)+3)/4)
#define clamp(a,b,c) min(c,max(a,b))
#define max_load_balance_interval 50UL
#define cfs_se_util_change(...) ((void)0)
#define trace_pelt_se_tp(...) ((void)0)
#define se_runnable(s) ((s)->on_rq)
#define sub_positive(ptr,v) (*(ptr)-=min(*(ptr),(v)))
#define add_positive(ptr,v) (*(ptr)+=(v))
#define cfs_rq_load_avg(q) ((q)->avg.load_avg)
#define task_cfs_rq(p) ((p)->se.home)
#define update_cfs_rq_h_load(q) ((q)->h_load=(q)->avg.load_avg)
#define div64_ul(a,b) ((a)/(b))
#include "selected.h"

static struct capacity capacity={1024,1024,1024,0};
static struct sched_group g[2]={
  {.id=0,.next=&g[1],.sgc=&capacity,.group_weight=1,.cores=1},
  {.id=1,.next=&g[0],.sgc=&capacity,.group_weight=1,.cores=1}};
static struct sched_domain sd={.flags=SD_SHARE_LLC,.imbalance_pct=117};
static u64 clock_ns;
static unsigned occupancy(int c){return machines[c].nr_running;}
static void advance(u64 interval){
    clock_ns+=interval;
    for(int c=0;c<2;c++){
        struct cfs_rq *q=&machines[c].cfs;
        __update_load_avg_cfs_rq(clock_ns,q);
        struct sched_avg *sa=&q->avg;
        s64 divisor=get_pelt_divider(sa);
        s64 w=1024L*occupancy(c);
        assert(llabs((s64)sa->load_sum-divisor*w)<=48*w);
        assert(llabs((s64)sa->load_avg-w)<=1+occupancy(c));
    }
}
static int attach(int parent){
    struct task_struct p={.sched_class=&fair_sched_class,.se.load.weight=NICE_0_LOAD};
    init_entity_runnable_average(&p.se);
    int dst=0;
    if(parent>=0){
        sd.groups=&g[parent];
        struct sched_group *dest=sched_balance_find_dst_group(&sd,&p,parent);
        dst=dest?dest->id:parent;
    }
    struct cfs_rq *q=&machines[dst].cfs;
    p.se.home=q;
    post_init_entity_util_avg(&p);
    attach_entity_load_avg(q,&p.se);
    q->load.weight+=NICE_0_LOAD;
    q->h_nr_runnable=++machines[dst].nr_running;
    q->curr=q;
    return dst;
}
static bool pull(int c){
    sd.groups=&g[c];
    struct lb_env env={.dst_cpu=c,.sd=&sd,.idle=0};
    return sched_balance_find_src_group(&env)!=NULL;
}
static void check_pair(int n,int phase,int step){
    memset(machines,0,sizeof machines);
    clock_ns=0;
    advance(1048576+1024*phase);
    assert(attach(-1)==0);
    advance(600000000);
    assert(attach(0)==1);
    for(int j=0;j<160;j++){
        advance(4000000);
        assert(!pull(0) && !pull(1));
    }
    for(int j=2;j<n;j++){
        advance(step);
        unsigned x=occupancy(0),y=occupancy(1);
        assert(cpu_util_cfs(0)>=1022 && cpu_util_cfs(1)>=1022);
        assert(attach(0)==(100*x>117*y));
    }
    assert(occupancy(0)==(n==13?7:14) && occupancy(1)==(n==13?6:12));
    for(int i=0;i<4096;i++){
        // Include within-segment calls and crossings at a variety of offsets.
        advance((i%31)==0 ? (u64)step : 4000000+(i%17)*1024);
        for(int c=0;c<2;c++){
            assert(cpu_util_cfs(c)>=1022);
            assert(!pull(c));
        }
    }
}
#include "rotation.h"
int main(void){
    for(int init=8;init<=20;init+=2){
        for(int lag=1500000;lag<=2500000;lag+=250000)
            rotation(init,lag);
    }
    printf("35 timing cases, budget %d..%d, minimum margin %d, minimum receiving utilization %d\n",
           min_imb,max_imb,min_margin,min_util);
    for(int n=13;n<=26;n+=13){
        for(int i=0;i<1024;i++){
            check_pair(n,i,10000+1024*(i%32));
        }
        printf("workers=%d split=%d+%d phases=1024 post_burst_checks=%d\n",
               n,n==13?7:14,n==13?6:12,1024*4096*2);
    }
    // Boundary controls. The test can also return a real source.
    for(int small=2;small<=12;small++){
        memset(machines,0,sizeof machines);
        machines[0].cfs.h_nr_runnable=machines[0].nr_running=small;
        machines[1].cfs.h_nr_runnable=machines[1].nr_running=small+1;
        for(int c=0;c<2;c++){
            struct sched_avg *a=&machines[c].cfs.avg;
            a->util_avg=1024;
            a->runnable_avg=a->load_avg=1024*(small+c);
        }
        bool move=pull(0);
        assert(move==(small<6) && !pull(1));
        printf("%d+%d eligible_source=%d\n",small,small+1,move);
    }
}
