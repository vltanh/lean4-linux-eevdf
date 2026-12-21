// SPDX-License-Identifier: GPL-2.0-only
// Two equal tasks. Tick, block and wake events at supplied clock readings.
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdbool.h>
#include <stdlib.h>
#include <inttypes.h>
#include <assert.h>
#define container_of(p,t,m) ((t*)((char*)(p)-offsetof(t,m)))
#define EXPORT_SYMBOL(f)
#define unlikely(x) (x)
#define likely(x) (x)
#define READ_ONCE(x) (x)
#define WRITE_ONCE(x,y) ((x)=(y))
#define rcu_assign_pointer(x,y) ((x)=(y))
#define rcu_dereference_raw(x) (x)
#include "selected.h"
static struct task_struct k,b;
static struct cfs_rq *q=&cpu.cfs;
static u64 T=4000000, R=2800000;
static int dequeue_entities(struct rq *rq,struct sched_entity *s,int flags){
    assert(rq==&cpu && s==&b.se && flags==(DEQUEUE_SLEEP|DEQUEUE_DELAYED));
    assert(s->sched_delayed && entity_eligible(q,s));
    assert(dequeue_entity(q,s,flags));
    assert(!s->on_rq && !s->sched_delayed && !s->vlag);
    q->h_nr_runnable--;
    removals++;
    return 1;
}
static void pick(struct task_struct *expected){
    struct task_struct *next=pick_task_fair(&cpu);
    assert(next==expected);
    if(next!=cpu.curr){
        if(q->curr) put_prev_entity(q,q->curr);
        set_next_entity(q,&next->se,true);
        cpu.curr=cpu.donor=next;
    }
    cpu.scheduled=false;
}
static void tick(u64 t,struct task_struct *expected){
    assert(t>cpu.clock && t%T==0);
    cpu.clock=t;
    entity_tick(q,q->curr,0);
    if(cpu.scheduled) pick(expected);
    assert(cpu.curr==expected);
}
static void wake(u64 t,bool immediate){
    assert(cpu.curr==&k && t>cpu.clock && !cpu.scheduled);
    cpu.clock=t;
    if(b.se.sched_delayed) requeue_delayed_entity(&b.se);
    else {
        assert(!b.se.on_rq && b.se.vlag==0);
        enqueue_entity(q,&b.se,ENQUEUE_WAKEUP);
        q->h_nr_runnable++;
    }
    check_preempt_wakeup_fair(&cpu,&b,0);
    assert(cpu.scheduled==immediate);
    assert(k.se.vruntime==b.se.vruntime && q->h_nr_runnable==2);
    if(immediate) {
        assert(k.se.deadline==b.se.deadline && !protect_slice(&k.se));
        pick(&b);
    } else assert(k.se.deadline<b.se.deadline);
}
static void block(u64 t){
    assert(cpu.curr==&b && t>cpu.clock);
    cpu.clock=t;
    assert(!dequeue_entity(q,&b.se,DEQUEUE_SLEEP));
    assert(b.se.sched_delayed && !entity_eligible(q,&b.se));
    pick(&k);
    assert(q->h_nr_runnable==1);
}
int main(int argc,char **argv){
    assert(argc==5);
    int mode=atoi(argv[1]), n=atoi(argv[2]);
    u64 phase=strtoull(argv[3],NULL,10), burst=strtoull(argv[4],NULL,10);
    assert(n>0 && n<=100000 && T==TICK_NSEC && sizeof(long)==8);
    assert(sched_feat(DELAY_DEQUEUE) && sched_feat(DELAY_ZERO) && !sched_feat(HRTICK));
    assert(sched_feat(RUN_TO_PARITY) && !sched_feat(NEXT_BUDDY));
    update_sysctl();
    assert(sysctl_sched_base_slice==R);
    k.se.load.weight=b.se.load.weight=scale_load(1024);
    k.se.load.inv_weight=b.se.load.inv_weight=4194304;
    enqueue_entity(q,&k.se,0);
    q->h_nr_runnable=1;
    if(mode==3){
        // One tiny job, then a larger one. Only the second job is
        // backlogged in GPS during the final two B grants.
        u64 e=burst;
        assert(n==1 && e>0 && !(e%2) && e<phase && phase<T-R);
        enqueue_entity(q,&b.se,ENQUEUE_WAKEUP);
        q->h_nr_runnable++;
        pick(&k);
        tick(T,&b);
        cpu.clock=T+e;
        assert(dequeue_entity(q,&b.se,DEQUEUE_SLEEP));
        q->h_nr_runnable--;
        assert(!b.se.on_rq && b.se.vlag==(s64)((T-e)/2));
        pick(&k);
        tick(2*T,&k);
        cpu.clock=2*T+phase;
        enqueue_entity(q,&b.se,ENQUEUE_WAKEUP);
        q->h_nr_runnable++;
        assert(b.se.vruntime+T-e==k.se.vruntime);
        check_preempt_wakeup_fair(&cpu,&b,0);
        assert(cpu.scheduled);
        pick(&b);
        tick(3*T,&b);
        assert(b.se.vruntime+phase-e==k.se.vruntime);
        tick(4*T,&k);
        u64 K=k.se.sum_exec_runtime, B=b.se.sum_exec_runtime;
        assert(K==2*T+phase-e && B==e+2*T-phase && K+B==4*T);
        printf("3,1,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",0\n",
               phase,e,cpu.clock,K,B,T,2*T-phase);
        return 0;
    }
    pick(&k);
    u64 joint=0;
    if(mode==1){
        assert(phase>R && phase<T && burst==T);
        for(int i=0;i<n;i++){
            u64 a=2*T*i;
            wake(a+phase,true);
            tick(a+T,&b);
            block(a+phase+T);
            tick(a+2*T,&k);
            assert(b.se.sched_delayed && !removals);
            assert(k.se.vruntime==(i+1)*T && b.se.vruntime==(i+1)*T+phase);
        }
    } else {
        assert(mode==2 && phase>0 && phase<R && T-phase<burst && burst<T);
        assert(T-burst<R && burst*2>2*T-phase);
        for(int i=0;i<n;i++){
            u64 a=3*T*i;
            wake(a+phase,false);
            joint+=T-phase;
            tick(a+T,&b);
            assert(!entity_eligible(q,&k.se));
            block(a+T+burst);
            tick(a+2*T,&k);
            assert(b.se.sched_delayed);
            tick(a+3*T,&k);
            assert(!b.se.on_rq && removals==(unsigned)i+1);
            assert(k.se.vruntime==(i+1)*(3*T-burst));
        }
    }
    u64 B=b.se.sum_exec_runtime, K=k.se.sum_exec_runtime;
    assert(B==n*burst && B+K==cpu.clock);
    printf("%d,%d,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%u\n",
           mode,n,phase,burst,cpu.clock,K,B,joint,B-joint,removals);
}
