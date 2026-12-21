// SPDX-License-Identifier: GPL-2.0-only
// Test driver for selected functions from Linux stable v6.18.64.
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

static struct task_struct tasks[65];
static struct rq rq;
static struct cfs_rq *q=&rq.cfs;
int main(int argc, char **argv) {
    if (argc!=6) {fprintf(stderr,"arguments: peer_count peer_nice turns initial_half jitter\n");return 1;}
    int m=atoi(argv[1]),nice=atoi(argv[2]),count=atoi(argv[3]);
    int initial=atoi(argv[4]),jitter=atoi(argv[5]);
    assert(m>0 && m<=64 && nice>=0 && nice<=19 && count>0 && count<=200000);
    assert(sizeof(long)==8 && !sched_feat(HRTICK) && sched_feat(RUN_TO_PARITY));
    update_sysctl();
    assert(sysctl_sched_base_slice==2800000);
    for(int i=0;i<=m;i++){
        tasks[i].id=i;
        struct sched_entity *s=&tasks[i].se;
        int idx=20+(i?nice:0);
        s->load.weight=scale_load((unsigned long)sched_prio_to_weight[idx]);
        s->load.inv_weight=sched_prio_to_wmult[idx];
        place_entity(q,s,initial?ENQUEUE_INITIAL:0);
        assert(s->vruntime==0);
        s->on_rq=true;
        __enqueue_entity(q,s);
        q->nr_queued++;
        q->load.weight+=s->load.weight;
    }
    if(TICK_NSEC!=4000000UL)
        puts("tick,id,picked,resched,expired,k_vruntime_ns,zero_ns,key_ns,old_deadline,deadline,current_vruntime,vprot");
    else puts("turn,id,charge_ns,tail_ns,k_vruntime_ns,zero_ns,key_ns,stored_if_dequeued_ns,k_service_ns,peer_service_ns,min_peer_vruntime_ns,max_peer_vruntime_ns");
    u32 seed=19;
    for(int step=1;step<=count;step++){
        bool picking = !rq.curr || rq.scheduled;
        struct task_struct *winner=picking ? pick_task_fair(&rq) : rq.curr;
        if (picking) {
            assert(winner!=NULL && entity_eligible(q,&winner->se));
            for(int i=0;i<=m;i++){
                struct sched_entity *s=&tasks[i].se;
                if(entity_eligible(q,s)) assert(!entity_before(s,&winner->se));
            }
        }
        if(winner!=rq.curr){
            if(q->curr) put_prev_entity(q,q->curr);
            set_next_entity(q,&winner->se,true);
            rq.curr=winner;
        }
        assert(q->curr==&winner->se);
        rq.scheduled=false;
        seed=1664525U*seed+1013904223U;
        u64 charge=jitter?3800000U+seed%300001U:TICK_NSEC;
        u64 tail=jitter?seed%30001U:0;
        rq.clock+=charge-tail;
        u64 old_deadline=q->curr->deadline;
        entity_tick(q,q->curr,0);
        if(TICK_NSEC!=4000000UL){
            assert(!jitter);
            int renewed=(q->curr->deadline!=old_deadline);
            if(renewed) assert(rq.scheduled && !protect_slice(q->curr));
            struct sched_entity *k=&tasks[0].se;
            printf("%d,%d,%d,%d,%d,%"PRIu64",%"PRIu64",%"PRId64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64"\n",
                 step,winner->id,picking,rq.scheduled,renewed,k->vruntime,q->zero_vruntime,
                 entity_key(q,k),old_deadline,q->curr->deadline,q->curr->vruntime,q->curr->vprot);
            continue;
        }
        assert(rq.scheduled && !protect_slice(q->curr));
        struct sched_entity *k=&tasks[0].se;
        s64 key=entity_key(q,k),clip=entity_lag(q,k,q->zero_vruntime);
        u64 total=0,lo=UINT64_MAX,hi=0;
        for(int i=0;i<=m;i++){
            struct sched_entity *s=&tasks[i].se;
            total+=scale_load_down(s->load.weight)*s->vruntime;
            if(i) {lo=min(lo,s->vruntime); hi=max(hi,s->vruntime);}
        }
        assert(total/scale_load_down(q->load.weight)==q->zero_vruntime);
        printf("%d,%d,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRId64",%"PRId64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64"\n",
            step,winner->id,charge-tail,tail,k->vruntime,q->zero_vruntime,key,clip,
            k->sum_exec_runtime,rq.clock-k->sum_exec_runtime,lo,hi);
        // The next pick_task_fair charges any remaining time via update_curr.
        rq.clock+=tail;
    }
}
