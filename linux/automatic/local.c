// SPDX-License-Identifier: GPL-2.0-only
// Check the EEVDF side of the balance output independently of PELT.
#include <string.h>
#define num_online_cpus() 2
#define main previous_study
#include "../pairwise/run.c"
#undef main

static void phase(int init,int lag){
    memset(&cpu,0,sizeof(cpu));memset(&second,0,sizeof(second));
    memset(jobs,0,sizeof jobs);
    struct rq *r[]={&cpu,&second};
    for(int c=0;c<2;c++)r[c]->cfs.owner=r[c];
    update_sysctl();
    assert(sysctl_sched_base_slice==1400000 && !sched_feat(HRTICK));
    assert(sched_feat(PLACE_LAG) && sched_feat(PLACE_REL_DEADLINE));
    task(&jobs[1],&cpu.cfs,1,0,NULL);
    start(&cpu,&jobs[1]);
    task(&jobs[2],&second.cfs,2,0,NULL);
    start(&second,&jobs[2]);
    struct task_struct *x=&jobs[0];
    struct sched_entity *s=&x->se;
    x->sched_class=&fair_sched_class;
    s->home=&cpu.cfs;s->load.weight=NICE_0_LOAD;
    cpu.clock=T-lag;
    enqueue_entity(&cpu.cfs,s,ENQUEUE_INITIAL);
    assert(s->deadline-s->vruntime==700000);
    check_preempt_wakeup_fair(&cpu,x,WF_FORK);
    assert(!cpu.scheduled);
    tick(&cpu,T);tick(&second,T);
    int h=0,count=0;
    for(int i=1;i<=init+22*(199+2048);i++){
        assert(r[h]->curr==((i%2)?x:&jobs[h+1]));
        assert(r[1-h]->curr==&jobs[2-h]);
        for(int c=0;c<2;c++){
            r[c]->clock=(i+1)*T;
            task_tick_fair(r[c],r[c]->curr,0);
        }
        if((i+22-init)%22==15 || (i+22-init)%22==0){
            struct sched_entity *queued=(i%2)?&jobs[h+1].se:s;
            assert(entity_eligible(&r[h]->cfs,queued));
            assert(r[h]->clock-queued->exec_start>=500000);
        }
        if((i+22-init)%22==0){
            assert(r[h]->curr!=x && r[h]->scheduled && !r[1-h]->scheduled);
            assert(dequeue_entity(&r[h]->cfs,s,0));
            assert(s->rel_deadline && s->vlag==lag/2 && s->deadline==1400000);
            s->home=&r[1-h]->cfs;
            enqueue_entity(s->home,s,ENQUEUE_MIGRATED);
            assert(s->vruntime+lag==r[1-h]->curr->se.vruntime);
            check_preempt_wakeup_fair(r[1-h],x,0);
            assert(r[1-h]->scheduled);
            count++;h=1-h;
        }
        for(int c=0;c<2;c++)if(r[c]->scheduled)choose(r[c]);
    }
    assert(count==2248);
    assert(s->sum_exec_runtime==(init/2+22*2247/2)*T);
    if(init!=16)return;
    assert(jobs[1].se.sum_exec_runtime==(37089+1)*T);
    assert(jobs[2].se.sum_exec_runtime==(37086+1)*T);
}
int main(void){
    for(int init=8;init<=20;init+=2)
        for(int lag=1500000;lag<=2500000;lag+=250000)phase(init,lag);
    puts("EEVDF verified each running identity, eligibility, transfer and preemption in all 35 cases.");
}
