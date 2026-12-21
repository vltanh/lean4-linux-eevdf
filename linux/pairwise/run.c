// SPDX-License-Identifier: GPL-2.0-only
// Selected fair-class paths. No kernel writes or loadable modules.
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
static struct rq second;
static struct task_struct jobs[3];
static struct cfs_rq children[2];
static struct sched_entity parent[2];
static struct task_group groups[2];
static const u64 T=4000000,R=2800000;
static int dequeue_entities(struct rq *r,struct sched_entity *s,int f){abort();}
static void task(struct task_struct *t,struct cfs_rq *q,int id,int nice,struct sched_entity *p){
    t->id=id;
    t->sched_class=&fair_sched_class;
    t->se.load.weight=scale_load((unsigned long)sched_prio_to_weight[nice+20]);
    t->se.load.inv_weight=sched_prio_to_wmult[nice+20];
    t->se.home=q;
    t->se.parent=p;
    t->se.depth=p?1:0;
    enqueue_entity(q,&t->se,0);
}
static void start(struct rq *r,struct task_struct *t){
    assert(!r->curr && pick_task_fair(r)==t);
    for(struct sched_entity *s=&t->se;s;s=s->parent)
        set_next_entity(s->home,s,true);
    r->curr=r->donor=t;
    r->scheduled=false;
}
static void choose(struct rq *r){
    assert(r->scheduled);
    struct task_struct *t=pick_next_task_fair(r,r->curr,NULL);
    assert(t);
    r->curr=r->donor=t;
    r->scheduled=false;
}
static void tick(struct rq *r,u64 t){
    assert(r->curr && t>r->clock && t%T==0);
    r->clock=t;
    task_tick_fair(r,r->curr,0);
    if(r->scheduled)choose(r);
}
// Model a save/restore when the affinity mask is set. Then invoke the
// non-sleep dequeue and migrated enqueue for an off-CPU queued task.
static void save_mask(struct rq *r,struct task_struct *t){
    struct sched_entity *s=&t->se;
    bool current=r->curr==t;
    assert(dequeue_entity(&r->cfs,s,0));
    if(current)put_prev_entity(&r->cfs,s);
    enqueue_entity(&r->cfs,s,0);
    if(current)set_next_entity(&r->cfs,s,false);
}
static s64 move(struct rq *a,struct rq *b,struct task_struct *t,u64 clock){
    a->clock=b->clock=clock;
    save_mask(a,t);
    if(a->curr==t){
        // A stopper has taken over this CPU, no further fair service.
        put_prev_entity(&a->cfs,&t->se);
        a->curr=a->donor=NULL;
    }
    struct sched_entity *s=&t->se;
    assert(dequeue_entity(&a->cfs,s,0));
    assert(s->rel_deadline);
    s64 saved=s->vlag;
    s->home=&b->cfs;
    enqueue_entity(&b->cfs,s,ENQUEUE_MIGRATED);
    assert(!s->rel_deadline);
    if(!b->curr)start(b,t);
    else {
        check_preempt_wakeup_fair(b,t,0);
        assert(!b->scheduled);
    }
    return saved;
}
static void migration(u64 n,u64 e,u64 p,bool sparse){
    struct task_struct *k=&jobs[0],*b=&jobs[1];
    assert(1200000<e && e<p && p<R && !(e%2) && !(p%2));
    task(k,&cpu.cfs,0,0,NULL);
    task(b,&cpu.cfs,1,0,NULL);
    start(&cpu,k);
    u64 h=0;
    for(u64 i=0;i<n;i++){
        assert(cpu.curr==k && !second.curr);
        s64 saved=move(&cpu,&second,b,h+e);
        assert(saved==(i?-(s64)((p-e)/2):(s64)e/2));
        assert(b->se.deadline-b->se.vruntime==R);
        assert(k->se.deadline-k->se.vruntime==R-e);
        tick(&cpu,h+T);
        tick(&second,h+T);
        assert(move(&second,&cpu,b,h+T+p)==0);
        assert(b->se.vruntime==k->se.vruntime);
        assert(k->se.deadline-k->se.vruntime==R-p);
        assert(b->se.deadline-b->se.vruntime==R);
        tick(&cpu,h+2*T);
        assert(cpu.curr==b && !entity_eligible(&cpu.cfs,&k->se));
        tick(&cpu,h+3*T);
        assert(cpu.curr==k && !entity_eligible(&cpu.cfs,&b->se));
        h+=3*T;
        if(sparse){
            for(u64 j=0;j<i;j++){
                tick(&cpu,h+T);
                assert(cpu.curr==b && !entity_eligible(&cpu.cfs,&k->se));
                tick(&cpu,h+2*T);
                assert(cpu.curr==k && !entity_eligible(&cpu.cfs,&b->se));
                h+=2*T;
            }
        }
        assert(k->se.sum_exec_runtime==(i+1)*2*T+(sparse?i*(i+1)/2*T:0));
        assert(b->se.sum_exec_runtime==k->se.sum_exec_runtime+(i+1)*(p-e));
        assert(b->se.vruntime-k->se.vruntime==p);
    }
    printf("%s,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64"\n",
           sparse?"sparse":"move",n,e,p,k->se.sum_exec_runtime,b->se.sum_exec_runtime);
}
static void aligned(u64 n){
    struct task_struct *k=&jobs[0],*b=&jobs[1];
    task(k,&cpu.cfs,0,0,NULL);
    task(b,&second.cfs,1,0,NULL);
    start(&cpu,k);
    start(&second,b);
    for(u64 i=0;i<n;i++){
        u64 base=2*i*T;
        tick(&cpu,base+T);
        tick(&second,base+T);
        save_mask(&second,b);
        put_prev_entity(&second.cfs,&b->se);
        second.curr=second.donor=NULL;
        assert(dequeue_entity(&second.cfs,&b->se,0) && !b->se.vlag);
        b->se.home=&cpu.cfs;
        enqueue_entity(&cpu.cfs,&b->se,ENQUEUE_MIGRATED);
        assert(b->se.vruntime==k->se.vruntime && b->se.deadline==k->se.deadline);
        assert(!protect_slice(&k->se));
        check_preempt_wakeup_fair(&cpu,b,0);
        choose(&cpu);
        assert(cpu.curr==b);
        tick(&cpu,base+2*T);
        assert(cpu.curr==k && b->se.vruntime-k->se.vruntime==T);
        assert(move(&cpu,&second,b,base+2*T)==-(s64)T/2);
        assert(k->se.sum_exec_runtime==(i+1)*T && b->se.sum_exec_runtime==(i+1)*2*T);
    }
    printf("aligned,%"PRIu64",0,0,%"PRIu64",%"PRIu64"\n",n,
           k->se.sum_exec_runtime,b->se.sum_exec_runtime);
}
static void hierarchy(u64 n,u64 small,u64 big){
    struct cfs_rq *q=&cpu.cfs;
    for(int i=0;i<2;i++){
        struct cfs_rq *child=&children[i];
        child->owner=&cpu;
        child->tg=&groups[i];
        groups[i].shares=scale_load(sched_weight_from_cgroup(i?big:small));
        struct sched_entity *s=&parent[i];
        s->home=q;s->child=child;
        s->custom_slice=true;s->slice=R;
        task(&jobs[i],child,i,0,s);
        if(i)task(&jobs[2],child,2,0,s);
        s->load.weight=calc_group_shares(child);
        assert(s->load.weight==groups[i].shares);
        enqueue_entity(q,s,0);
    }
    start(&cpu,pick_task_fair(&cpu));
    s64 least[2]={0,0},greatest[2]={0,0};
    for(u64 j=1;j<=n;j++){
        tick(&cpu,j*T);
        if(small==4750 && big==9500){
            s64 k=jobs[0].se.sum_exec_runtime/T;
            s64 b=jobs[1].se.sum_exec_runtime/T,c=jobs[2].se.sum_exec_runtime/T;
            s64 gap=42104*(b+c)-84210*k;
            assert(-84210<gap && gap<=42104);
            assert(c<=b && b<=c+1);
            for(int z=0;z<2;z++){
                s64 score=42104*(z?c:b)-42105*k;
                if(score<least[z])least[z]=score;
                if(score>greatest[z])greatest[z]=score;
            }
        }
        for(int i=0;i<2;i++){
            struct sched_entity *s=&parent[i];
            assert(s->sum_exec_runtime==jobs[i].se.sum_exec_runtime+(i?jobs[2].se.sum_exec_runtime:0));
            assert(s->vruntime==s->sum_exec_runtime/T*calc_delta_fair(T,s));
        }
    }
    if(small==4750 && big==9500 && n>=126314){
        assert(least[0]==-42104 && greatest[0]==42104);
        assert(least[1]==-63156 && greatest[1]==21052);
    }
    printf("groups,%"PRIu64",%"PRIu64",%"PRIu64,n,small,big);
    for(int i=0;i<2;i++)
        printf(",%lu,%"PRIu64,scale_load_down(parent[i].load.weight),calc_delta_fair(T,&parent[i]));
    for(int i=0;i<3;i++)printf(",%"PRIu64,jobs[i].se.sum_exec_runtime/T);
    puts("");
}
static void flat(u64 n,int a,int b,int split){
    assert(-20<=a && a<=19 && -20<=b && b<=19);
    task(&jobs[0],&cpu.cfs,0,a,NULL);
    task(&jobs[1],&cpu.cfs,1,b,NULL);
    start(&cpu,pick_task_fair(&cpu));
    for(u64 j=1;j<=n;j++){
        struct sched_entity *s=&cpu.curr->se,*other=&jobs[1-cpu.curr->id].se;
        assert(s->vruntime<=other->vruntime);
        if(split && cpu.curr==&jobs[1]){
            assert(split>0 && split<R);
            cpu.clock=(j-1)*T+split;
            update_curr(&cpu.cfs);
            assert(s->vruntime<s->deadline);
        }
        tick(&cpu,j*T);
    }
    printf("pair,%"PRIu64",%d,%d,%d",n,a,b,split);
    for(int i=0;i<2;i++)printf(",%"PRIu64,jobs[i].se.sum_exec_runtime/T);
    puts("");
}
int main(int argc,char **argv){
    cpu.cfs.owner=&cpu;
    second.cfs.owner=&second;
    update_sysctl();
    assert(sysctl_sched_base_slice==R && T==TICK_NSEC && !sched_feat(HRTICK));
    assert(sched_feat(PLACE_REL_DEADLINE) && sched_feat(PLACE_LAG));
    if(argc==1){
        for(int i=0;i<40;i++){
            struct sched_entity s={0};
            s.load.weight=scale_load((unsigned long)sched_prio_to_weight[i]);
            s.load.inv_weight=sched_prio_to_wmult[i];
            printf("%d,%d,%u,%"PRIu64",%"PRIu64"\n",i-20,sched_prio_to_weight[i],
                   s.load.inv_weight,calc_delta_fair(T,&s),calc_delta_fair(R,&s));
        }
        return 0;
    }
    assert(argc==5);
    u64 n=strtoull(argv[2],NULL,10);
    assert(n>0 && n<=100000000);
    switch(argv[1][0]){
    case 'm':migration(n,atoi(argv[3]),atoi(argv[4]),false);break;
    case 's':assert(n<=10000);migration(n,atoi(argv[3]),atoi(argv[4]),true);break;
    case 'a':aligned(n);break;
    case 'h':hierarchy(n,atoi(argv[3]),atoi(argv[4]));break;
    case 'f':flat(n,atoi(argv[3]),atoi(argv[4]),0);break;
    case 't':flat(n,atoi(argv[3]),atoi(argv[3]),atoi(argv[4]));break;
    default:abort();
    }
    return 0;
}
