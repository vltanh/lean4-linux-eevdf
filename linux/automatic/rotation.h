// SPDX-License-Identifier: GPL-2.0-only
// Balance clocks are advanced from the kernel's busy interval. The source
// group, requested imbalance, PELT arithmetic and hierarchical task loads
// come from the extracted code. Test the two-grant induction concurrently.
static struct task_struct tasks[3];
static int running[2],due[2],interval[2],fail[2];
static void add_worker(int id,int cpu,bool spawn){
    struct task_struct *p=&tasks[id];
    p->sched_class=&fair_sched_class;
    p->se.load.weight=NICE_0_LOAD;
    init_entity_runnable_average(&p->se);
    if(spawn){
        sd.groups=&g[0];
        struct sched_group *target=sched_balance_find_dst_group(&sd,p,0);
        assert((target?target->id:0)==cpu);
    }
    struct cfs_rq *q=&machines[cpu].cfs;
    p->se.home=q;
    post_init_entity_util_avg(p);
    attach_entity_load_avg(q,&p->se);
    p->se.on_rq=1;
    if(!occupancy(cpu)){q->curr=&p->se;running[cpu]=id;}
    q->load.weight+=NICE_0_LOAD;
    q->h_nr_runnable=++machines[cpu].nr_running;
}
static void change(int id,int dst){
    struct sched_entity *s=&tasks[id].se;
    struct cfs_rq *old=s->home,*q=&machines[dst].cfs;
    detach_entity_load_avg(old,s);
    old->load.weight-=NICE_0_LOAD;
    old->h_nr_runnable=--machines[1-dst].nr_running;
    s->home=q;
    attach_entity_load_avg(q,s);
    q->load.weight+=NICE_0_LOAD;
    q->h_nr_runnable=++machines[dst].nr_running;
}
static void charge(u64 amount){
    clock_ns+=amount;
    for(int c=0;c<2;c++){
        struct cfs_rq *q=&machines[c].cfs;
        __update_load_avg_se(clock_ns,q,q->curr);
        __update_load_avg_cfs_rq(clock_ns,q);
    }
}
struct snapshot {
    u64 phase;
    struct sched_avg avg[5];
    int due[2],interval[2],fail[2],running[2],shared;
};
static struct snapshot snap(int tick,int h){
    struct snapshot s={.phase=clock_ns%1048576,.shared=h};
    for(int i=0;i<5;i++){
        s.avg[i]=i<2?machines[i].cfs.avg:tasks[i-2].se.avg;
        s.avg[i].last_update_time=clock_ns-s.avg[i].last_update_time;
    }
    for(int c=0;c<2;c++){
        s.due[c]=due[c]-tick;s.interval[c]=interval[c];
        s.fail[c]=fail[c];s.running[c]=running[c];
    }
    return s;
}
static int equal_states(struct snapshot *a,struct snapshot *b){
    if(a->phase!=b->phase || a->shared!=b->shared)return 0;
    for(int i=0;i<2;i++){
        if(a->due[i]!=b->due[i] || a->interval[i]!=b->interval[i] ||
           a->fail[i]!=b->fail[i] || a->running[i]!=b->running[i])return 0;
    }
    for(int i=0;i<5;i++){
        struct sched_avg *x=&a->avg[i],*y=&b->avg[i];
        if(x->last_update_time!=y->last_update_time || x->period_contrib!=y->period_contrib ||
           x->load_sum!=y->load_sum || x->load_avg!=y->load_avg ||
           x->util_sum!=y->util_sum || x->util_avg!=y->util_avg ||
           x->runnable_sum!=y->runnable_sum || x->runnable_avg!=y->runnable_avg)return 0;
    }
    return 1;
}
// Start just after coincident idle checks, with both last_balance
// times zero. A busy CPU may see an earlier softirq just after waking.
// Only passes which reach last_balance + interval change the domain.
static void warm_pass(int t,int last[2]){
    for(int c=0;c<2;c++){
        int busy=occupancy(c)>0;
        sd.balance_interval=interval[c];
        if(t-last[c]<get_sd_balance_interval(&sd,busy))continue;
        sd.groups=&g[c];
        struct lb_env env={.dst_cpu=c,.sd=&sd,.idle=!busy};
        assert(!sched_balance_find_src_group(&env));
        interval[c]=min(4,interval[c]*2);
        last[c]=t;
    }
}
static int max_imb=0,min_imb=9999,max_first=0,min_first=9999;
static int min_margin=9999,min_util=9999;
static void rotation(int init,int lag){
    clock_ns=0;
    memset(machines,0,sizeof machines);
    memset(tasks,0,sizeof tasks);
    fail[0]=fail[1]=0;
    sd.busy_factor=16;
    advance(1048576);
    add_worker(1,0,false);
    int last[2]={0,0};
    interval[0]=interval[1]=4;
    for(int i=1;i<=263;i++){
        clock_ns+=4000000;
        __update_load_avg_se(clock_ns,&machines[0].cfs,&tasks[1].se);
        for(int c=0;c<2;c++)__update_load_avg_cfs_rq(clock_ns,&machines[c].cfs);
        warm_pass(i,last);
    }
    assert(last[0]==255 && last[1]==263);
    add_worker(2,1,true);
    int origin=1305-init;
    for(int t=264;t<origin;t++){
        charge(4000000);
        warm_pass(t,last);
    }
    charge(4000000-lag);
    add_worker(0,0,true);
    charge(lag);
    __update_load_avg_se(clock_ns,&machines[0].cfs,&tasks[0].se);
    running[0]=0;machines[0].cfs.curr=&tasks[0].se;
    int h=0;
    for(int c=0;c<2;c++){
        sd.balance_interval=interval[c];
        due[c]=last[c]+get_sd_balance_interval(&sd,1)-origin;
        assert(due[c]>0);
    }
    assert(due[0]==(init>15?init-15:init) && due[1]==init-7);
    int base_tick=init+22*199;
    int count[3]={0},moves=0;
    struct snapshot start;
    for(int tick=1;tick<=45056+base_tick;tick++){
        int actor=running[h],other=actor?0:h+1;
        for(int c=0;c<2;c++)count[running[c]]++;
        assert(occupancy(h)==2 && occupancy(1-h)==1);
        assert(actor==((tick%2)?0:h+1));
        charge(4000000);
        int mover=-1;
        for(int k=0;k<2;k++){
            int c=k?1-h:h;
            if(tick!=due[c])continue;
            assert(cpu_util_cfs(h)>=876 && (c==h || cpu_util_cfs(c)>=876));
            sd.groups=&g[c];
            struct lb_env env={.dst_cpu=c,.sd=&sd,.idle=0};
            struct sched_group *source=sched_balance_find_src_group(&env);
            if(!source){
                assert(c==h);
                fail[c]=0;
                interval[c]=min(4,interval[c]*2);
            }else{
                assert(c==1-h && source->id==h && env.migration_type==migrate_load);
                int load=task_h_load(&tasks[other]);
                int budget=env.imbalance;
                int reduced=shr_bound((unsigned long)load,(unsigned)fail[c]);
                min_util=min(min_util,(int)cpu_util_cfs(c));
                interval[c]=2;
                assert((load==1022 || load==1023) && (budget==511 || budget==512));
                if(reduced>budget){
                    assert(!fail[c] && (tick+22-init)%22==15);
                    min_first=min(min_first,load-budget);max_first=max(max_first,load-budget);
                    fail[c]++;
                }else{
                    assert(fail[c]==1 && other==0 && (tick+22-init)%22==0);
                    min_imb=min(min_imb,budget);max_imb=max(max_imb,budget);
                    min_margin=min(min_margin,budget-reduced);
                    fail[c]=0;
                    mover=other;
                }
            }
            sd.balance_interval=interval[c];
            due[c]=tick+get_sd_balance_interval(&sd,1);
        }
        // The waiting entity updates at selection or at migration dequeue.
        struct sched_entity *s=&tasks[other].se;
        __update_load_avg_se(clock_ns,s->home,s);
        if(mover>=0){
            change(mover,1-h);h=1-h;moves++;
        }
        assert((mover>=0)==((tick+22-init)%22==0));
        running[h]=other;
        machines[h].cfs.curr=&tasks[other].se;
        if(tick==base_tick)start=snap(tick,h);
        if(tick==45056+base_tick){
            struct snapshot end=snap(tick,h);
            assert(equal_states(&start,&end));
        }
    }
    if(init==16 && lag==2000000)printf("ticks=49450 moves=%d turns=%d,%d,%d load_excess=%d..%d budget=%d..%d min_margin=%d min_util=%d\n",
        moves,count[0],count[1],count[2],min_first,max_first,min_imb,max_imb,min_margin,min_util);
}
