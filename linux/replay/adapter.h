// SPDX-License-Identifier: GPL-2.0-only
// Base model has one CPU and leaf. PAIRWISE adds queue and group links.
typedef uint64_t u64;
typedef int64_t s64;
typedef uint32_t u32;
struct load_weight {unsigned long weight; u32 inv_weight;};
struct sched_entity {
#ifdef PAIRWISE
    struct cfs_rq *home,*child;
    struct sched_entity *parent;
    int depth;
#endif
    struct rb_node run_node;
    struct load_weight load;
    u64 vruntime,deadline,min_vruntime,min_slice,max_slice,vprot,slice,exec_start;
    u64 sum_exec_runtime,prev_sum_exec_runtime;
    s64 vlag;
    bool custom_slice,rel_deadline,on_rq,sched_delayed;
};
struct task_struct {struct sched_entity se; int id;
#ifdef PAIRWISE
    const int *sched_class;
#endif
};
struct cfs_rq {
#ifdef PAIRWISE
    struct rq *owner;
    struct task_group *tg;
    struct {unsigned long load_avg;} avg;
    long tg_load_avg_contrib;
#endif
    struct sched_entity *curr,*next;
    struct rb_root_cached tasks_timeline;
    struct load_weight load;
    unsigned long sum_weight;
    unsigned nr_queued,h_nr_runnable;
    s64 sum_w_vruntime;
    u64 zero_vruntime;
};
struct rq {struct task_struct *curr,*donor;struct cfs_rq cfs; u64 clock; bool scheduled;};
struct sched_statistics;
struct sched_entity *__pick_root_entity(struct cfs_rq *);
#define CONFIG_SCHED_HRTICK 1
#define SCHED_FIXEDPOINT_SHIFT 10
#define NICE_0_LOAD (1UL<<NICE_0_LOAD_SHIFT)
#define BITS_PER_LONG 64
#define SCHED_FEAT(f,b) enum {feature_##f = b};
#define sched_feat(f) (feature_##f)
#define ENQUEUE_INITIAL 1
#ifndef TICK_NSEC
#define TICK_NSEC 4000000UL
#endif
enum {SCHED_TUNABLESCALING_NONE,SCHED_TUNABLESCALING_LOG,SCHED_TUNABLESCALING_LINEAR};
#define min(a,b) ((a)<(b)?(a):(b))
#define max(a,b) ((a)>(b)?(a):(b))
#define clamp(x,lo,hi) min(max((x),(lo)),(hi))
#define min_t(t,a,b) min((t)(a),(t)(b))
#ifndef num_online_cpus
#define num_online_cpus() 9
#endif
#define ilog2(x) (31-__builtin_clz(x))
#define fls(x) ((x)==0 ? 0 : 32-__builtin_clz(x))
#define mul_u32_u32(a,b) ((u64)(a)*(u64)(b))
#define mul_u64_u32_shr(a,b,s) ((u64)(((__uint128_t)(a)*(u32)(b))>>(s)))
#define div_s64(a,b) ((s64)(a)/(int32_t)(b))
#define WARN_ON_ONCE(p) ({bool fail=!!(p); assert(!fail);fail;})
#define __maybe_unused __attribute__((unused))
#define entity_is_task(se) true
#define task_of(s) container_of(s,struct task_struct,se)
#define rq_of(q) container_of(q,struct rq,cfs)
#define rq_clock_task(r) ((r)->clock)
#define update_stats_curr_start(q,s) ((s)->exec_start=rq_of(q)->clock)
#define resched_curr_lazy(r) ((r)->scheduled=true)
#define check_cfs_rq_runtime(q) false
#define dl_server_active(d) false
#define group_cfs_rq(s) NULL
#define schedstat_enabled() false
#define __clear_buddies_next(s) abort()
#ifdef DYNAMIC
#include "extra.h"
#else
#define dequeue_entities(...) abort()
#endif
#define task_throttle_setup_work(...) abort()
#define dl_server_update(...) abort()
#define __schedstat_set(...) ((void)0)
#define __schedstats_from_se(...) NULL
#define trace_sched_stat_runtime(...) ((void)0)
#define account_group_exec_runtime(...) ((void)0)
#define cgroup_account_cputime(...) ((void)0)
#define account_cfs_rq_runtime(...) ((void)0)
#define update_stats_wait_end_fair(...) ((void)0)
#define update_stats_wait_start_fair(...) ((void)0)
#define update_load_avg(...) ((void)0)
#define update_cfs_group(...) ((void)0)
