// SPDX-License-Identifier: GPL-2.0-only
// Static group loads, all ordinary tasks, no quotas. cpu is CPU 0.
#undef cfs_rq_of
#undef task_cfs_rq
#undef group_cfs_rq
#undef rq_of
#undef entity_is_task
#undef for_each_sched_entity
#undef test_tsk_need_resched
#undef update_cfs_group
#define cfs_rq_of(s) ((s)->home)
#define task_cfs_rq(t) ((t)->se.home)
#define group_cfs_rq(s) ((s)->child)
#define rq_of(q) ((q)->owner)
#define entity_is_task(s) (!(s)->child)
#define for_each_sched_entity(s) for(; (s); (s)=(s)->parent)
#define test_tsk_need_resched(t) ((t)->se.home->owner->scheduled)
#define parent_entity(s) ((s)->parent)
#define is_same_group(s,p) ((s)->home==(p)->home ? (s)->home : NULL)
struct task_group {unsigned long shares; long load_avg;};
#define atomic_long_read(p) (*(p))
#define MIN_SHARES 2L
#define CGROUP_WEIGHT_DFL 100
#define DIV_ROUND_CLOSEST_ULL(n,d) (((n)+(d)/2)/(d))
#define clamp_t(t,x,l,h) min(max((t)(x),(t)(l)),(t)(h))
#define reweight_entity(...) abort()
static const int fair_sched_class=1;
struct rq_flags;
#define __put_prev_set_next_dl_server(...) ((void)0)
#define __set_next_task_fair(...) ((void)0)
#define sched_balance_newidle(...) (abort(),0)
#define RETRY_TASK NULL
#define put_prev_set_next_task(...) abort()
#define static_branch_unlikely(...) false
#define task_tick_numa(...) abort()
#define update_misfit_status(...) ((void)0)
#define check_update_overutilized_status(...) ((void)0)
#define task_tick_core(...) ((void)0)
