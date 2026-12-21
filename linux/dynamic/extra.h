// SPDX-License-Identifier: GPL-2.0-only
// One fair leaf. Clear a delayed dequeue by calling the leaf dequeue function.
#define ENQUEUE_WAKEUP 2
#define ENQUEUE_MIGRATED 4
#define DEQUEUE_SLEEP 1
#define DEQUEUE_DELAYED 2
#define DEQUEUE_SPECIAL 4
#define DEQUEUE_THROTTLE 8
#define UPDATE_TG 0
#define DO_DETACH 0
#define WF_SYNC 1
#define WF_FORK 2
#define fallthrough __attribute__((fallthrough))
#define update_load_add(l,w) ((l)->weight += (w))
#define update_load_sub(l,w) ((l)->weight -= (w))
#define account_numa_enqueue(...) ((void)0)
#define account_numa_dequeue(...) ((void)0)
#define list_add(...) ((void)0)
#define list_del_init(...) ((void)0)
#define se_update_runnable(...) ((void)0)
#define update_stats_enqueue_fair(...) ((void)0)
#define update_stats_dequeue_fair(...) ((void)0)
#define check_schedstat_required() ((void)0)
#define check_enqueue_throttle(...) ((void)0)
#define list_add_leaf_cfs_rq(...) ((void)0)
#define return_cfs_rq_runtime(...) ((void)0)
#define update_idle_cfs_rq_clock_pelt(...) ((void)0)
#define task_on_rq_migrating(x) false
#define for_each_sched_entity(s) for (; (s); (s)=NULL)
#define cfs_rq_of(s) (&cpu.cfs)
#define task_cfs_rq(t) (&cpu.cfs)
#define task_is_throttled(t) false
#define test_tsk_need_resched(t) (cpu.scheduled)
#define find_matching_se(...) ((void)0)
#define se_is_idle(s) 0
#define normal_policy(x) true
#define set_preempt_buddy(...) false
#define preempt_sync(...) PREEMPT_WAKEUP_NONE
static struct rq cpu;
static unsigned removals;
static int dequeue_entities(struct rq *,struct sched_entity *,int);
