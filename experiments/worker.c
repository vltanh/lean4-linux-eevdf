// CPU-only child of measure.py. No privileged scheduling settings.
#define _GNU_SOURCE
#include <sys/resource.h>
#include <sched.h>
#include <stdlib.h>
#include <unistd.h>
#include <stdint.h>
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc != 4) return 1;
    int cpu = atoi(argv[1]), priority = atoi(argv[2]), ready = atoi(argv[3]);
    if (cpu < 0 || cpu >= CPU_SETSIZE || priority < 0 || priority > 19) return 1;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    if (setpriority(PRIO_PROCESS, 0, priority) ||
        sched_setaffinity(0, sizeof(set), &set)) {perror("setup"); return 1;}
    alarm(12);
    volatile uint64_t x = 7;
    char c = 'x';
    if (write(ready, &c, 1) != 1 || read(0, &c, 1) != 0) return 2;
    for (;;) x = x * 3 + 1;
}
