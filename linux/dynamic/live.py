"""Optional observation of per-task counters. No kernel parameter changes."""
import json,os,platform,signal,sys,time
from pathlib import Path

def state(pid):
    data=Path('/proc/%d/sched'%pid).read_text()
    rows=[row.split(':') for row in data.splitlines() if ':' in row]
    return {k.strip():int(v) for k,v in rows if k.strip() in
            {'se.slice','prio','policy','se.load.weight','se.nr_migrations','nr_voluntary_switches'}}

def counters(pid):
    return list(map(int,Path('/proc/%d/schedstat'%pid).read_text().split()))

def run(duration,repeat,designs,cpu,periodic=False):
    os.sched_setaffinity(0,{cpu})
    assert os.getpriority(os.PRIO_PROCESS,0)==0
    pid=os.fork()
    if not pid:
        signal.alarm(150)
        while True: pass
    rows=[]
    me=os.getpid()
    try:
        for r in range(repeat):
            k=r%len(designs)
            for pause in designs[k:]+designs[:k]:
                time.sleep(.15)
                start=[state(i) for i in [pid,me]]
                assert all(os.sched_getaffinity(i)=={cpu} for i in [pid,me])
                before=[counters(i) for i in [pid,me]]
                origin=time.monotonic_ns()
                n=0
                while time.monotonic_ns()-origin<duration:
                    t=time.thread_time_ns()+3500000
                    while time.thread_time_ns()<t: pass
                    n+=1
                    if periodic:
                        remaining=origin+n*pause*1000-time.monotonic_ns()
                        if remaining>0:time.sleep(remaining/1e9)
                    elif pause:time.sleep(pause/1e6)
                elapsed=time.monotonic_ns()-origin
                after=[counters(i) for i in [pid,me]]
                end=[state(i) for i in [pid,me]]
                rows.append(dict(r=r+1,pause_us=pause,bursts=n,elapsed=elapsed,
                                 start=start,end=end,before=before,after=after))
    finally:
        os.kill(pid,signal.SIGTERM)
        os.waitpid(pid,0)
    return dict(kernel=platform.release(),machine=platform.machine(),cpu=cpu,rows=rows,periodic=periodic)

if __name__=='__main__':
    cpus=sorted(os.sched_getaffinity(0))
    with open(sys.argv[1],'x') as f:
        mode=sys.argv[2] if len(sys.argv)>2 else 'relative'
        designs={'relative':[0,4000,8000,12000],'periodic':[8000,10000,12000,16000],
                 'pilot':[1000,2000,3000,3500,4500,5000,5500,6000,6500,7000,7500,
                          8500,9000,9500,10000,11000,13000]}
        pilot=mode=='pilot'
        json.dump(run(850_000_000 if pilot else 2_000_000_000,1 if pilot else 6,
                      designs[mode],cpus[len(cpus)//2],mode=='periodic'),f,indent=2)
