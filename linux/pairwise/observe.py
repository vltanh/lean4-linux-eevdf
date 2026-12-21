"""Two nice-0 CPU-bound children and an observer on a third CPU.
No system settings are changed. The only writes to affinity are for this
benchmark's own processes. Use a fresh output filename."""
from pathlib import Path
import json,os,platform,signal,sys,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'dynamic'))
from live import state,counters

def trial(a,b,mode,ns):
    pids=[]
    def snapshot():
        t=time.monotonic_ns()
        pair=[counters(p) for p in pids]
        return [t,pair,time.monotonic_ns()]
    try:
        for pin in [a,b if mode=='apart' else a]:
            pid=os.fork()
            if not pid:
                signal.alarm(16)
                os.sched_setaffinity(0,{pin})
                while True: pass
            pids.append(pid)
        time.sleep(.12)
        assert all(os.sched_getaffinity(p)=={pin} for p,pin in zip(pids,[a,b if mode=='apart' else a]))
        before=[state(p) for p in pids]
        obs=[snapshot()]
        times=[]
        phase=0
        start=obs[0][0]
        for step in range(1,5):
            deadline=start+step*ns//4
            if isinstance(mode,int):
                while True:
                    nextmove=start+(phase+1)*mode*1000
                    if nextmove>=deadline:break
                    now=time.monotonic_ns()
                    if now<nextmove:time.sleep((nextmove-now)/1e9)
                    phase+=1
                    t=time.monotonic_ns()
                    os.sched_setaffinity(pids[1],{b if phase%2 else a})
                    times.append((t-start,time.monotonic_ns()-start))
            now=time.monotonic_ns()
            if now<deadline:time.sleep((deadline-now)/1e9)
            obs.append(snapshot())
        after=[state(p) for p in pids]
        return dict(a=a,b=b,mode=mode,begin=before,end=after,snapshots=obs,requests=times)
    finally:
        for p in pids:
            try:os.kill(p,signal.SIGTERM)
            except ProcessLookupError:pass
            os.waitpid(p,0)

if __name__=='__main__':
    cpus=sorted(os.sched_getaffinity(0))
    assert len(cpus)>=3 and os.getpriority(os.PRIO_PROCESS,0)==0
    os.sched_setaffinity(0,{cpus[0]})
    follow='--follow' in sys.argv[2:]
    if follow:assert len(cpus)>=7
    modes=['shared','apart',3000,6000,12000,31000]
    with open(sys.argv[1],'x') as f:
        rows=[]
        for r in range(6):
            if follow:
                a,b=cpus[3+2*((r//2)%2):5+2*((r//2)%2)][::(-1 if r%2 else 1)]
                for mode in ([3000,'shared'] if r%2==0 else ['shared',3000]):
                    print(r+1,a,b,mode,flush=True)
                    rows.append(trial(a,b,mode,8_000_000_000))
                continue
            a,b=cpus[1:3][::(-1 if r%2 else 1)]
            for m in modes[r:]+modes[:r]:
                print(r+1,m,flush=True)
                rows.append(trial(a,b,m,2_000_000_000))
        json.dump(dict(kernel=platform.release(),arch=platform.machine(),rows=rows),f,separators=(',',':'))
