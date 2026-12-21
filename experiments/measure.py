"""Observe Linux worker counters. Only process-local affinity and niceness changes."""
import json, os, time, subprocess, sys, select, platform
from decimal import Decimal
from pathlib import Path

def read(fd):
    d = {}
    for s in os.pread(fd,8192,0).decode().splitlines()[2:]:
        k,_,v = s.partition(':')
        if k.strip() in ('se.vruntime','se.sum_exec_runtime','se.load.weight','se.slice','nr_voluntary_switches','se.nr_migrations','nr_switches','policy','prio'):
            d[k.strip()] = v.strip()
    return d

def ns(s): return int(Decimal(s)*1000000)

def main(outfile,n,prio,duration):
    cpus=sorted(os.sched_getaffinity(0))
    assert len(cpus)>=2 and 1<=n<=48 and 0<=prio<=19 and 0<duration<=6
    assert os.getpriority(os.PRIO_PROCESS,0)==0
    cpu = cpus[len(cpus)//2]
    os.sched_setaffinity(0,{cpus[0]})
    ready,signal=os.pipe()
    gate,start=os.pipe()
    children=[]; fds=[]; records=[]
    try:
        for i in range(n+1):
            p=subprocess.Popen(['./worker',str(cpu),str(prio if i<n else 0),str(signal)],stdin=gate,pass_fds=(signal,))
            children.append(p)
            assert select.select([ready],[],[],2)[0] and os.read(ready,1)==b'x'
            fds.append(os.open('/proc/%s/sched'%p.pid,os.O_RDONLY))
        time.sleep(0.02)
        info=[read(f) for f in fds]
        assert all(os.sched_getaffinity(p.pid)=={cpu} for p in children)
        origin=time.monotonic_ns()
        os.close(start)
        while time.monotonic_ns()-origin<duration*10**9:
            begin=time.monotonic_ns()-origin
            fields=[]
            for fd in fds:
                d=read(fd)
                fields.append([ns(d['se.vruntime']),ns(d['se.sum_exec_runtime']),int(d['nr_switches']),int(d['nr_voluntary_switches']),int(d['se.nr_migrations'])])
            end=time.monotonic_ns()-origin
            records.append([begin,end,fields])
            time.sleep(0.0008)
        assert all(os.sched_getaffinity(p.pid)=={cpu} for p in children)
        after=[read(f) for f in fds]
    finally:
        for p in children: p.terminate()
        for p in children: p.wait()
        for f in fds: os.close(f)
    trace=dict(kernel=platform.release(),arch=platform.machine(),cpu=cpu,n=n,prio=prio,info=info,after=after,records=records)
    with open(outfile,'x') as f: json.dump(trace,f,separators=(',',':'))

if __name__=='__main__':
    main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]))
