"""Additional source replays with a configurable build-time clock tick."""
from pathlib import Path
import tempfile,csv,io,subprocess,argparse
from build import build

def check(binary,tick,half):
    n=32
    steps=12000
    data=subprocess.check_output([str(binary),str(n),'19',str(steps),str(half),'0'])
    def charge(i,t):return t if i==0 else (t*286331153)>>22
    ring=list(range(1+n))
    v=[0]*(1+n)
    d=[charge(i,2800000)//(1+half) for i in ring]
    pending=True
    zero=0
    cur=None
    limit=0
    rounds=[]
    served=[0]*(1+n)
    raw=data.decode().splitlines()
    assert len(raw)==steps+1
    def total():return 1024*v[0]+15*sum(v[1:])
    for k,row in enumerate(csv.reader(raw[1:]),1):
        step,i,select,again,expire,h,z,key,old,deadline,vi,vprot=map(int,row)
        assert k==step and select==pending
        if pending:
            eligible=[j for j in ring if v[j]*1504<=total()]
            assert i in eligible and d[i]==min(d[j] for j in eligible)
            if i!=cur:limit=d[i]
            cur=i
        else:assert i==cur
        assert vprot==limit and old==d[i]
        v[i]+=charge(i,tick)
        assert v[i]==vi and v[0]==h and expire==(v[i]>=d[i])
        if expire:
            d[i]=v[i]+charge(i,2800000)
            served[i]+=1
            zero=total()//1504
            if i and min(served[1:])>len(rounds):
                assert min(v[1:])==max(v[1:])
                rounds.append((k,-key))
        pending=bool(expire or v[i]>=limit)
        assert deadline==d[i] and again==pending and z==zero and key==h-z
    print(tick,half,len(rounds),*rounds[1],min(t[1] for t in rounds[1:]),max(t[1] for t in rounds[1:]))
    if half and tick==1000000:
        assert rounds[1]==(486,4893615)
        return '\n'.join(raw[:487])+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--source',type=Path)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    print('tick_ns half rounds second_end_tick second_lag_ns min_later_ns max_later_ns')
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'multitick'
        for t in [1000000,3333333,10000000]:
            build(args.source,exe,t)
            for init in [0,1]:
                trace=check(exe,t,init)
                if trace:
                    dest=Path(__file__).with_name('hz1000.csv')
                    if args.write: dest.write_text(trace)
                    assert trace==dest.read_text()
