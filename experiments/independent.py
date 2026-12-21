"""Independent exact-arithmetic recheck of the new theorems. Python 3.10+."""
from fractions import Fraction as F
from math import ceil, floor, gcd
from itertools import product
from random import Random
from pathlib import Path
from statistics import median
import json

if not __debug__:
    raise RuntimeError("enable assertions")

def pieces(x, cap=1):
    while x > 0:
        z = min(x, cap)
        yield z, z
        x -= z

def extremal(f, E, r, u, own, n, eps, split, tie):
    # K has a target (r,u). An optional immediately preceding overestimate
    # tests the historical-error terms. n is the actual use of B's first job.
    f, E, r, u, own, eps = map(F, (f,E,r,u,own,eps))
    H = 1 + E
    eta = eps if own > r else F(0)
    R = max(r,own+eta)
    a = eps
    T = F(ceil(2*R + (n+E)*(H+1)*f/eps**2) + 1, f)
    b = (n+E-eps)/T
    h = a+b
    c = 1-f-h
    gap = min(F(1),R/f)
    delta = h*gap/2
    A = a*T+H-eps-delta
    assert c > 0 and T+R/f < A/a < (n+E)/b
    assert E==0 or E > 2*eps
    z = H-2*eps if E else F(1)
    assert (n-1+z+1)/b > T+R/f
    assert eps < R/f and eps < 1
    tasks = []
    def add(name,w,jobs):
        tasks.append((name,w,iter(jobs)))
    def K():
        yield from pieces(f*T)
        if eta: yield (R,eta)
        yield r,u
    add('K',f,K())
    add('B',b,[(n+E,F(n)),*pieces(z-1)])
    na = ceil(A) if split else 1
    nc = ceil(c*R/f) if split else 1
    for _ in range(na):
        add('A',a/na,[(A/na,A/na)])
    def C():
        yield from pieces(c*(T-1)/nc)
        yield c/nc,c/nc
        y = c*(R/f-eps)/nc
        yield y,y
    for _ in range(nc): add('C',c/nc,C())
    assert sum(w for _,w,_ in tasks)==1
    s = [F(0) for _ in tasks]
    # Precompute virtual intervals from the whole job list. Advance absolute
    # service to the next integer quantum or the end of the selected request.
    def intervals(name,w,jobs):
        used = F(0)
        for length,work in jobs:
            assert 0 < work <= length
            if split and name not in ('K','B'): assert length <= 1
            yield used/w,(used+length)/w,used+work
            used += work
        while True:
            yield used/w,(used+1)/w,used+1
            used += 1
    streams = [intervals(*task) for task in tasks]
    heads = [next(stream) for stream in streams]
    t = F(0)
    seen = False
    while True:
        j = min((j for j,(e,d,end) in enumerate(heads) if e <= t),
                key=lambda j:(heads[j][1],tie*j))
        e,d,end = heads[j]
        if j==1 and s[1]==n-1: assert t == T-delta
        if j==0 and s[0]==f*T+eta and not seen:
            seen=True
            assert t==T-delta+z+c*(R/f-eps)+eta
            lag=f*t-s[0]
            assert 0 < (1-f)*max(own,r)+f*H-lag <= (1-f)*eta+f*(delta+2*eps+c*eps+h*R/f)
        dt = min(F(1),end-s[j])
        s[j]+=dt
        t+=dt
        if seen:
            assert j==0
            if s[j]==end:
                late=t-d
                assert late==(lag-r)/f+u
                assert late < H + (1-f)/f*max(F(0),own-r)-(r-u)
                return lag,late
        if s[j]==end: heads[j] = next(streams[j])

def dynamic(seed=8897):
    # No fixed number of clients. Exercise voluntary final departures
    # with nonnegative lag and redistribution, plus zero-lag admissions.
    rng = Random(seed)
    joins = exits = tests = 0
    for _ in range(70):
        V=F(0)
        clients=[]
        E=F(0)
        def issue(i):
            nonlocal E
            r=F(rng.randrange(1,28),4)
            u=F(rng.randint(1,int(4*r)),4)
            E=max(E,r-u)
            i.update(e=i['v'], d=i['v']+r/i['w'], left=u)
            i['D']=max(i['D'],i['d'])
        def check():
            nonlocal tests
            assert sum(i['w']*(V-i['v']) for i in clients)==0
            for i in clients:
                D=i['D']
                P=sum(j['w'] for j in clients if j['a']<=D)
                b=i['w']*(D-i['v'])
                assert 0 <= b and b+P*(V-D)<1+E
                tests+=1
        for _ in range(130):
            if len(clients)<2 or (len(clients)<7 and rng.random()<.27):
                i=dict(w=rng.randint(1,6),v=V,a=V,D=V)
                issue(i)
                clients.append(i)
                joins+=1
            rng.shuffle(clients)
            i=min((j for j in clients if j['e']<=V),key=lambda j:j['d'])
            dt=min(F(1),i['left'])
            W=sum(j['w'] for j in clients)
            V+=dt/W
            i['v']+=dt/i['w']
            i['left']-=dt
            check()
            if i['left']==0:
                lag=i['w']*(V-i['v'])
                if W>i['w'] and lag>=0 and rng.random()<.76:
                    V+=lag/(W-i['w'])
                    clients.remove(i)
                    exits+=1
                else: issue(i)
                check()
    return joins,exits,tests

def peak(x,m,rho,peer_first):
    # Compare the closed form against dispatches of all m+1 clients.
    k,l=x.numerator,x.denominator
    c=l*rho*(x-1)
    d=ceil(c) if peer_first else floor(c)+1
    exact=max(m*(x-F(d,l)),x-F(gcd(k,m),l))/(x+m)
    W=k+m*l
    H=0
    S=[0]*m
    peaks=[]
    for p in range(2*l):
        for a in range(1,m+1):
            while True:
                time=H+sum(S)
                j=min(range(m),key=S.__getitem__)
                assert S[j]==p
                early=H*W<=time*k
                light=S[j]*W<=time*l
                assert early or light
                cmp=(H+rho)*l-(S[j]+rho)*k
                if early and (not light or cmp<0 or (cmp==0 and not peer_first)):
                    H+=1
                else:
                    S[j]+=1
                    break
            cut=x*p+rho*(x-1)
            h=min(ceil(cut) if peer_first else floor(cut)+1,1+floor(x*p+x*(a-1)/m))
            assert h==H
            peaks.append(F(k*sum(S)-m*l*H,W))
    assert peaks[:l*m]==peaks[l*m:]
    assert max(peaks)==exact
    return exact

def counters():
    series={}
    for p in Path('data').glob('*.json'):
        log=json.loads(p.read_text())
        assert log['kernel']=='6.18.64' and log['n']==16
        assert all(x['se.slice']=='2800000' for x in log['info']+log['after'])
        w=[int(x['se.load.weight']) for x in log['info']]
        rows=log['records']
        peak=deficit=0
        prior=None
        for k,(start,stop,row) in enumerate(rows):
            if start<20_000_000: continue
            value=F(sum(a*b[0] for a,b in zip(w,row)),sum(w))-row[-1][0]
            peak=max(peak,value)
            target=row[-1][1:3]
            if prior!=target:
                prior=target
                baseline=k+1
            elif k>baseline:
                gain=sum(x[1]-y[1] for x,y in zip(row[:-1],rows[baseline][2][:-1]))
                deficit=max(deficit,F(gain*w[-1],sum(w)))
        series.setdefault(log['prio'],[]).append((peak,deficit))
        if p.stem=='n15_r1':
            gain=sum(x[1]-y[1] for x,y in zip(rows[91][2][:-1],rows[66][2][:-1]))
            assert all(r[2][-1][1:3]==[78171063,31] for r in rows[65:92])
            print('Flat interval, peer nanoseconds and focal shortfall',gain,F(gain*w[-1],sum(w)))
    assert sorted(series)==[0,10,15,19] and all(len(v)==5 for v in series.values())
    for val,lst in sorted(series.items()):
        highs,flat=zip(*lst)
        print('nice',val,*(round(float(v)/1e6,3) for v in (min(highs),max(highs),median(highs),median(flat))))

if __name__=='__main__':
    cases=0
    for f,E,(r,u,own),split,tie in product([F(1,4),F(1,2),F(2,3)],[0,F(1,2),2],
            [(1,1,0),(2,F(3,2),0),(F(1,2),F(1,4),2)],[False,True],[-1,1]):
        extremal(f,E,r,u,own,3,F(1,12),split,tie)
        cases+=1
    print('Prescribed-share sharpness examples checked',cases)
    for n in (1,2,4,8):
        print('f=1/2 E=1 r=u=1 n=',n,*(str(a) for a in extremal(F(1,2),1,1,1,0,n,F(1,4*n),False,1)))
    print('Dynamic joins, exits, budget checks', *dynamic())
    grid=sorted({F(i,j) for j in range(1,10) for i in range(j+1,4*j+1)})
    count=0
    for args in product(grid,[1,2,3,5,8,16],[F(1,4),F(7,10),F(1)], [False,True]):
        peak(*args)
        count+=1
    print('Constant-turn parameter sets',count)
    print('Peak in microseconds',4000*peak(F(256,9),16,F(7,10),True))
    counters()
