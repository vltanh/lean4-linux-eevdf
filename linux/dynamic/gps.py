"""Construct tight continuous schedules, then independently simulate their GPS queues.
Only exact fractions are used. K is always busy, and has relative weight one.
"""
from fractions import Fraction as F

def make(r,c,beta):
    m=len(r)
    U=1+sum(r)
    b=[(1-w/U)*q for w,q in zip(r,c)]
    M=sum(b)
    zstar=[w*M+h for w,h in zip(r,b)]
    alpha=min(q/z for q,z in zip(c,zstar))/2
    z=[alpha*x for x in zstar]
    # (actual allocation vector K first, stream released at start if any)
    plan=[([F(0)]+z[:],None)]
    def proportional(i,t):
        return [t/(U-r[i])] + [w*t/(U-r[i]) if i!=j else F(0) for j,w in enumerate(r)]
    while alpha<beta:
        step=min([beta-alpha]+[alpha*h/(2*w*M) for h,w in zip(b,r)]
                 +[(1-alpha)*q/(2*g) for q,g in zip(c,zstar)])
        goal=alpha+step
        for i in range(m):
            d=sum(z)/U
            assert all(g>w*d for g,w in zip(z,r))
            drain=(z[i]-r[i]*d)*U/r[i]
            plan.append((proportional(i,drain),None))
            plan.append((proportional(i,(U-r[i])*c[i]/r[i]),None))
            low=r[i]*(sum(z)-z[i])/(U-r[i])
            z[i]=goal*zstar[i]
            boost=z[i]-low
            assert 0<boost<c[i]
            plan.append(([F(0)]+[boost if i==j else F(0) for j in range(m)],i))
        alpha=goal
    # Reverse pass fixes exogenous input batches before a fresh simulation.
    pending=[F(1)]*m
    events=[]
    for tx,j in reversed(plan):
        pending=[p+x for p,x in zip(pending,tx[1:])]
        new=[F(0)]*m
        if j is not None:
            new[j]=pending[j]
            pending[j]=F(0)
        events.append((new,tx))
    events.reverse()
    events[0]=(pending,events[0][1])
    return M,events

def replay(r,c,events):
    m=len(r)
    actual=[F(0)]*m
    gps=[F(0)]*m
    cum=[F(0)]*m
    low=[F(0)]*m
    maxrise=[F(0)]*m
    actualK=fluidK=F(0)
    for arrivals,work in events:
        actual=[v+x-y for v,x,y in zip(actual,arrivals,work[1:])]
        assert min(actual)>=0 and min(work)>=0 and min(arrivals)>=0
        actualK+=work[0]
        for i in range(m):
            cum[i]+=work[i+1]-r[i]*work[0]
            low[i]=min(low[i],cum[i])
            maxrise[i]=max(maxrise[i],cum[i]-low[i])
        gps=[v+x for v,x in zip(gps,arrivals)]
        left=sum(work)
        while left>0:
            active=[i for i in range(m) if gps[i]>0]
            weight=1+sum(r[i] for i in active)
            dy=min([left/weight]+[gps[i]/r[i] for i in active])
            assert dy>0
            left-=weight*dy
            fluidK+=dy
            for i in active:gps[i]-=r[i]*dy
        assert sum(gps)-sum(actual)==fluidK-actualK
    assert all(x<cap for x,cap in zip(maxrise,c))
    return fluidK-actualK

if __name__=='__main__':
    for weights,caps in [([1],[8]),([1,1],[1,1]),([1,1,1],[1,1,1]),
                         ([2,1,3],[1,2,1]),([1,2,1,2],[3,2,1,2])]:
        r=list(map(F,weights))
        c=list(map(F,caps))
        beta=F(999,1000)
        M,events=make(r,c,beta)
        gap=replay(r,c,events)
        assert gap==beta*M
        print('ratios',weights,'caps',caps,'segments',len(events),'gap',gap,'supremum',M)
