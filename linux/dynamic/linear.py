"""Exact verification of the runnable-share optimization via primal schedules and dual prices."""
from fractions import Fraction as F
from itertools import product
def check(r,c,H):
    f=[1/(1+x) for x in r]
    # Sort the peer prices. At the optimal rate only prices above it contribute.
    order=sorted(range(len(r)),key=lambda i:-f[i])
    price=F(0)
    mass=F(1)
    for i in order:
        if f[i]>price:
            price=(mass*price+r[i]*f[i])/(mass+r[i])
            mass+=r[i]
    assert sum(x*max(F(0),y-price) for x,y in zip(r,f))==price
    active=[i for i in order if f[i]>price]
    leftover=H
    grant=[]
    for i in active:
        t=min(leftover,c[i])
        grant.append((i,t))
        leftover-=t
        if not leftover:
            price=f[i]
            break
    if leftover:
        k=leftover/mass
        n=max([1]+[int(k*r[i]/c[i])+1 for i in active])
        for _ in range(n):
            grant.append((-1,k/n))
            grant.extend((i,r[i]*k/n) for i in active)
    # Check every interval using the running minimum of each service difference.
    assert sum(x for _,x in grant)==H
    gain=F(0)
    z=[F(0)]*len(r)
    lowest=z[:]
    for chosen,t in grant:
        if chosen>=0:gain+=f[chosen]*t
        for j in range(len(r)):
            z[j]+=t*((chosen==j)-r[j]*(chosen==-1))
            lowest[j]=min(lowest[j],z[j])
            assert z[j]-lowest[j]<=c[j]
    p=[max(F(0),v-price) for v in f]
    assert sum(x*y for x,y in zip(r,p))<=price
    assert gain==H*price+sum(x*y for x,y in zip(c,p))
    return gain

if __name__=='__main__':
    count=0
    for n in range(1,5):
        for r in product([F(1,4),F(1),F(3)],repeat=n):
            for c in [list(map(F,range(1,n+1))),[F(2)]*n]:
                for H in [F(1,3),F(1),F(3),F(7),F(16)]:
                    check(r,c,H)
                    count+=1
    print(count,'exact schedules attain the corresponding weighted upper bound')
