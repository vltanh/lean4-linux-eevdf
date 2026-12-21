"""Prescribed vector and a single erroneous peer, q=1."""
from fractions import Fraction as F
from math import ceil
from random import Random
from verify import System

def witness(weights,E):
    W=sum(weights)
    f,g=F(weights[0],W),F(weights[1],W)
    a=1-f-g
    assert a>0
    C=a*E/(1-f)
    assert C>3
    T=ceil((C+2)*f/g+1)/f
    n=ceil(g*T-C)+1
    y=g*T-n
    delta=(1-f)/2
    assert C-2<y<=C-1 and n>=1
    L=T+(y+1-delta)/a
    assert T<L<(n+E)/g
    def jobs(i,k):
        if i>=2:
            x=F(weights[i],W)*L if k==0 else 2/f
            return x,x
        if i==1:
            if k==0: return n+E,n
            if k==1: return y,y
            return 2/f,2/f
        return 1,1
    sim=System(weights,jobs)
    while sim.num[1]<2:
        last=sim.S[1]==n-1
        if sim.step()==1 and last: assert sim.t==T-delta+1
    assert sim.lag(0)==f*(1+y-delta)
    assert f*(C-1-delta)<sim.lag(0)<1+f*C
    assert sim.step(True)==0
    assert C-1-delta+1-1/f<sim.t-T-1/f<1+C

def check():
    rng=Random(809)
    nchecked=0
    for _ in range(320):
        n=rng.randint(3,8)
        weights=[rng.randint(1,12) for i in range(n)]
        witness(weights,60)
        W=sum(weights)
        f=F(weights[0],W)
        small,second=sorted(F(w,W) for w in weights[1:])[:2]
        q=rng.randrange(1,9)
        errors=[]
        def req(i,k):
            if i==0:
                r=rng.randint(1,q)
                return r,r
            r=rng.randint(1,8*q)
            u=rng.randint(1,r)
            errors.append((r-u,F(weights[i],W)))
            return r,u
        sim=System(weights,req,q)
        for step in range(120):
            sim.step(last=bool(step%2))
            (E,g),(B,_)=sorted(errors,reverse=True)[:2]
            assert sim.lag(0)<q+f*((1-f-g)*E+g*B)/(1-f)
            assert sim.lag(0)<=max((1-f)*q,(1-small)*q,(1-small-second)*q+f*E)
            nchecked+=1
    print('320 fixed-weight constructions checked, refined bounds at',nchecked,'boundaries.')

if __name__=='__main__': check()
