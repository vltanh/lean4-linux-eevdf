"""Small-population lower examples and finite checks for both envelopes."""
from fractions import Fraction as F
from itertools import product
from random import Random
from verify import System

def construction(f,E,eps,kind):
    f,E,e=map(F,(f,E,eps))
    H=1+E
    if kind=='two':
        def job(i,k):
            return (e,e) if i==k==0 else (1,1)
        g=System([f,1-f],job)
        assert [g.step(True),g.step(True)]==[0,1]
        assert g.lag(0)==f-(1-f)*e
    elif kind=='base':
        c=1-f-e
        T=1/f
        def job(i,k):
            if i==1 and k<=1:
                x=c*(T-k*e)
                return x,x
            return 1,1
        g=System([f,c,e],job)
        while g.num[2]==0: g.step()
        while g.num[1]<2: assert g.step(True)==1
        assert g.lag(0)==f*(1+c*(T-e)-e*T)
    else:
        T=(int((H*H*f)/(e*(1-f)))+10)/f
        b=(H-e)/T
        a=1-f-b
        def job(i,k):
            if i==1:
                x=(1-f)*T-e if not k else 2*T
                return x,x
            if i==2 and k==0: return H,1
            if i==2 and k==1 and E: return E-2*e,E-2*e
            return 1,1
        g=System([f,a,b],job)
        while g.num[2] < (1+int(E>0)):
            g.step()
        assert g.lag(0)==f*((H-2*e if E else 1)-e)
    assert g.step(True)==0
    return g

def sample():
    rng=Random(7142)
    checked=0
    for n in (2,3,4,5):
        for _ in range(120):
            q=rng.randrange(1,9)
            E=rng.randrange(0,13)
            def job(i,k):
                r=rng.randint(1,q if i==0 else 6*q)
                u=rng.randint(1 if i==0 else max(1,r-E),r)
                return r,u
            g=System([rng.randint(1,16) for _ in range(n)],job,q)
            f=F(g.w[0],g.W)
            cap={2:q*max(f,1-f),3:max(q,f*(q+E))}.get(n,q+f*E)
            old=[0]*n
            for step in range(110):
                for i in range(n):
                    share=F(g.w[i],g.W)
                    y=g.S[i]-g.E[i]
                    H=max(g.M[:i]+g.M[i+1:])
                    assert g.lag(i)<(1-share)*(max(g.R[i],old[i])-y)+share*H
                    checked+=1
                assert g.lag(0)<=cap
                errors=[r-u for r,u in zip(g.R,g.U)]
                num=g.num.copy()
                i=g.step(last=bool(step%2))
                if num[i]!=g.num[i]: old[i]=max(old[i],errors[i])
    print('Individual bounds',checked,'population checks',4*120*110)

if __name__=='__main__':
    for params in product([F(1,5),F(1,2),F(4,5)],[0,1,4],[F(1,100),F(1,1000)],['two','base','burst']):
        construction(*params)
    print('Checked 54 small-population schedules.')
    sample()
