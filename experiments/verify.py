"""Exact arithmetic checks for the note. Python 3.10+. Do not run with -O."""
from fractions import Fraction as F
from random import Random
from itertools import product
import sys
if not __debug__: sys.exit('enable assertions')

class System:
    """A request has (announced, used) service. All clients stay active.
    The head keeps its initial tags until completion. Common integer time
    scaling permits arbitrary commensurable durations and quantum sizes.
    """
    def __init__(self, weights, stream, q=1):
        self.w=list(weights)
        self.W=sum(self.w)
        self.q=q
        self.stream=stream
        self.n=len(weights)
        self.t=0
        self.S=[0]*self.n
        self.E=[0]*self.n
        self.num=[0]*self.n
        self.R=[0]*self.n
        self.U=[0]*self.n
        self.M=[0]*self.n
        self.maxr=[0]*self.n
        for i in range(self.n): self.issue(i)
    def issue(self,i):
        r,u=self.stream(i,self.num[i])
        assert 0<u<=r
        self.R[i]=r
        self.U[i]=u
        self.M[i]=max(self.M[i],min(r,self.q+r-u))
        self.maxr[i]=max(self.maxr[i],r)
    def lag(self,i):
        return F(self.w[i]*self.t,self.W)-self.S[i]
    def step(self,strict=False,last=False):
        options=[]
        for i,w in enumerate(self.w):
            if self.E[i]*self.W>self.t*w: continue
            if options:
                j=options[0]
                diff=(self.E[i]+self.R[i])*self.w[j]-(self.E[j]+self.R[j])*w
                if diff>0: continue
                if diff<0: options=[]
            options.append(i)
        if strict: assert len(options)==1,(self.t,options)
        i=options[-1 if last else 0]
        dt=min(self.q,self.E[i]+self.U[i]-self.S[i])
        self.t+=dt
        self.S[i]+=dt
        if self.S[i]==self.E[i]+self.U[i]:
            self.num[i]+=1
            self.E[i]=self.S[i]
            self.issue(i)
        return i

def example(m,h,split=False):
    a=2*m+1
    assert m>=h>=4 and (not split or m==h)
    def req(i,j):
        if i==1 and j==0: return (a+1,2*(m-h)+1)
        if not split:
            if i==2 and j==0: return (a,a)
            if i==1 and j==h+1: return (2,2)
        return (1,1)
    g=System(([a,a]+[1]*a) if split else [1]*3,req)
    seq='KAA'*m+'KAB'+'KBB'*(m-h)+'B'*h
    for j,c in enumerate(seq):
        assert j==g.t
        i=g.step(strict=not split)
        assert 'KBA'[min(i,2)]==c
    assert g.lag(0)==F(h,3)
    d=3*(2*m+2-h)
    assert F(g.W*(g.E[0]+g.R[0]),g.w[0])==d
    assert g.step(strict=not split)==0  # K wins the last tie if split
    assert g.t-d==h-2
    return seq+'K',d,g.t

def near_sharp(e,n):
    # q=1, M=1+e. B weight M - M^2/n and B's two requests use M - 2 M^2/n in total.
    M=1+e
    eps=F(M*M,n)
    b=M-eps
    def req(i,j):
        if i==1 and j==0: return (M,1)
        if i==1 and j==1: return (b-eps-1,)*2
        if i==1 and j==2: return (M,M)
        if i==2 and j==0: return (n,n)
        return (1,1)
    g=System([n*(n+b),b,n],req)
    while g.num[1]<2:
        g.step(strict=True)
        assert g.t<n*n+n+M+2
    assert g.S[0]==n*n+1 and g.S[2]==n
    loss=g.lag(0)
    assert loss==(n*(M-2*eps)-1)/(n+1)
    assert g.step(strict=True)==0
    return loss

def static_checks(trials=1200):
    rand=Random(51871)
    for trial in range(trials):
        n=rand.randrange(2,8)
        q=rand.randint(1,8)
        def req(i,j):
            r=rand.randint(1,5*q)
            return r,(r if i==0 else rand.randint(1,r))
        g=System([rand.randint(1,31) for _ in range(n)],req,q)
        for step in range(100):
            dnum=(g.E[0]+g.R[0])*g.W
            g.step(last=bool(trial%2))
            for i in range(n):
                M=max(g.M[j] for j in range(n) if j!=i)
                R=g.maxr[i]
                L=g.t*g.w[i]-g.W*g.S[i]
                assert -R*g.W<L<R*g.W+g.w[i]*max(0,M-R)
                if n==2: assert L<max(R,q)*g.W
            assert g.t*g.w[0]<=dnum+max(g.M[1:])*g.w[0]

def tick(w,m,R,Q,rounds,tie):
    # Compare integer ratios directly. Client 0 has weight w (a Fraction).
    a,b=w.numerator,w.denominator
    weights=[a]+[b]*m
    W=a+b*m
    S=[0]*(m+1)
    total=0
    peaks=[]
    f=F(a,W)
    limit=R+f*m*(Q-R)
    for p in range(rounds):
        while min(S[1:])<p+1:
            j=None
            for i,v in enumerate(weights):
                if S[i]*W>total*v: continue
                if j is None: j=i;continue
                diff=(S[i]*Q+R)*weights[j]-(S[j]*Q+R)*v
                if diff<0 or (diff==0 and tie): j=i
            assert j is not None
            S[j]+=1
            total+=1
            assert all(Q*(total*v-s*W)<R*W+v*m*(Q-R) for s,v in zip(S,weights))
            assert total<(p+2)*(w+m)
        assert set(S[1:])=={p+1}
        loss=Q*(f*total-S[0])
        assert loss>=f*m*(Q-R)*(1-1/w) and loss<limit
        peaks.append(loss)
    return peaks

if __name__=='__main__':
    for h in range(4,53):
        for m in range(h,h+18): example(m,h)
        example(h,h,True)
    print('m=h=6, sequence, deadline, finish:',example(6,6))
    print('m=h=30:',example(30,30)[1:])
    print('small relative error example, m=10000, h=30:',example(10000,30)[1:])
    for e in [F(1,2),1,4,10]:
        print('sharpness E =',e, 'lags', [str(near_sharp(e,n)) for n in (30,80)])
    static_checks()
    print('Local bound checked at 120,000 dispatch boundaries.')
    for w,m,(R,Q),tie in product((F(3,2),F(13,7),F(3),F(10),F(1024,36)),(1,2,5,16,25),((1,1),(1,4),(7,10),(99,100)),(False,True)):
        tick(w,m,R,Q,12,tie)
    peaks=tick(F(1024,36),16,2800,4000,90,True)
    assert peaks[0]==12160
    print('Tick model, first, min and max at round ends in microseconds:',peaks[0],min(peaks),max(peaks))
