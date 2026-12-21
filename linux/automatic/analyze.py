"""Check the full live records. Unit-speed bounds account for asynchronous reads."""
import collections,csv,io,sys
from pathlib import Path
from zipfile import ZipFile
here=Path(__file__).resolve().parent
N=10**9

def parse(stream,n,last):
    z=[[] for _ in range(n)]
    for line in csv.DictReader(stream):
        a={k:int(v) for k,v in line.items()}
        i=a['worker']
        t=a['second']
        assert t==len(z[i]) and t*N<=a['wall_ns']<=a['stop_ns']
        assert 0<=a['cpu']<9 and a['allowed']==9
        assert (a['priority'],a['policy'],a['weight'],a['slice'])==(120,0,1048576,2800000)
        if t:
            for k in ['service_ns','migrations','voluntary','wall_ns']:
                assert a[k]>=z[i][-1][k]
        z[i].append(a)
    assert all(len(r)==last+1 for r in z)
    return z

def late(mark):
    return mark['stop_ns']-mark['second']*N

def stats(name,z,start,last):
    n=len(z)
    mig=sum(r[last]['migrations']-r[start]['migrations'] for r in z)
    vol=sum(r[last]['voluntary']-r[start]['voluntary'] for r in z)
    bins=collections.Counter(r[start]['cpu'] for r in z)
    def dif(i,s=start,t=last):
        return z[i][t]['service_ns']-z[i][s]['service_ns']
    def upper(i,s,t):
        return dif(i,s,t)+late(z[i][s])
    def lower(i,s,t):
        return dif(i,s,t)-late(z[i][t])
    tot=sum(dif(i) for i in range(n))
    spread=max(dif(i) for i in range(n))-min(dif(i) for i in range(n))
    joined=' '.join(map(str,sorted(bins.values())))
    print(f'{name:<16} {mig:3} {vol:3} {tot/N/(last-start):6.3f} {spread/N:7.3f} {joined}')
    if n==10:
        lo=[i for i in range(n) if bins[z[i][start]['cpu']]==1]
        hi=[i for i in range(n) if bins[z[i][start]['cpu']]==2]
        assert len(lo)==8 and len(hi)==2 and not mig and not vol
        assert all(len({x['cpu'] for x in r[start:]})==1 for r in z)
        def minlead(s,t):
            return min(lower(i,s,t) for i in lo)-max(upper(j,s,t) for j in hi)
        def maxlead(s,t):
            return max(upper(i,s,t) for i in lo)-min(lower(j,s,t) for j in hi)
        l=minlead(start,last)
        h=maxlead(start,last)
        m=min(minlead(s,s+1) for s in range(start,last))
        print(f'  share={hi} nominal worker ranges (s):',
              *(f'{v/N:.5f}' for group in [hi,lo] for v in
                [min(dif(i) for i in group),max(dif(i) for i in group)]))
        print(f'  all 16 signed gaps (s), lower={l/N:.6f}, upper={h/N:.6f}, min 1 s increase={m/N:.6f}')
    if last==62 and n in (2,9,10):
        def line(t):
            values=[dif(i,start,t) for i in range(n)]
            if n==10:
                return minlead(start,t) if t>start else 0
            return max(values)-min(values)
        return [line(t) for t in range(start,last+1)]

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else here/'observations.zip'
    plot={}
    print('file             mig vol  cores  spread  worker counts by occupied CPU at t=2')
    with ZipFile(path) as f:
        if 'pilot2.csv' in f.namelist():
            print('Pilot runs, final 3 seconds')
            for n in [2,10,59,68,104]:
                name=f'pilot{n}.csv'
                data=parse(io.StringIO(f.read(name).decode()),n,5)
                stats(name,data,2,5)
            print('Main runs')
        for last,files in [
            (14,[(f'trial-{n}-{r}.csv',n) for n in (2,9,10,59) for r in (1,2,3)]),
            (62,[(f'long-{n}.csv',n) for n in (2,9,10,55)])]:
            for name,n in files:
                data=parse(io.StringIO(f.read(name).decode()),n,last)
                a=stats(name,data,2,last)
                if a:plot[n]=a
    print('seconds,spread_2,spread_9,lower_10')
    for t in range(61):
        print(t,*(f'{plot[n][t]/N:.6f}' for n in (2,9,10)),sep=',')
