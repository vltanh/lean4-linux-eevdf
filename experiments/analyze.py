"""Examine all logs without needing Linux or third-party packages."""
from pathlib import Path
import json, sys, statistics as st
from itertools import groupby

def analyze(p):
    d=json.loads(p.read_text())
    R=d['records']
    weight=[int(x['se.load.weight']) for x in d['info']]
    W=sum(weight)
    f=weight[-1]/W
    n=d['n']
    assert n+1==len(weight) and len(set(weight[:-1]))==1
    for x,y in zip(d['info'],d['after']):
        for k in ('se.load.weight','se.slice','policy','prio'):
            assert x[k]==y[k]
        assert x['policy']=='0'
    use=[i for i,(a,b,x) in enumerate(R) if a>=20_000_000]
    assert len(use)>=2
    def lag(i):
        x=R[i][2]
        return sum(w*(a[0]-x[-1][0]) for w,a in zip(weight,x))/W/1e6
    for i,j in zip(use,use[1:]):
        assert R[i][1]<=R[j][0]
        for x,y in zip(R[i][2],R[j][2]):
            assert x[3:]==y[3:] and all(a<=b for a,b in zip(x,y)),(p,i,x,y)
    peak,at=max((lag(i),i) for i in use)
    def cpu(i): return [x[1] for x in R[i][2]]
    # Other workers are read BEFORE target. Use the NEXT scan for
    # their baseline. Then all their increments lie inside the interval.
    def interval(i,j):
        return [(a-b)/1e6 for a,b in zip(cpu(j)[:-1],cpu(i+1)[:-1])]
    candidates=[]
    for k,ix in groupby(use,key=lambda i:tuple(R[i][2][-1][1:3])):
        block=list(ix)
        if len(block)>=3:
            i=block[0]; j=block[-1]
            a=interval(i,j)
            candidates.append((sum(a)*f,i,j,sum(a),max(a),sum(x>0 for x in a)))
    loss,i,j,s,m,c=max(candidates,default=(0,0,0,0,0,0))
    return dict(nice=d['prio'],peak=peak,at=at,loss=loss,i=i,j=j,other=s,maxone=m,count=c,
                elapsed=(R[j][1]-R[i][0])/1e6,share=f,lag_start=lag(i),lag_end=lag(j))
if __name__=='__main__':
    folder=Path(sys.argv[1] if len(sys.argv)>1 else 'data')
    results=[]
    for p in sorted(folder.glob('*.json')):
        a=analyze(p)
        print(p.stem,' '.join('%s=%s'%(k,round(v,4)) for k,v in a.items()))
        results.append(a)
    for u in sorted({x['nice'] for x in results}):
        print('nice',u)
        for k in ['peak','loss','other']:
            b=[x[k] for x in results if x['nice']==u]
            print('  ',k,'min,median,max',*(round(t,4) for t in [min(b),st.median(b),max(b)]))
