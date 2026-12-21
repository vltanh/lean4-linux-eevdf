"""Certify two distinct statistics. All comparisons use integer counters."""
import csv, json, itertools, statistics as st, sys, zipfile
from pathlib import Path
from fractions import Fraction as F

def trial(d):
    n,p=d["n"],d["prio"]
    assert n+1==len(d["info"])==len(d["after"])
    assert d["kernel"]=="6.18.64" and d["arch"]=="x86_64"
    weights=[{0:1024,10:110,15:36,19:15}[p]]*n+[1024]
    W=sum(weights)
    for snapshot in (d['info'],d['after']):
        for i,x in enumerate(snapshot):
            assert int(x["se.load.weight"])==1024*weights[i]
            assert (int(x["se.slice"]),int(x["policy"]),int(x["prio"]))==(2800000,0,120+(p if i<n else 0))
    r=d["records"]
    scans=[i for i,(start,stop,fields) in enumerate(r) if start>=500000000]
    assert len(scans)>2
    for i,j in zip(scans,scans[1:]):
        assert r[i][0]<=r[i][1]<=r[j][0] and len(r[i][2])==n+1
        for a,b in zip(r[i][2],r[j][2]):
            assert a[3:]==b[3:] and all(x<=y for x,y in zip(a,b))
    def raw(i):
        v=r[i][2][-1][0]
        return sum(w*(z[0]-v) for w,z in zip(weights,r[i][2]))
    peak,hit=max((raw(i),i) for i in scans)
    # Baseline reads occur AFTER focal scan i, final peer reads BEFORE focal scan j.
    candidates=[]
    for _,group in itertools.groupby(scans,key=lambda k:r[k][2][-1][1:3]):
        indices=list(group)
        if len(indices)<3: continue
        i,j=indices[0],indices[-1]
        gains=[y[1]-x[1] for x,y in zip(r[i+1][2][:-1],r[j][2][:-1])]
        candidates.append((sum(gains),i,j,sum(g>0 for g in gains),max(gains)))
    service,i,j,active,big=max(candidates,default=(0,0,0,0,0))
    return dict(peers=n,nice=p,weight=W,peak_num=peak,peak_scan=hit,
       flat_start=i,flat_end=j,peer_cpu_ns=service,active=active,largest_ns=big,
       focal_cpu_ns=r[j][2][-1][1],switches=r[j][2][-1][2],duration_ns=r[j][1]-r[i][0],
       deficit_num=1024*service)

def table(rows):
    print('peers nice trials   peak ms (min / median / max)  count >4 / >6.8 / >13.6   interval ms (min / median / max) count >27.2')
    def mm(vs):
        return ' / '.join(f'{float(t)/1e6:7.3f}' for t in [min(vs),st.median(vs),max(vs)])
    for n,p in sorted({(d['peers'],d['nice']) for d in rows}):
        sub=[d for d in rows if (d['peers'],d['nice'])==(n,p)]
        peaks=[F(d['peak_num'],d['weight']) for d in sub]
        losses=[F(d['deficit_num'],d['weight']) for d in sub]
        counts=[sum(x>t for x in peaks) for t in (4000000,6800000,13600000)]
        print(f'{n:4} {p:4} {len(sub):4}    {mm(peaks)}   ',*counts,'    ',mm(losses),sum(x>27200000 for x in losses))

if __name__=='__main__':
    base=Path(__file__).resolve().parent
    with zipfile.ZipFile(sys.argv[1] if len(sys.argv)>1 else base/'trials.zip') as archive:
        meta=json.loads(archive.read('setup.json'))
        assert 'CONFIG_HZ=250' in meta['config']
        rows=[{'file':name,**trial(json.loads(archive.read(name)))} for name in sorted(archive.namelist()) if name!='setup.json']
    assert len(rows) in (12,36)
    table(rows)
    with open(sys.argv[2] if len(sys.argv)>2 else 'summary.csv','w') as stream:
        w=csv.DictWriter(stream,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
