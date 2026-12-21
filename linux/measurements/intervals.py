"""Filtered service windows, using only peer service, focal service and switch counts."""
import json,itertools,sys,zipfile
from pathlib import Path

def window(d,cutoff,cap):
    records=d['records']
    weights=[int(e['se.load.weight'])//1024 for e in d['info']]
    W=sum(weights)
    peak=(0,0,0,0,0,0,0)

    nextbase=None
    for j,(a,b,x) in enumerate(records):
        if a<cutoff: continue
        if nextbase is None or x[-1][1:3]!=records[j-1][2][-1][1:3]:
            nextbase=j+1
            continue
        while nextbase<j:
            g=[s[1]-t[1] for s,t in zip(x[:-1],records[nextbase][2][:-1])]
            if max(g)>cap:
                nextbase+=1
                continue
            i=nextbase-1
            p=(sum(g),i,j,sum(k>0 for k in g),max(g),b-records[i][0],x[-1][1])
            peak=max(peak,p)
            break
    return W,peak
if __name__=="__main__":
    vals=[]
    with zipfile.ZipFile(sys.argv[1]) as z:
        for name in z.namelist():
            if name=='setup.json': continue
            d=json.loads(z.read(name))
            for start in [20_000_000,500_000_000]:
                W,peak=window(d,start,4_500_000)
                vals.append((round(peak[0]*1024/W/1e6,6),start,name,W,*peak))
    for start in [20_000_000,500_000_000]:
        for t in sorted([v for v in vals if v[1]==start],reverse=True)[:7]: print(t)
