"""Independent, integer-only check of the reported interval and filtered windows."""
from pathlib import Path
from zipfile import ZipFile
import json
from intervals import window
here=Path(__file__).resolve().parent
with ZipFile(here/'validation.zip') as z:
    source='p48_nice19_r2.json'
    d=json.loads(z.read(source))
    controls=[json.loads(z.read('p48_nice0_r%d.json'%k)) for k in range(1,7)]
    runs=[json.loads(z.read('p48_nice19_r%d.json'%k)) for k in range(1,7)]
for end in (d['info'],d['after']):
    assert [int(t['se.load.weight']) for t in end]==[15360]*48+[1048576]
    assert all(int(t['policy'])==0 and int(t['se.slice'])==2800000 for t in end)
r=d['records']
assert all(r[k][1]<=r[k+1][0] for k in range(153,189))
assert all(r[k][2][-1]==[212398682610,193127076,35,2,1] for k in range(153,190))
pay=[]
for i in range(48):
    scans=[row[2][i] for row in r[154:190]]
    assert all(a[3:]==b[3:] and all(x<=y for x,y in zip(a,b)) for a,b in zip(scans,scans[1:]))
    before,after=scans[0],scans[-1]
    amount=after[1]-before[1]
    assert after[2]-before[2]==int(amount>0)
    if amount:pay.append(amount)
assert (len(pay),min(pay),max(pay),sum(pay))==(17,3606825,4289167,67998707)
assert sum(pay)*1024 > 39925846*1744 > 2*13600000*1744
# Independent brute-force scan within flat blocks, avoiding the fast moving-window logic.
for x in runs:
    rr=x['records']
    best=0
    for i,(start,stop,a) in enumerate(rr):
        if start<20_000_000:continue
        for j in range(i+1,len(rr)):
            b=rr[j][2]
            if b[-1][1:3]!=a[-1][1:3]:break
            costs=[b[t][1]-rr[i+1][2][t][1] for t in range(48)]
            if max(costs)<=4500000:best=max(best,sum(costs))
    assert best==window(x,20000000,4500000)[1][0]
print(source,'focal scans 153 to 189, peer scans 154 to 189')
print('Peer increases in ns',*pay)
print('Peer sum',sum(pay),'worker-relative deficit in ns',1024*sum(pay),'/ 1744')
print('All six nice +19 validation trials agree with exhaustive window checks.')

def maxima(trials, cutoff, weight):
    results=[window(x,cutoff,4_500_000) for x in trials]
    assert all(w==weight for w,_ in results)
    return sorted(1024*entry[0] for w,entry in results)
early=maxima(runs,20_000_000,1744)
late=maxima(runs,500_000_000,1744)
same=maxima(controls,20_000_000,50176)
assert early[-1]==1024*sum(pay)
assert sum(a>27200000*1744 for a in early)==2
assert [(a+500*w)//(1000*w) for a,w in
        [(early[0],1744),(early[-1],1744),(late[-1],1744),(same[-1],50176)]]==[9281,39926,11588,3843]
print('Filtered weighted maxima, ns times 1744, 20 ms cutoff', *early)
print('Filtered weighted maxima, ns times 1744, 500 ms cutoff', *late)
print('Filtered equal maxima, ns times 50176, 20 ms cutoff', *same)
