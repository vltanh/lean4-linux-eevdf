"""Independent replay using predeclared request lists and rational virtual time."""
import csv
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path

def simulate(m,h,path=None):
    known=6*m+8
    jobs={'K':[(1,1)]*known,'A':[(2*m+1,2*m+1)]+[(1,1)]*known,
          'B':[(2*m+2,2*(m-h)+1)]+[(1,1)]*h+[(2,2)]*known}
    intervals={}
    for key,seq in jobs.items():
        starts=accumulate((used for _,used in seq),initial=0)
        intervals[key]=[(s,s+r,s+u) for s,(r,u) in zip(starts,seq)]
    service=dict.fromkeys(jobs,0)
    index=dict.fromkeys(jobs,0)
    a=2*m+1-h
    res=[]
    for t in range(3*a+h+1):
        v=F(t,3)
        heads={k:intervals[k][index[k]] for k in jobs}
        available=sorted((d,k) for k,(s,d,end) in heads.items() if s<=v)
        assert len(available)==1 or available[0][0]<available[1][0]
        task=available[0][1]
        row=dict(t=t,V=v)
        for k in jobs:
            row.update({k+'_service':service[k],k+'_eligible_tag':heads[k][0],
                        k+'_deadline_tag':heads[k][1],k+'_lag':v-service[k]})
        row['chosen']=task
        res.append(row)
        service[task]+=1
        if service[task]==heads[task][2]:
            index[task]+=1
    assert res[-1]['chosen']=='K' and res[-1]['K_lag']==F(h,3)
    assert res[-1]['t']+1-3*res[-1]['K_deadline_tag']==h-2
    assert res[3*(a+1)]['K_lag']==1
    if path:
        with open(path,'w',newline='') as f:
            writer=csv.DictWriter(f,fieldnames=list(res[0]))
            writer.writeheader()
            writer.writerows(res)
    return ''.join(row['chosen'] for row in res)
if __name__=='__main__':
    import verify
    for m in range(4,45):
        for h in range(4,m+1):
            assert simulate(m,h)==verify.example(m,h)[0]
        g=verify.System([1,1],lambda i,j:(1,1) if j else (m+i,1 if i else m))
        assert [g.step(strict=True) for _ in range(m+1)]==[0]*m+[1]
        assert g.lag(1)==F(m-1,2)
    for m in (6,30):
        print(simulate(m,m,Path(f'witness{m}.csv')))
    print('861 three-client prefixes matched. 41 two-client examples checked.')
