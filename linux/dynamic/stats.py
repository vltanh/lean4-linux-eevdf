"""Describe the signal in process-level counters. No GPS comparison is inferred."""
from pathlib import Path
from fractions import Fraction
from statistics import median
import json
here=Path(__file__).resolve().parent
for name in ['counters','pilot','periodic']:
    data=json.loads((here/(name+'.json')).read_text())
    assert data['kernel']=='6.18.64' and data['machine']=='x86_64'
    assert data.get('periodic',False)==(name=='periodic')
    rows=data['rows']
    assert len(rows)==(17 if name=='pilot' else 24)
    print(name, 'pause_or_period_us n min_ms median_ms max_ms positive')
    for pause in sorted({t['pause_us'] for t in rows}):
        sample=[t for t in rows if t['pause_us']==pause]
        scores=[]
        for t in sample:
            for x,y in zip(t['start'],t['end']):
                for z in x,y:
                    assert [z[f] for f in ('se.slice','se.load.weight','policy','prio')]==[2800000,1048576,0,120]
                assert x['se.nr_migrations']==y['se.nr_migrations']
            assert t['start'][0]['nr_voluntary_switches']==t['end'][0]['nr_voluntary_switches']
            k,b=[[x-y for x,y in zip(s,u)] for s,u in zip(t['after'],t['before'])]
            assert min(k+b)>0 and t['bursts']>0
            scores.append(Fraction(b[0]-b[1],2000000))
        print(pause,len(sample),*(f'{float(z):.3f}' for z in [min(scores),median(scores),max(scores)]),sum(y>0 for y in scores))
