"""Summarize all worker CPU-time differences, in milliseconds."""
from pathlib import Path
from statistics import median
from zipfile import ZipFile
import json,sys

def analyze(data,seconds):
    print(data['kernel'],data['arch'],seconds,'seconds')
    rows=data['rows']
    modes=['shared','apart',3000,6000,12000,31000] if seconds==2 else ['shared',3000]
    assert len(rows)==len(modes)*6
    print('mode_us,positive,min,median,max,med_Q1,med_Q2,med_Q3,requests_per_run,max_read_window')
    for mode in modes:
        runs=[r for r in rows if r['mode']==mode]
        assert len(runs)==6
        moves=(seconds*1000000-1)//mode if isinstance(mode,int) else 0
        gaps=[]
        windows=[]
        for r in runs:
            assert r['a']!=r['b'] and len(r['requests'])==moves
            for index in range(2):
                a,b=r['begin'][index],r['end'][index]
                for v in (a,b):
                    assert (v['se.load.weight'],v['policy'],v['prio'],v['se.slice'])==(1048576,0,120,2800000)
                assert b['nr_voluntary_switches']==a['nr_voluntary_switches']
                assert b['se.nr_migrations']-a['se.nr_migrations']==moves*index
            q=r['snapshots']
            assert len(q)==5
            def delta(point):
                return point[1][1][0]-point[1][0][0]
            gaps.append([(delta(t)-delta(q[0]))/1e6 for t in q[1:]])
            windows += [(t[2]-t[0])/1e6 for t in q]
        a,b,c,d=zip(*gaps)
        print(f'{mode},{sum(x>0 for x in d)},{min(d):.3f},{median(d):.3f},{max(d):.3f},'
              f'{median(a):.3f},{median(b):.3f},{median(c):.3f},{moves},{max(windows):.3f}')
        print('  final gaps',*(f'{x:.3f}' for x in d))

if __name__=='__main__':
    if len(sys.argv)==3:
        analyze(json.loads(Path(sys.argv[1]).read_text()),int(sys.argv[2]))
    else:
        with ZipFile(Path(__file__).with_name('observations.zip')) as z:
            for tag,seconds in [('short',2),('long',8)]:
                analyze(json.loads(z.read(tag+'.json')),seconds)
