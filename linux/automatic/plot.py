"""Plot the per-second data printed by analyze.py."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text().split('seconds,spread_2,spread_9,lower_10\n')[1]
rows=[r.split(',') for r in s.splitlines()]
assert len(rows)==61
for i,style in enumerate(['ink,dashed','gray','warm'],1):
    print('\\draw[line width=1.1pt,'+style+'] plot coordinates {')
    for t,*v in rows:
        print('('+t+','+v[i-1]+')')
    print('};')
