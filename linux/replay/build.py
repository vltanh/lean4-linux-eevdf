"""Compile unmodified selected scheduler functions and the kernel RB tree in userspace.
Use a checkout of gregkh/linux v6.18.64 or the eight pinned files. No modules or privileges.
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,os,subprocess,urllib.request
here=Path(__file__).resolve().parent
def build(source,output,tick=4000000, dynamic=False, pairwise=False, entry=None):
    files={}
    for line in (here/'sources.sha256').read_text().splitlines():
        digest,name=line.split()
        if source:
            raw=(source/name).read_bytes()
        else:
            with urllib.request.urlopen('https://raw.githubusercontent.com/gregkh/linux/v6.18.64/'+name,timeout=40) as resp:
                raw=resp.read()
        if sha256(raw).hexdigest()!=digest:
            raise ValueError('Unexpected Linux input '+name)
        files[name]=raw.decode().splitlines(keepends=True)
    def extract(name,*ranges):
        return ''.join(f'\n#line {lo} "{name}"\n'+''.join(files[name][lo-1:hi]) for lo,hi in ranges)
    fair='kernel/sched/fair.c'
    with TemporaryDirectory() as t:
        p=Path(t)
        with (p/'selected.h').open('w') as out:
            for name in ('include/linux/rbtree_types.h','include/linux/rbtree.h',
                         'include/linux/rbtree_augmented.h','lib/rbtree.c'):
                out.write('\n#line 1 "'+name+'"\n')
                out.writelines('\n' if s.startswith('#include') else s for s in files[name])
            if pairwise: out.write('\n#define PAIRWISE 1\n')
            if dynamic or pairwise: out.write('\n#define DYNAMIC 1\n')
            out.write('\n#include "adapter.h"\n')
            out.write(extract('kernel/sched/sched.h',(148,157)))
            out.write(extract('kernel/sched/core.c',(10331,10358)))
            out.write(extract('kernel/sched/features.h',(1,67)))
            if pairwise:
                out.write('#include "pairs.h"\n')
                out.write(extract('kernel/sched/sched.h',(259,262)))
                out.write(extract(fair,(4097,4150)))
            out.write(extract(fair,(72,72),(79,80),(192,221),(228,296),(527,1094),
                                  (1121,1121),(1127,1150),(1242,1279),(1294,1341),
                                  (5315,5421),(5506,5510),(5642,5682),(5693,5708),
                                  (5711,5758),(9115,9146)))
            if pairwise:
                out.write('#define CONFIG_FAIR_GROUP_SCHED 1\n')
                out.write(extract(fair,(9151,9232),(13608,13625)))
            if dynamic or pairwise:
                out.write(extract(fair,(3768,3790),(5429,5493),(5514,5640),(7054,7083),
                                      (8913,8918),(8981,9113)))
        driver=here.parent/'pairwise' if pairwise else (here.parent/'dynamic' if dynamic else here)
        subprocess.run([os.getenv('CC','cc'),'-std=gnu11','-O2','-fno-strict-aliasing',
                        '-fwrapv',f'-DTICK_NSEC={int(tick)}UL','-Wall','-Wno-unused-function','-Wno-unused-variable','-Wno-unused-but-set-variable',
                        '-I',str(p),'-I',str(here),'-I',str(driver),'-I',str(here.parent/'dynamic'),str(entry or driver/'run.c'),'-o',str(output)],check=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=Path,help='local pinned Linux source root, otherwise download')
    parser.add_argument('--out',type=Path,default=Path('replay'))
    args=parser.parse_args()
    build(args.source,args.out)
