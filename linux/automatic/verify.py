"""Hash check the stable tree, extract unedited scheduler functions and replay."""
from pathlib import Path
import sys,argparse,hashlib,os,re,subprocess,tempfile,urllib.request

here=Path(__file__).resolve().parent
def extract(root,dest):
    raw={}
    for f in [here/'sources.sha256',here.parent/'replay'/'sources.sha256']:
        for line in f.read_text().splitlines():
            digest,name=line.split()
            if name not in ['kernel/sched/'+x for x in ['fair.c','sched.h','pelt.c','pelt.h','sched-pelt.h','topology.c']]:
                continue
            if root:
                contents=(root/name).read_bytes()
            else:
                url='https://raw.githubusercontent.com/gregkh/linux/v6.18.64/'+name
                with urllib.request.urlopen(url,timeout=40) as r:
                    contents=r.read()
            assert hashlib.sha256(contents).hexdigest()==digest
            raw[Path(name).name]=contents.decode()
    def body(name,*pairs):
        lines=raw[name].splitlines(keepends=True)
        return ''.join(f'\n#line {a} "kernel/sched/{name}"\n'+''.join(lines[a-1:b]) for a,b in pairs)
    pelt=body('sched-pelt.h',(5,15))+body('pelt.h',(45,50))
    pelt+=body('pelt.c',(32,268),(307,334))
    fair=body('fair.c',(1159,1175),(1204,1240),(3840,3855),(4821,4896),
              (9455,9496),(10208,10262),(10409,10412),(10426,10492),
              (10582,10615),(10639,10725),(10740,10883),(10967,11073),
              (11081,11245),(11324,11386),(11394,11562),(11596,11729),(12339,12361),(10157,10164))+body('sched.h',(250,251))
    topology=raw['topology.c'].splitlines()
    assert 'sd->imbalance_pct = 117;' in topology[1695]
    assert 'sd->imbalance_pct = 110;' in topology[1692]
    z=[int(s,16) for s in re.findall('0x[0-9a-f]+',raw['sched-pelt.h'])]
    assert len(z)==32 and all(x*50**i<=2**32*49**i for i,x in enumerate(z))
    assert 50**32<=2*49**32 and 47742*49**512<2*50**512
    assert max(z[1:])*1000<=979*2**32
    from cycle import certificate
    certificate(z)
    (dest/'selected.h').write_text(pelt+fair)

def check_forks():
    # Every point in each box gives the same next fork, including the
    # switch between a one-thread fully busy CPU and an overloaded CPU.
    a=b=1
    for n in range(2,26):
        assert a>=b and n==a+b
        if n in (13,25):
            assert (a,b)==({13:(7,6),25:(13,12)}[n])
        if 100*a<=117*b:
            assert 100*(1025*a+1)<=117*(1023*b-1)
            a+=1
        else:
            assert 117*(1025*b+1)<100*(1023*a-1)
            b+=1
    assert (a,b)==(14,12)
    for w in range(1,15):
        assert 48*1024*w < 46718*(w+1)
    print('Verified the decay table, integer envelopes and all 24 fork comparisons.',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--source',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp)
        extract(args.source,d)
        check_forks()
        subprocess.run([os.getenv('CC','cc'),'-O2','-Wall','-Wno-unused-variable',
                        '-Wno-unused-but-set-variable','-std=gnu11','-I',str(d),
                        str(here/'replay.c'),'-o',str(d/'run')],check=True)
        subprocess.run([str(d/'run')],check=True)
        sys.path.insert(0,str(here.parent/"replay"))
        from build import build
        build(args.source,d/"local",pairwise=True,entry=here/"local.c")
        subprocess.run([str(d/"local")],check=True)
