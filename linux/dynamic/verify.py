"""Check the main identities and additional boundary points against the Linux C driver."""
import argparse,sys,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'replay'))
from build import build

T=4_000_000
R=2_800_000
def check(exe,mode,n,p,b):
    trace=subprocess.check_output([str(exe),*map(str,[mode,n,p,b])],text=True)
    fields=list(map(int,trace.strip().split(',')))
    assert fields[:4]==[mode,n,p,b]
    t,k,y,j,d,drops=fields[4:]
    assert k+y==t
    if mode==3:
        assert 0<b<p<T-R and n==1 and j==T
        # GPS serves the first b completely. On the second release
        # it has 2T-p time units to serve a job larger than 2T.
        assert y==b+2*T-p and d==2*y-2*b-(2*T-p)
        assert 2*k+d==2*(2*T+p-b)+(2*T-p)
    else:
        assert d==y-j and 2*d<=t+T-2*j and y==n*b
        if mode==1:
            assert R<p<T and k==y==n*T and not j and not drops
            assert 2*d==t
        else:
            assert p<R and T-p<b<T and 2*b>2*T-p and T-b<R
            assert t==3*T*n and j==n*(T-p) and drops==n and d==n*(b+p-T)
    return trace.rstrip()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--source',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'pair'
        build(args.source,exe,dynamic=True)
        print('mode,n,phase_ns,burst_or_epsilon_ns,total_ns,K_ns,B_ns,joint_K_ns,twice_deficit_ns,delayed_removals')
        for p in [R+1,3_000_000,T-1]:
            print(check(exe,1,10000,p,T))
        for p in [1_600_000,2_000_000,2_600_000]:
            for b in [3_300_000,3_500_000,3_900_000]:
                print(check(exe,2,10000,p,b))
        for p,b in [(200_000,100_000),(1000,100),(4,2)]:
            print(check(exe,3,1,p,b))
if __name__=='__main__':main()
