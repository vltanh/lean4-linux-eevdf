"""Compile pinned scheduler functions, then check service totals independently."""
import argparse,itertools,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'replay'))
from build import build

T,R,Q=4000000,2800000,1<<22

def verify(exe):
    def run(*args):
        return subprocess.check_output([str(exe),*map(str,args)],text=True).strip()
    def test(letter,name,n,x,y,*want):
        result=run(letter,n,x,y)
        assert result==','.join(map(str,[name,n,x,x if letter=='t' else y,*want])),result
        print(result)
    table=[tuple(map(int,row.split(','))) for row in run().splitlines()]
    assert [row[0] for row in table]==list(range(-20,20))
    print('nice,weight,reciprocal,advance,deadline,split_ns')
    for i,w,z,d,s in table:
        assert d==T*z//Q and s==R*z//Q and 0<s<d
        split=0
        if i:
            choices=itertools.chain([T//2],range(1000000,1000101))
            split=next(x for x in choices if x*z%Q>T*z%Q)
            assert split*z//Q<s<=d-1 and (T-split)*z//Q+split*z//Q==d-1
        print(i,w,z,d,s,split,sep=',')
    same=[(a[0],b[0]) for a,b in itertools.combinations(table,2) if a[1]*a[3]==b[1]*b[3]]
    assert same==[(4,14),(18,19)] and sum(r[3]%2 for r in table)==24
    print('Equal products:',same)
    print('move or sparse or aligned,periods,e_ns,p_ns,K_ns,B_ns')
    for e,p in itertools.product([1400000,1600000,1800000],[2200000,2400000,2600000]):
        for mode,name,n in [('m','move',10000),('s','sparse',128)]:
            k=2*n*T+(n*(n-1)//2*T if mode=='s' else 0)
            test(mode,name,n,e,p,k,k+n*(p-e))
    test('a','aligned',10000,0,0,10000*T,20000*T)
    print('groups,ticks,small,big,w1,d1,w2,d2,K,B,other')
    for lo,hi,ticks in [(4750,9500,126314),(4750,9500,1263140),(100,200,5999999),(100,100,4000)]:
        x,y=[(v*1024+50)//100 for v in (lo,hi)]
        a,b=[T if w==1024 else T*((2**32-1)//w)//Q for w in (x,y)]
        i,j=divmod(ticks*b,a+b)
        assert not j and (ticks-i)%2==0
        test('h','groups',ticks,lo,hi,x,a,y,b,i,(ticks-i)//2,(ticks-i)//2)
    print('pair,ticks,niceK,niceB,split_ns,K,B')
    test('f','pair',8995121,0,1,0,4995121,4000000)
    test('t','pair',9990241,1,2000000,2000000,4995120,4995121)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--source',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'pair'
        build(args.source,exe,pairwise=True)
        verify(exe)
