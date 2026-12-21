"""Run the C replay and check every decision with direct scalar arithmetic."""
from pathlib import Path
import argparse,csv,io,subprocess,tempfile
from build import build

here=Path(__file__).resolve().parent
WEIGHTS={0:(1024,4194304),10:(110,39045157),15:(36,119304647),19:(15,286331153)}
Q=4_000_000
R=2_800_000
def trace(binary,m,nice,count,initial,jitter):
    raw=subprocess.check_output([str(binary),str(m),str(nice),str(count),str(initial),str(jitter)])
    records=list(csv.DictReader(io.StringIO(raw.decode())))
    assert len(records)==count
    w,z=WEIGHTS[nice]
    W=w*m+1024
    weights=[1024]+m*[w]
    def service(i,t):return t if i==0 else t*z//2**22
    v=[0]*(m+1)
    s=[0]*(m+1)
    d=[service(i,R)//(1+initial) for i in range(m+1)]
    steps=[0]*(m+1)
    rounds=[]
    max_abs=0
    def avg_num():return sum(x*y for x,y in zip(weights,v))
    for turn,record in enumerate(records,1):
        number,i,time,tail,h,zero,key,clipped,actual,peers,lo,hi=map(int,record.values())
        assert turn==number and 0<=i<=m
        center=avg_num()
        assert W*v[i]<=center
        assert d[i]==min(dd for vv,dd in zip(v,d) if W*vv<=center)
        assert (not jitter and time==Q and tail==0) or (jitter and 3800000<=time+tail<=4100000 and 0<=tail<=30000)
        steps[i]+=1
        s[i]+=time
        v[i]+=service(i,time)
        assert v[i]>=d[i]
        d[i]=v[i]+service(i,R)
        assert v[0]==h==actual==s[0] and sum(s[1:])==peers
        assert lo==min(v[1:]) and hi==max(v[1:])
        assert zero==avg_num()//W and key==h-zero
        assert clipped==max(-Q-R,min(Q+R,-key))
        max_abs=max(max_abs,abs(key))
        if i and min(steps[1:])>len(rounds):
            rounds.append((turn,-key))
            if not jitter and nice>0:
                D=service(1,Q)
                T=service(1,R)
                assert min(steps[1:])==max(steps[1:])
                assert lo==hi==len(rounds)*D
                assert -key>=m*w*(D-T+R-Q)//W
                if len(rounds)>1 and (m-1)*D>=m*(T-R):
                    assert -key<=m*w*(D-T+R)//W
                if m==32 and nice==19 and len(rounds)==2:
                    assert turn==180 and h==464000000 and zero==490212765
        if tail:
            s[i]+=tail
            v[i]+=service(i,tail)
            assert v[i]<d[i]
    return raw,rounds,max_abs

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--source',type=Path,help='local Linux v6.18.64 root')
    p.add_argument('--write',action='store_true',help='regenerate saved trace files')
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'replay'
        build(args.source,exe)
        count=0
        print('peers nice half jitter rounds second_end_turn second_lag_ns min_later_ns max_later_ns max_abs_ns')
        for m,nice in [(32,0),(4,15),(8,10),(32,10),(32,15),(16,19),(32,19),(48,19)]:
            for init,jitter in [(0,0),(1,0),(1,1)]:
                traces,ends,peak=trace(exe,m,nice,12000,init,jitter)
                count+=12000
                later=[x[1] for x in ends[1:]]
                print(m,nice,init,jitter,len(ends),*ends[1],min(later),max(later),peak)
                if (m,nice)==(32,19) and not jitter:
                    dest=here/('half.csv' if init else 'full.csv')
                    witness=b''.join(traces.splitlines(keepends=True)[:181])
                    if args.write:dest.write_bytes(witness)
                    assert witness==dest.read_bytes()
        print(count,'decisions checked')
if __name__=='__main__':main()
