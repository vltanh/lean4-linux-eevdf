"""Independent integer check of the automatic three-job return.
The mobile job is 0. The permanent residents of CPUs 0 and 1 are 1 and 2.
CPU and entity signals are raw sums [load,runnable,util], always sampled
after a segment crossing or a transfer. Only 2 ms and 4 ms updates occur.
"""

def certificate(z):
    assert len(z)==32
    # PELT clocks are synchronous, with phase measured in nanoseconds.
    tick=4000000
    period=1048576
    M=47742
    phase=0
    D=M-1024
    def seed():
        return [0]*3
    queues=[seed(),seed()]
    jobs=[seed() for _ in range(3)]
    members=[[],[]]
    current=[None,None]
    def mean(q):
        return [v//D for v in q]
    def attach(i,c,new):
        u=mean(queues[c])[2]
        val=0 if u>=1024 else (1024-u)//2
        if new:
            if u:
                val=min(val,u*1024//(mean(queues[c])[0]+1))
            avg=[1024,val,val]
        else:
            avg=[jobs[i][0]*1024//D,*mean(jobs[i])[1:]]
        jobs[i]=[avg[0]*D//1024,avg[1]*D,avg[2]*D]
        members[c].append(i)
        for k in range(3):
            queues[c][k]+=jobs[i][k]*(1024 if k==0 else 1)
    def transfer(src,dst,i):
        avg=mean(queues[src])
        player=[jobs[i][0]*1024//D,*mean(jobs[i])[1:]]
        members[src].remove(i)
        for k in range(3):
            queues[src][k]=max(0,queues[src][k]-jobs[i][k]*(1024 if k==0 else 1),
                               (avg[k]-player[k])*(M-1024))
        attach(i,dst,False)
    def charge(ns):
        nonlocal phase,D
        prev=phase//1024
        p,phase=divmod(phase+ns,period)
        assert 1<=p<32
        def decay(x):return (x*z[p])//(1<<32)
        D=M-1024+phase//1024
        add=D-decay(M)+decay(1024-prev)
        for c,ids in enumerate(members):
            n=len(ids)
            for k,weight in enumerate((1024*n,1024*n,1024*int(n>0))):
                queues[c][k]=decay(queues[c][k])+weight*add
            for i in ids:
                for k,weight in enumerate((1,1024,1024*int(i==current[c]))):
                    jobs[i][k]=decay(jobs[i][k])+weight*add
    attach(1,0,True)
    current[0]=1
    for _ in range(263):charge(tick)
    attach(2,1,True)
    current[1]=2
    for _ in range(1025):charge(tick)
    charge(tick//2)
    attach(0,0,True)
    charge(tick//2)
    current[0]=0
    # Both last_balance fields start at 0. The second CPU is idle
    # through 263, then busy. Idle passes are one tick apart.
    origin=263+1025+1
    due=[15-origin%15,15-(origin-263)%15]
    assert due==[1,9]
    failures=[0,0]
    turns=[0,0,0]
    moves=[]
    prices=[]
    def snapshot(t):
        return (phase,tuple(map(tuple,queues+jobs)),tuple(tuple(sorted(m)) for m in members),
                tuple(current),tuple(d-t for d in due),tuple(failures))
    # The waiting peer's price is sampled before its dequeue update.
    # At a transfer, use its updated sums. Both objects cross a segment at
    # every step, so the next tick's averages can be computed from the sums.
    for t in range(1,49451):
        h=0 if len(members[0])==2 else 1
        w,=[j for j in members[h] if j!=current[h]]
        assert current[h]==(0 if t%2 else h+1) and current[1-h]==2-h
        for i in current:turns[i]+=1
        price=jobs[w][0]*1024//D
        charge(tick)
        dst=1-h
        if due[h]==t:
            assert mean(queues[h])[2]>=876
            failures[h]=0
            due[h]=t+15
        if due[dst]==t:
            assert mean(queues[h])[2]>=876 and mean(queues[dst])[2]>=876
            a,b=[mean(queues[c])[0] for c in (h,dst)]
            budget=(a-b)//2
            cost=price*a//(a+1)
            assert budget>0 and cost>16
            f=failures[dst]
            prices.append((f,cost,budget))
            due[dst]=t+7
            if (cost>>f)>budget:
                failures[dst]+=1
            else:
                assert w==0 and f==1
                transfer(h,dst,w)
                moves.append(t)
                failures[dst]=0
                h=dst
        current[h]=w
        if t==4394:
            start=snapshot(t)
            base=turns.copy()
    assert moves==list(range(16,49451,22))
    assert turns==[24725,37089,37086]
    assert snapshot(49450)==start
    increments=tuple(x-y for x,y in zip(turns,base))
    assert increments==(22528,33792,33792)
    print('Integer return',4394,49450,'period',45056,'service in ticks',increments)
    for f in (0,1):
        pairs=sorted(set((p,b) for j,p,b in prices if j==f))
        print('failures',f,'price and budget',pairs)
