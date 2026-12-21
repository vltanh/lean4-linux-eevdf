"""Enumerate all phases from the tick interval on K, with no modular inverse."""
from math import gcd

tick,request=4000000,2800000
D=tick*286331153//2**22
S=request*286331153//2**22
length=tick//gcd(tick,D)
counts={}
ties=[]
for p in range(1,length+1):
    lower=p*D+S-request
    first=(lower+tick-1)//tick
    last=(lower+tick)//tick
    if first!=last:
        ties.append(p)
        continue
    H=first*tick
    key=(1024*H+480*((p+1)*D))//1504-H
    counts[key]=counts.get(key,0)+1
assert ties==[919999]
assert (min(counts),max(counts))==(25761702,27038297)
assert len(counts)==max(counts)-min(counts)+1
print('rounds',length,'boundary tie indices p',ties)
print('distinct nanosecond values without the tie',len(counts))
print('minimum',min(counts),'maximum',max(counts))
print('multiplicities without the tie',min(counts.values()),max(counts.values()))
