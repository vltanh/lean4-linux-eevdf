"""Direct deterministic schedules against the two closed-form caps.
All scores are integers, scaled by the relevant denominator.
"""
from math import gcd
from itertools import product

def counts(a,b,tieK,turns):
    i=j=0
    yield i,j
    for _ in range(turns):
        if i*a<j*b or (tieK and i*a==j*b):
            i+=1
        else:
            j+=1
        yield i,j

def rise(words):
    low=best=0
    for value in words:
        low=min(value,low)
        best=max(best,value-low)
    return best

def check():
    pairs=trees=coprime=0
    for a,b,tie in product(range(1,33),range(1,33),range(2)):
        g=gcd(a,b)
        period=(a+b)//g
        turns=list(counts(a,b,tie,2*period))
        for num,den in [(a,b),(5*a+1,5*b),(a+b,b),(a+3*b,b)]:
            seen=rise(den*j-num*i for i,j in turns)
            cap=max(den*(((u+1)*a+b-1)//b)-num*u for u in range(b//g))
            assert seen==cap
            pairs+=1
        for m in range(1,9):
            common=gcd(a//g,m)
            whole=period*(m//common)
            turns2=list(counts(a,b,tie,2*whole))
            for child in range(m):
                seen=rise(m*b*((j+m-1-child)//m)-a*i for i,j in turns2)
                cap=a+b-g+b*(m-1)
                assert seen<=cap
                if common==1:
                    assert seen==cap
                    coprime+=1
                trees+=1
    print(f'{pairs} pair formulas, {trees} child bounds including {coprime} exact coprime cases passed.')

if __name__=='__main__':
    check()
