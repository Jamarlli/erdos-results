import sys, random, math; sys.path.insert(0,__file__.rsplit('/',1)[0]); from rcheck import analyse, primes_lt
from fractions import Fraction
rng=random.Random(99)
for t,S in ((200,100),(400,60),(2000,15),(4000,6)):
    fs=[];gs=[]
    for _ in range(S):
        o,_,_=analyse(rng.getrandbits(16000),t); fs.append(o['f']); gs.append(o['ge_t'])
    H=sum(Fraction(1,d) for d in range(1,t)); Pp=Fraction(1)
    for p in primes_lt(t): Pp*=Fraction(p-1,p)
    print(t,'mean f/t=%.4f'%(sum(fs)/S/t),'mean ge_t/t=%.4f'%(sum(gs)/S/t),'exact=%.4f'%(1-float(H*Pp)),'limit 1-e^-g=%.4f'%(1-math.exp(-0.5772156649)))
