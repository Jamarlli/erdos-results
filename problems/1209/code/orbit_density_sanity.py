import sys
from sympy import primerange, n_order
P=int(sys.argv[1])
prod=1.0; s=0.0; checks=[1000,3000,10000,30000,100000,300000]
for p in primerange(2,P+1):
    if p==2: O=1
    else:
        N=n_order(2,p*p); a=0
        while N%2==0: N//=2; a+=1
        T=N
        O=max(a,1)-1+(n_order(2,T) if T>1 else 1)
        if p<200:  # brute-force check
            q=p*p; x=4%q; seen=set()
            while x not in seen: seen.add(x); x=x*x%q
            assert len(seen)==O,(p,len(seen),O)
    prod*=1-O/(p*p); s+=O/(p*p)
    if checks and p>checks[0]:
        print(checks.pop(0),prod,s,flush=True)
print(P,prod,s)
