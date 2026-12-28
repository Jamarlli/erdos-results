import sys; sys.path.insert(0,__file__.rsplit('/',1)[0]); from rcheck import analyse, primes_lt
from math import gcd, prod
n=int(open('data/a2000_s5_n.txt').read()); t=2000
out,vals,prof=analyse(n,t)
P=prod(primes_lt(t))
ok=all((n+1+i)%vals[i]==0 and gcd((n+1+i)//vals[i],P)==1 for i in range(t))
print('all 2000 positions: s|m and m/s t-rough:',ok,' distinct:',len(set(vals)))
# brute-force m(t) for small t over a full period
for t in range(2,11):
    ps=primes_lt(t); M=1
    for p in ps:
        q=p
        while q<t: q*=p
        M*=q
    best=min(analyse(n0,t)[0]['f'] for n0 in range(M)) if M<=60000 else None
    print('t',t,'M',M,'m(t)=',best,'floor(t/2)+1=',t//2+1)
