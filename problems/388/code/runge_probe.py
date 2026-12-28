# sanity probe only: Runge bound for P_k(x)+1=y^2, k even. X=2x+k-1, F(X)=prod(X^2-(2j-1)^2)+2^k = (2^{k/2} y)^2
from fractions import Fraction
from math import lcm
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def ev(p,t): 
    s=0
    for c in reversed(p): s=s*t+c
    return s
for k in range(6,62,2):
    m=k//2
    F=[1]
    for j in range(1,m+1): F=mul(F,[-(2*j-1)**2,0,1])  # low->high
    F[0]+=2**k
    G=[Fraction(0)]*(m+1); G[m]=Fraction(1)
    for d in range(m-1,-1,-1):
        G2=mul(G,G)
        G[d]=Fraction(F[m+d]-G2[m+d],2)
    G2=mul(G,G); R=[F[i]-G2[i] for i in range(2*m+1)]
    assert all(R[i]==0 for i in range(m,2*m+1))
    D=lcm(*[g.denominator for g in G])
    Gi=[int(g*D) for g in G]; Ri=[int(r*D*D) for r in R[:m]]
    # largest t where inequality |Ri(t)| < 2|Gi(t)|-1 fails, scanning up to 10^5 (sanity only)
    import math
    e=max(i for i,r in enumerate(Ri) if r) if any(Ri) else -1
    print(k,'degR',e,'m',m,'logD',round(math.log10(D),1),'est log10 X0 %.1f'%(math.log10(abs(Ri[e])*D/2+1)/(m-e)) if e>=0 else 'R=0', flush=True); continue
    last=None
    for t in range(0,20001):
        if not (abs(ev(Ri,t)) < 2*abs(ev(Gi,t))-1): last=t
    print(k, 'D=',D, 'R zero?', all(r==0 for r in Ri), 'last failing X<=20000:', last, flush=True)
