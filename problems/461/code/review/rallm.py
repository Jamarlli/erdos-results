import sys, random; sys.path.insert(0,__file__.rsplit('/',1)[0]); from rcheck import profiles, value
t=2000
def rates(n):
    ps,prof=profiles(n,t); vals=[value(p) for p in prof]
    nbig=[sum(1 for p in pr if p*p>t) for pr in prof]
    res=[]
    for lo,hi in ((t**.5,t**.6),(t**.6,t**.7)):
        a=b=c=d=0
        for i in range(t):
            k=sum(1 for p in prof[i] if lo<p<=hi)
            if k: 
                a+=k; b+=k*(vals[i]>=t)
                if nbig[i]<2: c+=1; d+=(vals[i]>=t)
        res.append((round(b/a,3),round(d/c,3)))
    return res
n=int(open('data/a2000_s5_n.txt').read()); print('cert (all-mult, unstacked):',rates(n))
rng=random.Random(7); R=[rates(rng.getrandbits(8000)) for _ in range(20)]
import statistics as st
print('random mean (all-mult, unstacked):',[(round(st.mean(r[j][0] for r in R),3),round(st.mean(r[j][1] for r in R),3)) for j in range(2)])
