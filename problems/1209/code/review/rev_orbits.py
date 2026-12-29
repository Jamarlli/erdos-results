# Reviewer's independent check of r_p = |{2^(2^k) mod p^2 : k >= 0}| for p <= B,
# and a rigorous upper bound for prod (1 - r_p/p^2).  Standard library only.
# Usage: rev_orbits.py CERT B
import sys
from math import gcd

cert, B = sys.argv[1], int(sys.argv[2])

spf = list(range(B + 1))
i = 2
while i * i <= B:
    if spf[i] == i:
        for j in range(i * i, B + 1, i):
            if spf[j] == j:
                spf[j] = i
    i += 1
primes = [p for p in range(2, B + 1) if spf[p] == p]

def fac(n):  # n <= B
    f = {}
    while n > 1:
        q = spf[n]
        f[q] = f.get(q, 0) + 1
        n //= q
    return f

def order(g, mod, mult, mf):
    # smallest e | mult with g^e = 1 mod mod; mf = factorisation of mult
    assert pow(g, mult, mod) == 1
    e = mult
    for q in mf:
        while e % q == 0 and pow(g, e // q, mod) == 1:
            e //= q
    return e

def lcm(a, b):
    return a // gcd(a, b) * b

def ord_odd(m):  # order of 2 mod odd m <= B, via Carmichael lambda
    if m == 1:
        return 1
    lam, lamf = 1, {}
    for q, e in fac(m).items():
        lam = lcm(lam, q ** (e - 1) * (q - 1))
    lf = fac(lam) if lam <= B else None
    if lf is None:  # cannot happen for m <= B
        raise SystemExit("lambda too big")
    return order(2, m, lam, lf)

mine = {}
for p in primes:
    if p == 2:
        mine[2] = 2  # 2^(2^0)=2, 2^(2^k)=0 mod 4 for k>=1
        continue
    f = fac(p - 1)
    ff = dict(f); ff[p] = 1
    N = order(2, p * p, p * (p - 1), ff)          # ord_{p^2}(2) from scratch
    a = (N & -N).bit_length() - 1
    T = N >> a
    # T = p^e * m with m | p-1 odd
    e = 0; m = T
    while m % p == 0:
        m //= p; e += 1
    oT = ord_odd(m)
    if e:
        d = order(2, p, p - 1, f)
        oT = lcm(oT, d * (p if e >= 2 else 1))   # e<=1 always since N | p(p-1)
        assert e == 1
    # direct check that oT is the exact order of 2 mod T
    assert pow(2, oT, T) == 1 if T > 1 else True
    mine[p] = a + oT

# compare with certificate (only the r column, 6th field)
cnt = 0; bad = 0
with open(cert) as fh:
    for line in fh:
        if line.startswith('#'):
            continue
        x = line.split()
        p, r = int(x[0]), int(x[5])
        cnt += 1
        if mine.get(p) != r:
            bad += 1
            if bad < 10:
                print("MISMATCH", p, r, mine.get(p))
print("cert lines", cnt, "my primes", len(primes), "mismatches", bad)

# brute-force orbit sizes for small p
for p in primes:
    if p > 1500:
        break
    s = set(); x = 2 % (p * p)
    while x not in s:
        s.add(x); x = x * x % (p * p)
    assert len(s) == mine[p], p
print("brute orbit check ok for p <= 1500")

# rigorous bound: log(1-x) <= -x - x^2/2 ; S_low = sum floor-scaled lower bounds
SC = 10 ** 30
S = 0
for p in primes:
    r, q = mine[p], p * p
    S += (r * SC) // q + (r * r * SC) // (2 * q * q)  # floors -> lower bound
# compare S/SC with 727*ln10; ln10 < 2.30258509300 (ln10 = 2.302585092994...)
LN10_UP = 230258509300  # /1e11
lhs = S * 10 ** 11
rhs = 727 * LN10_UP * SC
print("S_low ~", S / SC, " need >", 727 * 2.302585093)
print("product < 10^-727:", lhs > rhs)
# with only -x (no x^2/2 term)
S1 = sum((mine[p] * SC) // (p * p) for p in primes)
print("S1 (only -x) ~", S1 / SC, ">", 727 * 2.302585093, S1 * 10 ** 11 > rhs)
# float estimate of log10 of the product
import math
L = sum(math.log1p(-mine[p] / (p * p)) for p in primes) / math.log(10)
print("float log10 product ~", L)
for P in (10 ** 3, 10 ** 4, 10 ** 5):
    print(P, sum(math.log1p(-mine[p] / (p * p)) for p in primes if p <= P) / math.log(10))
