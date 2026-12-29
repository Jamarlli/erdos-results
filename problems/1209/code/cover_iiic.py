"""Erdos #1209 (iii.c): exact density of the 'covered' shifts.

Fix L.  Use p = 2 (cycle length 1, residue 0) and every odd prime p <= B from
the cycle table with L_p | L.  A shift n is covered if for every class
r mod L there is a used prime p with -n = c_p(r) (mod p), where c_p(r) is the
cycle value 2^(2^k) mod p for k = r (mod L), k large.  Then every term
n + 2^(2^k) with k large is divisible by some used prime and larger than it,
so composite.  By CRT the residues n mod p are independent and uniform, and
since the L_p cycle values are distinct,
    P(R uncovered by p) = 1 - h_{L_p}(R)/p,  h_l(R) = |{r mod l : r in R}|.
Inclusion-exclusion over R in Z/L:
    P(cover) = sum_R (-1)^|R| prod_{l | L} f_l(h_l(R)),
    f_l(h) = prod_{p used, L_p = l} (1 - h/p).
Subsets are grouped by (|R|, h_l(R) for l | L) and the sum is done in exact
rationals.  Usage: cover_iiic.py cycles_file B L [L ...]   (prints exact value
as a fraction in the file data/cover_iiic_L<L>.txt and a float summary)
"""
import sys
from fractions import Fraction
from collections import Counter
from math import gcd

cyc, B = sys.argv[1], int(sys.argv[2])
Ls = [int(x) for x in sys.argv[3:]]

primes_by_l = {1: [2]}
for line in open(cyc):
    if line.startswith("#"):
        continue
    p, a, m, l = map(int, line.split())
    if p <= B:
        primes_by_l.setdefault(l, []).append(p)


def group_counts(L, divs):
    """Counter over subsets R of Z/L of key (|R|, (h_l(R))_{l in divs})."""
    cnt = Counter()
    full = (1 << L) - 1
    for R in range(1 << L):
        key = [bin(R).count("1")]
        for l in divs:
            f = 0
            x = R
            mask = (1 << l) - 1
            while x:
                f |= x & mask
                x >>= l
            key.append(bin(f).count("1"))
        cnt[tuple(key)] += 1
    return cnt


for L in Ls:
    divs = [l for l in range(1, L + 1) if L % l == 0 and l in primes_by_l]
    f = {}
    for l in divs:
        for h in range(l + 1):
            v = Fraction(1)
            for p in primes_by_l[l]:
                v *= Fraction(p - h, p)
            f[(l, h)] = v
    cnt = group_counts(L, divs)
    total = Fraction(0)
    for key, c in cnt.items():
        s = key[0]
        term = Fraction(c)
        for l, h in zip(divs, key[1:]):
            term *= f[(l, h)]
        total += term if s % 2 == 0 else -term
    used = sum(len(primes_by_l[l]) for l in divs)
    with open(f"cover_iiic_L{L}_B{B}.txt", "w") as out:
        out.write(f"L={L} B={B} primes_used={used} divisors_used={divs}\n")
        out.write(f"P_cover={total.numerator}/{total.denominator}\n")
    print(f"L={L:3d} primes={used:5d} groups={len(cnt):6d} P(cover)={float(total):.12f} "
          f"upper density iii.c <= {float(1 - total):.12f}", flush=True)
