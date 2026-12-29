"""List metacyclic group names Z_m x|_r Z_k (groups.py naming) with order in [nmin, nmax],
k in [kmin, kmax], k even, r of multiplicative order >= omin (default: exactly k) mod m.
Usage: python t5_list.py nmin nmax kmin kmax [omin]
"""
import sys
from math import gcd

nmin, nmax, kmin, kmax = map(int, sys.argv[1:5])
omin = int(sys.argv[5]) if len(sys.argv) > 5 else None
out = []
for n in range(nmin, nmax + 1):
    for k in range(kmin, kmax + 1):
        if n % k or k % 2:
            continue
        m = n // k
        if m < 3:
            continue
        seen = set()
        for r in range(2, m):
            if gcd(r, m) != 1 or pow(r, k, m) != 1:
                continue
            o = next(j for j in range(1, k + 1) if pow(r, j, m) == 1)
            if (omin is None and o != k) or (omin is not None and o < omin):
                continue
            sub = frozenset(pow(r, j, m) for j in range(k))
            if sub in seen:
                continue
            seen.add(sub)
            out.append('meta_%d_%d_%d' % (m, k, r))
print(' '.join(out))
