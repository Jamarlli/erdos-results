"""Referee scan: f(n,t) for small n (heights n ~ t^u), every block start n = 0, step, 2 step, ...
Averaging at height t^2 gives min_n f(n,t)/t <= 1 - log 2 + o(1) asymptotically (Pr_Huang, via
Davis's note); this shows how far that is from its limit at a fixed t.  f is computed from the
definition: s_t(m) = product of the prime powers p^v || m with p < t.
usage: python smallheight.py t Nmax step     (e.g. 2000 16000000 2000; about 400 MB of RAM)
"""
import sys
import numpy as np

t, Nmax, step = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
L = Nmax + t + 1
# s[m] = t-smooth part of m, built by multiplying in p^v for each prime p < t
s = np.ones(L, dtype=np.int64)
isp = np.ones(t, dtype=bool); isp[:2] = False
for i in range(2, int(t ** 0.5) + 1):
    if isp[i]:
        isp[i * i::i] = False
for p in np.nonzero(isp)[0]:
    p = int(p); q = p
    while q < L:
        s[q::q] *= p
        q *= p
best = (10 ** 9, None)
rows = []
for n in range(0, Nmax + 1, step):
    f = len(np.unique(s[n + 1:n + t + 1]))
    rows.append((n, f))
    if f < best[0]:
        best = (f, n)
# report by height bands
import math
bands = {}
for n, f in rows:
    if n < t:
        continue
    u = round(math.log(n) / math.log(t), 1)
    bands.setdefault(u, []).append(f)
for u in sorted(bands):
    v = bands[u]
    print(f"u~{u}: blocks={len(v)} mean f/t={np.mean(v)/t:.4f} min f={min(v)}")
print(f"t={t} best f={best[0]} at n={best[1]} ratio={best[0]/t:.4f}")
