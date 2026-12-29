"""Exhaustive check of the covering-density formula on a small prime set.

For L and a small B, take the primes p <= B whose sequence 2^(2^k) mod p has
period dividing L from k = 60 on (direct iteration), set M = their product,
and for every n in [0, M) test directly whether each k in [60, 60+L) has some
such p dividing n + 2^(2^k).  Compares the count / M with the exact value that
cover_iiic.py writes for the same L and B.
Usage: exhaust_iiic.py L B certificate_file
"""
import sys
from fractions import Fraction
import numpy as np

L, B, certfile = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
K = 60
used = []
for p in range(2, B + 1):
    if any(p % q == 0 for q in range(2, int(p ** 0.5) + 1)):
        continue
    xs = []
    x = 2 % p
    for k in range(K + L + 1):
        xs.append(x)
        x = x * x % p
    if xs[K] == xs[K + L]:
        used.append((p, [xs[K + j] for j in range(L)]))
M = 1
for p, _ in used:
    M *= p
n = np.arange(M, dtype=np.int64)
allcov = np.ones(M, dtype=bool)
for j in range(L):
    cov = np.zeros(M, dtype=bool)
    for p, w in used:
        cov |= (n + w[j]) % p == 0
    allcov &= cov
count = int(allcov.sum())
line = [l for l in open(certfile) if l.startswith("P_cover=")][0]
num, d = line.split("=")[1].strip().split("/")
cert = Fraction(int(num), int(d))
print(f"L={L} B={B} primes={[p for p, _ in used]} M={M} covered={count}")
print("MATCH" if Fraction(count, M) == cert else f"MISMATCH {count/M} vs {float(cert)}")
