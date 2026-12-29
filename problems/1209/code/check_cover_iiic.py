"""Independent check of the iii.c covering density (Erdos #1209).

Different data and method from cover_iiic.py:
* primes come from a sieve, cycles from direct iteration x -> x^2 mod p
  starting at x_0 = 2 (no multiplicative orders, no PARI);
* a prime is used iff x_K = x_{K+L} with K = 60 (then, the map being
  deterministic, x_k for k >= K depends only on k mod L);
* the probability is computed by a dynamic programme over primes on the exact
  distribution of the covered subset of Z/L (no inclusion-exclusion), with
  integer arithmetic over the common denominator prod p.
Usage: check_cover_iiic.py L B certificate_file
Checks that the result equals the fraction in the certificate file.
"""
import sys
from fractions import Fraction

L, B, certfile = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
K = 60


sieve = bytearray([1]) * (B + 1)
sieve[0:2] = b"\x00\x00"
for i in range(2, int(B ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i :: i] = bytearray(len(range(i * i, B + 1, i)))

FULL = (1 << L) - 1
dist = {0: 1}          # covered-set bitmask -> numerator
den = 1
used = 0
for p in range(2, B + 1):
    if not sieve[p]:
        continue
    x = 2 % p
    for _ in range(K):
        x = x * x % p
    window = []        # window[j] = x_{K+j}, class r = (K+j) mod L
    for _ in range(L):
        window.append(x)
        x = x * x % p
    if x != window[0]:
        continue       # period does not divide L
    used += 1
    masks = {}
    for j, c in enumerate(window):
        r = (K + j) % L
        masks[c] = masks.get(c, 0) | (1 << r)
    new = {}
    stay = p - len(masks)        # residues -n not on the cycle
    for S, w in dist.items():
        new[S] = new.get(S, 0) + w * stay
        for U in masks.values():
            T = S | U
            new[T] = new.get(T, 0) + w
    dist = new
    den *= p

P = Fraction(dist.get(FULL, 0), den)
line = [l for l in open(certfile) if l.startswith("P_cover=")][0]
num, d = line.split("=")[1].strip().split("/")
cert = Fraction(int(num), int(d))
print(f"L={L} B={B} primes used={used}")
print(f"P(cover) = {float(P):.15f}, certificate {float(cert):.15f}")
print("MATCH (exact rational equality)" if P == cert else "MISMATCH")
