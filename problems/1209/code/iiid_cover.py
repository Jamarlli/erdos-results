"""Erdos #1209 (iii.d) remark: odd shifts with only finitely many squarefree terms.

Covering of Z/24 by one class for each modulus 2, 4, 6, 8, 12, 24:
  k = 0 mod 2, 1 mod 4, 1 mod 6, 3 mod 8, 3 mod 12, 23 mod 24.
The sequence 2^(2^k) mod p^2 has eventual period 2, 4, 6, 8, 12, 24 for
p = 3, 5, 7, 17, 13, 241.  Choose n = -2^(2^k) mod p^2 for k in the class
assigned to p (CRT), n odd.  Then for every large k some p^2 divides
n + 2^(2^k).  The script builds n and then verifies the claim directly:
(1) the classes cover Z/24 (enumeration);
(2) for each p, x_{K+24} = x_K mod p^2 with K = 40 (so x_k, k >= K, has
    period dividing 24, the map x -> x^2 being deterministic);
(3) for every k in [K, K+24) some p^2 divides n + 2^(2^k) (computed mod p^2);
(4) the same from k = 1: every exponent 2-adic valuation a_p <= 3 here, so
    x_k mod p^2 is periodic with period dividing 24 from k = 3; check
    x_27 = x_3 mod p^2 and a p^2 witness for every k in [1, 27).
(k = 0 is not covered: n + 2 is odd and may be squarefree.)
"""
from math import prod

classes = {3: (0, 2), 5: (1, 4), 7: (1, 6), 17: (3, 8), 13: (3, 12), 241: (23, 24)}
K = 40


def x(k, m):
    v = 2 % m
    for _ in range(k):
        v = v * v % m
    return v


# (1) covering
assert all(any(r % mod == c for c, mod in classes.values()) for r in range(24))
# CRT
mods, res = [4], [1]          # n = 1 mod 4: odd (and 4 does not divide n+2^(2^k))
for p, (c, mod) in classes.items():
    k = K + ((c - K) % mod)     # a representative k >= K in the class
    mods.append(p * p)
    res.append((-x(k, p * p)) % (p * p))
M = prod(mods)
n = 0
for m, r in zip(mods, res):
    Mi = M // m
    n = (n + r * Mi * pow(Mi, -1, m)) % M
# (2) periodicity, (3) cover of every k in one full period
for p in classes:
    assert x(K + 24, p * p) == x(K, p * p), p
for k in range(K, K + 24):
    assert any((n + x(k, p * p)) % (p * p) == 0 for p in classes), k
# (4) from k = 1
for p in classes:
    assert x(3 + 24, p * p) == x(3, p * p), p
for k in range(1, 3 + 24):
    assert any((n + x(k, p * p)) % (p * p) == 0 for p in classes), k
print("modulus M =", M)
print("n =", n, "(odd:", n % 2 == 1, ")")
print("VERIFIED: for every k >=", K, "and every n' = n mod M, some p^2 with",
      "p in", sorted(classes), "divides n' + 2^(2^k)")
print("VERIFIED (stronger): the same holds for every k >= 1")
