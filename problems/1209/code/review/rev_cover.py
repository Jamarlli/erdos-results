# Reviewer: exact density of n covered (every class k mod 12 hit) using the cycles file
# from rev_cycles.c plus p = 2, by plain inclusion-exclusion over all 4096 subsets,
# integers only.  Compares with the author's fraction.
# Usage: rev_cover.py CYCLES AUTHOR_FRACTION_FILE
import sys
from fractions import Fraction

rows = [(2, [0] * 12)]
for line in open(sys.argv[1]):
    x = list(map(int, line.split()))
    rows.append((x[0], x[1:13]))
print("primes used", len(rows))
D = 1
for p, _ in rows:
    D *= p
N = 0
for R in range(1 << 12):
    cls = [j for j in range(12) if R >> j & 1]
    prod = 1
    for p, v in rows:
        h = len({v[j] for j in cls})
        prod *= p - h
    N += -prod if len(cls) % 2 else prod
P = Fraction(N, D)
print("P_cover ~", float(P), " 1-P ~", float(1 - P), " 1-P < 0.2394130:", 1 - P < Fraction(2394130, 10 ** 7))
for line in open(sys.argv[2]):
    if line.startswith("P_cover="):
        a, b = line.split("=")[1].strip().split("/")
        print("author fraction equal:", Fraction(int(a), int(b)) == P)
# L=1 part only (n even or n = -1 mod a Fermat divisor) for the record
Q = Fraction(1, 2)
for p, v in rows[1:]:
    if len(set(v)) == 1:
        Q *= Fraction(p - 1, p)
print("1 - P(L=1 classes) ~", float(Q))
