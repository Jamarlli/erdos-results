"""split2.py -- second referee: side claims (own code).
1. splits of O14 into two 7-sets with d <= 4; relations of support <= 6, their rank, and how
   many cross each split oddly;
2. all 11-element E inside C(O) with d(O u E) <= 5 for O = {1,...,21,25,27} (P24 uniqueness);
3. pivot halving on O14."""
import itertools
from sympy import Matrix


def find_dissociated(X, size):
    X = sorted(X)
    n = len(X)

    def rec(start, sums, cnt):
        if cnt == size:
            return True
        for i in range(start, n - (size - cnt) + 1):
            sh = sums << X[i]
            if sums & sh == 0 and rec(i + 1, sums | sh, cnt + 1):
                return True
        return False

    return rec(0, 1, 0)


O14 = list(range(1, 24, 2)) + [27, 29]
splits = []
for A in itertools.combinations(O14, 7):
    if 1 not in A:
        continue
    B = [x for x in O14 if x not in A]
    if not find_dissociated(list(A), 5) and not find_dissociated(B, 5):
        splits.append((list(A), B))
print("7+7 splits of O14 with both d <= 4:", len(splits))
for A, B in splits:
    print("  ", A, B)

rels = []
for s in range(3, 7):
    for idx in itertools.combinations(range(14), s):
        for sg in itertools.product((1, -1), repeat=s - 1):
            c = (1,) + sg
            if sum(e * O14[i] for e, i in zip(c, idx)) == 0:
                v = [0] * 14
                for e, i in zip(c, idx):
                    v[i] = e
                rels.append(v)
print("relations of support <= 6:", len(rels), "rank", Matrix(rels).rank())
for A, B in splits:
    Ai = {O14.index(x) for x in A}
    odd = sum(1 for v in rels if sum(1 for i in Ai if v[i]) % 2)
    print("  split", A, "relations crossing oddly:", odd)

O = list(range(1, 22, 2)) + [25, 27]
C = [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 30]
good = [E for E in itertools.combinations(C, 11) if not find_dissociated(O + list(E), 6)]
print("admissible 11-subsets of C for O = {1..21 odd, 25, 27}:", good)

# pivot halving
ok = []
for p in O14:
    P = sorted({abs(x - p) // 2 for x in O14 if x != p})
    d = 0
    while find_dissociated(P, d + 1):
        d += 1
    ok.append((p, len(P), d))
print("pivot halving (pivot, size, d):", ok)
