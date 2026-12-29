"""Referee's own recomputation (no imports from the attack's code):
1. T*0 = intersection over dissociated 4-subsets S of A* of the ternary sums T(S).
2. C(O14) = intersection over dissociated 5-subsets S of O14 of |2- or 4-term signed sums|,
   and the largest E inside C(O14) with O14 u E having no dissociated 6-subset.
3. Every 13-subset of O14 and the odd part of P24: listed for the classification cross-check.
"""
import itertools

def subset_sums_distinct(S):
    sums = {0}
    for x in S:
        new = {v + x for v in sums}
        if new & sums:
            return False
        sums |= new
    return True

def ternary(S):
    out = {0}
    for x in S:
        out = {v + e * x for v in out for e in (-1, 0, 1)}
    return out

def even_vals(S):
    out = set()
    for r in (2, 4):
        for sub in itertools.combinations(S, r):
            for sg in itertools.product((1, -1), repeat=r):
                v = sum(a * b for a, b in zip(sg, sub))
                if v > 0:
                    out.add(v)
    return out

def has_dis(X, k):
    X = sorted(X)
    def rec(i, sums, c):
        if c == k:
            return True
        for j in range(i, len(X) - (k - c) + 1):
            x = X[j]
            if not any((s + x) in sums for s in sums):
                if rec(j + 1, sums | {s + x for s in sums}, c + 1):
                    return True
        return False
    return rec(0, frozenset({0}), 0)

A = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
d4 = [S for S in itertools.combinations(A, 4) if subset_sums_distinct(S)]
Ts = set.intersection(*[ternary(S) for S in d4])
print("A*: dissociated 4-subsets", len(d4), "T*0 =", sorted(Ts))
print("A* has dissociated 5-subset:", any(subset_sums_distinct(S) for S in itertools.combinations(A, 5)))

O14 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]
d5 = [S for S in itertools.combinations(O14, 5) if subset_sums_distinct(S)]
C = set.intersection(*[even_vals(S) for S in d5])
print("O14: dissociated 5-subsets", len(d5), "C(O14) =", sorted(C))
print("O14 has dissociated 6-subset:", any(subset_sums_distinct(S) for S in itertools.combinations(O14, 6)))
best = None
for r in range(len(C), -1, -1):
    for E in itertools.combinations(sorted(C), r):
        if not has_dis(O14 + list(E), 6):
            best = E; break
    if best is not None:
        break
print("largest E in C(O14):", best, len(best))
