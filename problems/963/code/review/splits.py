"""Referee's own check of the O14 split claims (side result S3.11)."""
import itertools
import sympy

O = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]

def dis_k(X, k):
    X = sorted(X)
    def rec(i, s, c):
        if c == k:
            return True
        for j in range(i, len(X) - (k - c) + 1):
            sh = s << X[j]
            if not (s & sh) and rec(j + 1, s | sh, c + 1):
                return True
        return False
    return rec(0, 1, 0)

splits = []
for X in itertools.combinations(O, 7):
    if O[0] not in X:
        continue
    Y = [o for o in O if o not in X]
    if not dis_k(X, 5) and not dis_k(Y, 5):
        splits.append((list(X), Y))
print("splits of O14 into two 7-sets with d <= 4:", len(splits))
for s in splits:
    print("  ", s)

rels = []
for r in (2, 3, 4, 5, 6):
    for sub in itertools.combinations(range(14), r):
        for sg in itertools.product((1, -1), repeat=r - 1):
            e = (1,) + sg
            if sum(a * O[i] for a, i in zip(e, sub)) == 0:
                rels.append((sub, e))
print("relations of support <= 6 (up to sign):", len(rels))
M = sympy.zeros(len(rels), 14)
for k, (sub, e) in enumerate(rels):
    for a, i in zip(e, sub):
        M[k, i] = a
print("rank:", M.rank())
for X, Y in splits:
    Xi = {O.index(x) for x in X}
    odd = sum(1 for sub, e in rels if len(Xi & set(sub)) % 2)
    print("split", X, "relations meeting X in an odd number of elements:", odd)
