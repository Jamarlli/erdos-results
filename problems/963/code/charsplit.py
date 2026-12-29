"""charsplit.py -- for a set X and a split C | D, list the short relations (support <= k+1)
and test whether the split is a 'character split' (every short relation meets C in an even
number of points).  Also computes the F2-rank of the short relations (Plasma's rigidity test:
rank |X|-1 over F2 means no nonconstant binary character)."""
import itertools, sys


def relations(X, maxs):
    X = sorted(X)
    n = len(X)
    rels = []
    for s in range(2, maxs + 1):
        for idx in itertools.combinations(range(n), s):
            vals = [X[i] for i in idx]
            # signs: first coefficient +1
            for pat in range(1 << (s - 1)):
                eps = [1] + [(-1 if (pat >> j) & 1 else 1) for j in range(s - 1)]
                if sum(e * v for e, v in zip(eps, vals)) == 0:
                    rels.append(tuple(zip(idx, eps)))
    return rels


def f2rank(rows, n):
    piv = {}
    r = 0
    for row in rows:
        v = 0
        for (i, e) in row:
            v ^= 1 << i
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                r += 1
                break
    return r


if __name__ == "__main__":
    X = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]
    k = 5
    rels = relations(X, k + 1)
    print("n", len(X), "short relations", len(rels), "F2 rank", f2rank(rels, len(X)))
    for C in [(1, 3, 5, 21, 23, 27, 29), (1, 5, 7, 13, 19, 21, 27)]:
        Cs = set(X.index(c) for c in C)
        bad = [r for r in rels if sum(1 for (i, e) in r if i in Cs) % 2 == 1]
        print("split C", C, "relations meeting C oddly:", len(bad))
