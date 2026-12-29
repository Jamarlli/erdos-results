"""bspace_guide.py -- build GUIDE strings for bspace.c from an explicit odd set (positive controls).

Given positive odd integers O (|O| = NTOT), normalise signs (x -> +-x = 1 mod 4), pick the class
A' = 1 mod 8 (or scale by 3 if it has < 8 elements), choose a dissociated 5-subset D of A',
write every other element as u.b with u in W u V (same candidate order as bspace.c), apply a
coordinate permutation that puts S in the canonical symmetry form, and print GUIDE=b:indices.
usage: bspace_guide.py x1,x2,...
"""
import sys
from itertools import combinations, permutations, product

DIM = 5


def candidates():
    c = []
    for i in range(DIM):
        for j in range(i + 1, DIM):
            for k in range(DIM):
                if k in (i, j):
                    continue
                u = [0] * DIM; u[i] = 1; u[j] = 1; u[k] = -1; c.append(tuple(u))
    nW3 = len(c)
    for i in range(DIM):
        for j in range(i + 1, DIM):
            u = [1] * DIM; u[i] = -1; u[j] = -1; c.append(tuple(u))
    nW = len(c)
    c.append(tuple([1] * DIM))
    for i in range(DIM):
        u = [-1] * DIM; u[i] = 1; c.append(tuple(u))
    for i, j, k in combinations(range(DIM), 3):
        u = [0] * DIM; u[i] = u[j] = u[k] = -1; c.append(tuple(u))
    return c, nW3, nW


def dissociated(X):
    sums = set()
    for r in range(len(X) + 1):
        for S in combinations(X, r):
            s = sum(S)
            if s in sums:
                return False
            sums.add(s)
    return True


def main():
    O = [int(t) for t in sys.argv[1].split(",")]
    cand, nW3, nW = candidates()
    for scale in (1, 3):
        Op = [(scale * x) if (scale * x) % 4 == 1 else -(scale * x) for x in O]
        A = [x for x in Op if x % 8 == 1]
        if len(A) >= 8:
            break
    else:
        print("no class with >= 8 elements"); return
    rest_all = [x for x in Op]
    found = None
    for D in combinations(A, 5):
        if not dissociated(list(D)):
            continue
        reps = {}
        ok = True
        for x in Op:
            if x in D:
                continue
            us = [u for u in cand if sum(a * b for a, b in zip(u, D)) == x]
            if not us:
                ok = False; break
            reps[x] = us
        if ok:
            found = (D, reps); break
    if not found:
        print("no D with all representations"); return
    D, reps = found
    # choose one representation per element and a permutation giving canonical form
    xs = sorted(reps)
    for choice in product(*[reps[x] for x in xs]):
        if len(set(choice)) < len(choice):
            continue
        for perm in permutations(range(DIM)):
            S = sorted(cand.index(tuple(u[perm[i]] for i in range(DIM))) for u in choice)
            if 0 in S or (min(S) == nW3):
                b = [D[perm.index(i)] for i in range(DIM)]
                # check: u'.b' = x with u'_i = u_{perm[i]}, b'_i = b_{perm[i]}
                bb = [D[perm[i]] for i in range(DIM)]
                vals = sorted(sum(a * c for a, c in zip(cand[s], bb)) for s in S)
                if sorted(vals) != sorted(xs):
                    continue
                if sum(1 for s in S if s < nW) < 3:
                    continue
                print("scale", scale, "D", D, "b'", bb)
                print("GUIDE=" + ",".join(map(str, bb)) + ":" + ",".join(map(str, S)))
                return
    print("no canonical form found")


main()
