"""drepinc.py -- incremental D-representation search for odd sets of dissociation
dimension <= DIM (decides F(DIM) >= DIM + extras).

Setting (see drep4.py for the reduction): O odd, d(O) = DIM, D = {b_1..b_DIM} a
maximum dissociated subset, every other element is v.b with v in {-1,0,1}^DIM of odd
support >= 3 (up to sign).  A configuration is D plus a set X of such classes.
It is VALID if some flat F of b-space (i) covers every (DIM+1)-subset (at a generic
point of F each (DIM+1)-subset carries a relation of even support >= 4),
(ii) lies in no bad hyperplane (D dependent, a value 0, two values equal up to sign),
(iii) contains an all-odd integer vector.  Then a generic odd b in F gives an odd set
with d <= DIM and |O| = DIM + |X|; conversely every such O arises (with F the flat of
all relations holding at its b).
Validity is hereditary in X (same flat works), so we enumerate valid X by DFS,
adding classes in increasing index.  For each valid X we keep its LIVE flats:
flats satisfying (i)-(iii) found by refining the parent's live flats.  Down-closure of
(i) and up-closure of (ii),(iii) make it enough to refine live flats only.
Symmetry: the first class is restricted to orbit representatives under the signed
permutation group (no other symmetry breaking; results are exhaustive).

Usage: drepinc.py DIM maxextra
Prints, per number of extras, how many valid configurations were reached.
"""
from itertools import combinations, product, permutations
from math import gcd
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ordsearch import int_kernel_basis, has_all_odd_vector


def prim(w):
    g = 0
    for x in w:
        g = gcd(g, abs(x))
    if g == 0:
        return tuple(w)
    w = [x // g for x in w]
    for x in w:
        if x != 0:
            if x < 0:
                w = [-y for y in w]
            break
    return tuple(w)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


class Problem:
    def __init__(self, DIM):
        self.DIM = DIM
        self.D = [tuple(1 if i == j else 0 for j in range(DIM)) for i in range(DIM)]
        cl = []
        for s in range(3, DIM + 1, 2):
            for T in combinations(range(DIM), s):
                for sg in product((1, -1), repeat=s - 1):
                    v = [0] * DIM
                    v[T[0]] = 1
                    for t, e in zip(T[1:], sg):
                        v[t] = e
                    cl.append(tuple(v))
        self.classes = cl
        self.base_bad = set()
        for eps in product((-1, 0, 1), repeat=DIM):
            if any(eps):
                self.base_bad.add(prim(eps))
        # relation sign patterns for subsets of size DIM+1: even supports >= 4
        self.k1 = DIM + 1

    def rel_vectors(self, vecs):
        """vecs: list of DIM+1 vectors.  Returns (formal, set of primitive nonzero w)."""
        formal = False
        ws = set()
        m = len(vecs)
        for s in range(4, m + 1, 2):
            for U in combinations(range(m), s):
                for sg in product((1, -1), repeat=s - 1):
                    eps = sg + (1,)
                    w = [0] * self.DIM
                    for e, u in zip(eps, U):
                        vu = vecs[u]
                        for i in range(self.DIM):
                            w[i] += e * vu[i]
                    if not any(w):
                        formal = True
                    else:
                        ws.add(prim(w))
        return formal, ws


def in_perp(w, Fb):
    return all(dot(w, f) == 0 for f in Fb)


def restrict(Fb, w, DIM):
    row = [[dot(w, f) for f in Fb]]
    kb = int_kernel_basis(row, len(Fb))
    return [tuple(sum(c * f[i] for c, f in zip(coef, Fb)) for i in range(DIM)) for coef in kb]


def refine(Fb, subsets_ws, bad, DIM, out, seen):
    """All live subflats of Fb covering every subset in subsets_ws (list of w-sets)."""
    key = tuple(sorted(Fb))
    if key in seen:
        return
    seen.add(key)
    for bv in bad:
        if in_perp(bv, Fb):
            return
    if not has_all_odd_vector([list(f) for f in Fb], DIM):
        return
    best = None
    for ws in subsets_ws:
        if any(in_perp(w, Fb) for w in ws):
            continue
        if len(Fb) <= 1:
            return
        if best is None or len(ws) < len(best):
            best = ws
    if best is None:
        out.append(Fb)
        return
    for w in sorted(best):
        refine(restrict(Fb, w, DIM), subsets_ws, bad, DIM, out, seen)


def run(DIM, maxextra):
    P = Problem(DIM)
    C = P.classes
    nC = len(C)
    G = [(p, sg) for p in permutations(range(DIM)) for sg in product((1, -1), repeat=DIM)]

    def act(p, sg, v):
        w = [0] * DIM
        for i in range(DIM):
            w[p[i]] = sg[i] * v[i]
        return prim(w)
    # orbit representatives for the first class
    reps = []
    seenorb = set()
    for i, v in enumerate(C):
        if v in seenorb:
            continue
        orb = {act(p, sg, v) for p, sg in G}
        seenorb |= orb
        reps.append(i)
    counts = [0] * (maxextra + 1)
    best = [0, None]
    rel_cache = {}

    def subset_ws(vecs_idx, V):
        key = vecs_idx
        r = rel_cache.get(key)
        if r is None:
            r = P.rel_vectors([V[i] for i in vecs_idx])
            rel_cache[key] = r
        return r

    t0 = time.time()

    def dfs(X, live, bad):
        k = len(X)
        counts[k] += 1
        if k > best[0]:
            best[0] = k; best[1] = (list(X), live[0])
            print("extras %d valid, e.g. X=%s flat=%s  (%.0fs)" % (k, [C[i] for i in X], live[0], time.time() - t0))
            sys.stdout.flush()
        if k == maxextra:
            return
        start = X[-1] + 1 if X else 0
        for c in range(start, nC):
            if k == 0 and c not in reps:
                continue
            V = P.D + [C[i] for i in X] + [C[c]]
            n = len(V)
            # new bad vectors
            nb = set(bad)
            vc = C[c]
            nb.add(prim(vc))
            for u in V[:-1]:
                nb.add(prim([a - b for a, b in zip(vc, u)]))
                nb.add(prim([a + b for a, b in zip(vc, u)]))
            nb.discard(tuple([0] * DIM))
            # new (DIM+1)-subsets containing the new element (index n-1)
            sws = []
            for S in combinations(range(n - 1), DIM):
                idx = tuple(sorted(S + (n - 1,)))
                key = tuple(V[i] for i in idx)
                formal, ws = P.rel_vectors(list(key)) if key not in rel_cache else rel_cache[key]
                rel_cache[key] = (formal, ws)
                if not formal:
                    sws.append(ws)
            newlive = []
            seen = set()
            nbl = list(nb)
            for Fb in live:
                refine(Fb, sws, nbl, DIM, newlive, seen)
            if newlive:
                dfs(X + [c], newlive, nbl)

    root = [tuple(1 if i == j else 0 for j in range(DIM)) for i in range(DIM)]
    dfs([], [root], list(P.base_bad))
    print("DIM=%d maxextra=%d valid counts by #extras: %s ; max extras = %d ; time %.0fs" %
          (DIM, maxextra, counts, best[0], time.time() - t0))
    return best


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]))
