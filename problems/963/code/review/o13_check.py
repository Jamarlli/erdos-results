"""Referee's own recomputation of the |O| = 13 step of M(5) <= 24 (no code from the attack).

Input: LEAF lines of indep2 (13,5,o): we use only the relations ("eqs") of each leaf.
For each leaf: kernel of the relations (sympy), dimension 1 (ray) or 2 (family).

Ray: O = primitive positive point (must be all odd).  C(O) = intersection over dissociated
5-subsets S of O of {|f(O)| > 0 : f a signed sum of 2 or 4 elements of S}.  maxE = largest
E inside C(O) with O u E free of dissociated 6-subsets (branch and bound).

Family: sector {a p + b q increasing positive} = {R1 + t R2 : t > 0} up to scale.  Every value is
affine in t.  Pick a generic dissociated 5-subset S1.  For each signed form f of S1 (2 or 4
terms) that is not a form of every generic dissociated subset, pick a generic S_f not containing
it; t is special for f if f - g vanishes at t for some form g of S_f, or a 4-term relation inside
S1 or S_f vanishes at t (not identically).  Outside the special t, every element of C(O(t)) is
|f(t)| with f in F_all (forms common to all generic dissociated subsets), so |C| <= |F_all|/2.
At every special t with an all-odd primitive point: C and maxE directly.
"""
import itertools, math, re, sys
from fractions import Fraction
import sympy

N = 13

def parse(line):
    rows = []
    for grp in re.findall(r"\[([^\]]*)\]", line):
        v = [0] * N
        for tok in grp.split():
            v[int(tok[1:]) - 1] = 1 if tok[0] == '+' else -1
        rows.append(v)
    return rows

def prim(v):
    g = 0
    for x in v:
        g = math.gcd(g, int(x))
    return [int(x) // g for x in v]

def bits_dis(X, k):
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

def forms(Sidx):
    out = []
    for r in (2, 4):
        for sub in itertools.combinations(Sidx, r):
            for sg in itertools.product((1, -1), repeat=r):
                out.append(tuple(sorted(zip(sub, sg))))
    return out

def C_of(O):
    C = None
    for S in itertools.combinations(range(N), 5):
        if bits_dis([O[i] for i in S], 5):
            vals = set()
            for f in forms(S):
                v = sum(e * O[i] for i, e in f)
                if v > 0:
                    vals.add(v)
            C = vals if C is None else C & vals
    return sorted(C)

def maxE(O, C):
    best = [0, []]
    def rec(i, E):
        if len(E) + len(C) - i <= best[0]:
            return
        if i == len(C):
            best[0], best[1] = len(E), E[:]
            return
        if not bits_dis(O + E + [C[i]], 6):
            rec(i + 1, E + [C[i]])
        rec(i + 1, E)
    rec(0, [])
    return best

def kernel(rows):
    M = sympy.Matrix(rows)
    ns = M.nullspace()
    out = []
    for v in ns:
        den = 1
        for x in v:
            den = sympy.ilcm(den, sympy.fraction(x)[1])
        out.append(prim([int(x * den) for x in v]))
    return out

def gaps(x):
    return [x[0]] + [x[i] - x[i - 1] for i in range(1, len(x))]

def sector(p, q):
    cons = list(zip(gaps(p), gaps(q)))
    rays = set()
    for (u, w) in cons:
        for r in ((w, -u), (-w, u)):
            if r != (0, 0) and all(a * r[0] + b * r[1] >= 0 for a, b in cons):
                g = math.gcd(*r)
                rays.add((r[0] // g, r[1] // g))
    assert len(rays) == 2, rays
    R = [prim([r[0] * a + r[1] * b for a, b in zip(p, q)]) for r in rays]
    R1, R2 = R
    mid = [a + b for a, b in zip(R1, R2)]
    assert all(g > 0 for g in gaps(mid))
    return R1, R2

def family(rows):
    p, q = kernel(rows)
    R1, R2 = sector(p, q)
    def ab(f):
        return (sum(e * R1[i] for i, e in f), sum(e * R2[i] for i, e in f))
    def rel4_roots(Sidx):
        roots = set()
        for sub in itertools.combinations(Sidx, 4):
            for sg in itertools.product((1, -1), repeat=3):
                a, b = ab(tuple(zip(sub, (1,) + sg)))
                if b != 0 and Fraction(-a, b) > 0:
                    roots.add(Fraction(-a, b))
        return roots
    def generic(Sidx):
        for sub in itertools.combinations(Sidx, 4):
            for sg in itertools.product((1, -1), repeat=3):
                if ab(tuple(zip(sub, (1,) + sg))) == (0, 0):
                    return False
        return True
    gen = [S for S in itertools.combinations(range(N), 5) if generic(S)]
    lam = {S: set(ab(f) for f in forms(S)) - {(0, 0)} for S in gen}
    Fall = set.intersection(*lam.values())
    S1 = gen[0]
    spec = set(rel4_roots(S1))
    for f in lam[S1] - Fall:
        Sf = next(S for S in gen if f not in lam[S])
        spec |= rel4_roots(Sf)
        for g in lam[Sf]:
            da, db = f[0] - g[0], f[1] - g[1]
            if db != 0 and Fraction(-da, db) > 0:
                spec.add(Fraction(-da, db))
    worst = (0, None)
    nodd = 0
    for t in spec:
        v = prim([t.denominator * a + t.numerator * b for a, b in zip(R1, R2)])
        if not all(x % 2 for x in v):
            continue
        nodd += 1
        C = C_of(v)
        if len(C) <= worst[0]:
            continue
        m = maxE(v, C)
        if m[0] > worst[0]:
            worst = (m[0], (v, m[1]))
    return R1, R2, len(Fall) // 2, len(spec), nodd, worst

def main(path):
    overall = 0
    nray = nfam = 0
    for line in open(path):
        if not line.startswith("LEAF"):
            continue
        rows = parse(line)
        K = kernel(rows)
        if len(K) == 1:
            nray += 1
            v = K[0]
            if v[0] < 0:
                v = [-x for x in v]
            assert all(g > 0 for g in gaps(v)) and all(x % 2 for x in v), v
            C = C_of(v)
            m = maxE(v, C)
            overall = max(overall, m[0])
            print("ray", v, "|C|", len(C), "maxE", m[0], m[1], flush=True)
        else:
            assert len(K) == 2, len(K)
            nfam += 1
            R1, R2, b, ns, nodd, worst = family(rows)
            bound = max(b, worst[0])
            overall = max(overall, bound)
            print("family", R1, R2, "nonspecial |C|<=", b, "special", ns, "odd special", nodd,
                  "max E at special", worst, "bound", bound, flush=True)
    print("rays", nray, "families", nfam, "overall bound on |E|:", overall)

if __name__ == "__main__":
    main(sys.argv[1])
