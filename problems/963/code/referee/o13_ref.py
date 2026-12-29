"""o13_ref.py -- referee, own code.  For every leaf of the (13,5,odd) searches (indep2 and ordsearch2
leaf files) recompute the flat, its cone, and the bound on |E| for P = O u E with O the odd part
(|O| = 13) and d(P) <= 5:
  * rays: C(O) = intersection over dissociated 5-subsets S of O of the positive values of signed
    sums of 2 or 4 elements of S; max |E'| over E' in C(O) with d(O u E') <= 5 (exact, bitsets);
  * planes O(t) = R1 + t R2: F_all, special t (own choice of S1, S2, S3 = three random generic
    subsets), exact computation at every special t with an all-odd point, bound |F_all|/2 elsewhere.
Usage: o13_ref.py indep|os2 FILE [seed]"""
import sys, itertools, random
from fractions import Fraction
from math import gcd
import sympy

def sig(S):
    b = 1
    for x in S:
        if b & (b << x):
            return None
        b |= b << x
    return b

def parse(kind, path, n=13):
    out = []
    for line in open(path):
        if not line.startswith("LEAF"):
            continue
        eqs = []
        if kind == "indep":
            part = line.split(" eqs ")[1]
            for blk in part.strip().strip("[]").split("] ["):
                v = [0] * n
                for tok in blk.split():
                    v[int(tok[1:]) - 1] = 1 if tok[0] == "+" else -1
                eqs.append(v)
        else:
            part = line.split(" eqs ")[1]
            for blk in part.strip().strip("[]").split("] ["):
                eqs.append([int(z) for z in blk.split(",")])
        out.append(eqs)
    return out

def prim(v):
    den = 1
    for x in v:
        den = den * Fraction(x).denominator // gcd(den, Fraction(x).denominator)
    w = [int(Fraction(x) * den) for x in v]
    g = 0
    for x in w:
        g = gcd(g, abs(x))
    return [x // g for x in w]

def cone_rays_2d(b1, b2, n=13):
    # constraints on (a,b): c_i . (a,b) >= 0 for x_1 >= 0 and x_{i+1}-x_i >= 0
    cons = [(b1[0], b2[0])] + [(b1[i] - b1[i - 1], b2[i] - b2[i - 1]) for i in range(1, n)]
    rays = set()
    for (p, q) in cons:
        if p == 0 and q == 0:
            continue
        for d in ((-q, p), (q, -p)):
            if all(c0 * d[0] + c1 * d[1] >= 0 for (c0, c1) in cons):
                g = gcd(abs(d[0]), abs(d[1]))
                rays.add((d[0] // g, d[1] // g))
    rays = sorted(rays)
    R = [prim([Fraction(a) * x + Fraction(b) * y for x, y in zip(b1, b2)]) for (a, b) in rays]
    return R

def signed_forms(idx, k):
    for sub in itertools.combinations(idx, k):
        for eps in itertools.product((1, -1), repeat=k):
            yield tuple(zip(sub, eps))

def C_of(O):
    C = None
    for S in itertools.combinations(O, 5):
        if sig(S) is None:
            continue
        V = set()
        for k in (2, 4):
            for sub in itertools.combinations(S, k):
                for eps in itertools.product((1, -1), repeat=k):
                    v = sum(e * x for e, x in zip(eps, sub))
                    if v > 0:
                        V.add(v)
        C = V if C is None else (C & V)
    return sorted(C)

def maxE(O, C):
    """largest E' in C with d(O u E') <= 5, exact incremental test"""
    lev = {k: [] for k in range(6)}
    for k in range(6):
        for S in itertools.combinations(O, k):
            b = sig(S)
            if b is not None:
                lev[k].append(b)
    best = [[]]
    def rec(Ec, lev, cand):
        if len(Ec) > len(best[0]):
            best[0] = list(Ec)
        for i, c in enumerate(cand):
            if len(Ec) + len(cand) - i <= len(best[0]):
                return
            if any((b & (b << c)) == 0 for b in lev[5]):
                continue
            new = {k: list(lev[k]) for k in lev}
            for k in range(4, -1, -1):
                for b in lev[k]:
                    if (b & (b << c)) == 0:
                        new[k + 1].append(b | (b << c))
            rec(Ec + [c], new, cand[i + 1:])
    rec([], lev, list(C))
    return best[0]

def all_odd_point(R1, R2, t):
    t = Fraction(t)
    v = [t.denominator * a + t.numerator * b for a, b in zip(R1, R2)]
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    v = [x // g for x in v]
    if all(x % 2 == 1 for x in v) and all(v[i] < v[i + 1] for i in range(len(v) - 1)) and v[0] > 0:
        return v
    return None

def family(R1, R2, rng):
    n = len(R1)
    idx = list(range(n))
    def form(terms):
        return (sum(e * R1[i] for i, e in terms), sum(e * R2[i] for i, e in terms))
    # 4-term relations identically zero on the family
    rel4 = []
    zero4 = set()
    for sub in itertools.combinations(idx, 4):
        for eps in itertools.product((1, -1), repeat=3):
            terms = tuple(zip(sub, (1,) + eps))
            f = form(terms)
            if f == (0, 0):
                zero4.add(sub)
            else:
                rel4.append(f)
    def generic(S):
        return all(sub not in zero4 for sub in itertools.combinations(S, 4))
    gens = [S for S in itertools.combinations(idx, 5) if generic(S)]
    def Lam(S):
        return set(form(t) for k in (2, 4) for t in signed_forms(S, k))
    L = {S: Lam(S) for S in gens}
    Fall = None
    for S in gens:
        Fall = L[S] if Fall is None else (Fall & L[S])
    special = set()
    for (a, b) in rel4:
        if b != 0 and Fraction(-a, b) > 0:
            special.add(Fraction(-a, b))
    S3 = rng.sample(gens, 3)
    def coinc(F, G):
        for (a, b) in F:
            for (c, d) in G:
                if (a, b) != (c, d) and b != d:
                    t = Fraction(c - a, b - d)
                    if t > 0:
                        special.add(t)
    coinc(L[S3[0]], L[S3[1]]); coinc(L[S3[0]], L[S3[2]]); coinc(L[S3[1]], L[S3[2]])
    F123 = L[S3[0]] & L[S3[1]] & L[S3[2]]
    for f in F123 - Fall:
        Sf = next(S for S in gens if f not in L[S])
        coinc({f}, L[Sf])
    worst = len(Fall) // 2; worst_at = "non-special"
    nodd = 0
    for t in sorted(special):
        v = all_odd_point(R1, R2, t)
        if v is None:
            continue
        nodd += 1
        C = C_of(v)
        if len(C) <= worst:
            continue
        m = maxE(v, C)
        if len(m) > worst:
            worst = len(m); worst_at = (v, m)
    return len(gens), len(Fall) // 2, len(special), nodd, worst, worst_at

def main():
    kind, path = sys.argv[1], sys.argv[2]
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 7)
    leaves = parse(kind, path)
    overall = 0; dims = {}
    dist = {}
    rays_seen = []
    fams = []
    for eqs in leaves:
        M = sympy.Matrix(eqs)
        ns = M.nullspace()
        dims[len(ns)] = dims.get(len(ns), 0) + 1
        if len(ns) == 1:
            v = prim(list(ns[0]))
            if v[-1] < 0:
                v = [-x for x in v]
            assert all(v[i] < v[i + 1] for i in range(12)) and v[0] > 0, v
            if not all(x % 2 for x in v):
                print("ray not odd:", v)
                continue
            C = C_of(v)
            m = maxE(v, C) if len(C) > 0 else []
            dist[len(m)] = dist.get(len(m), 0) + 1
            rays_seen.append(tuple(v))
            if len(m) >= 11:
                print("ray", v, "|C|", len(C), "maxE", len(m), m)
            overall = max(overall, len(m))
        elif len(ns) == 2:
            b1 = prim(list(ns[0])); b2 = prim(list(ns[1]))
            R = cone_rays_2d(b1, b2)
            assert len(R) == 2, R
            res = family(R[0], R[1], rng)
            fams.append((R, res))
            print("family R1", R[0], "R2", R[1], "| generic 5-sets", res[0], "| |F_all|/2", res[1],
                  "| special t", res[2], "with odd point", res[3], "| bound", res[4], res[5] if res[5] != "non-special" else "")
            overall = max(overall, res[4])
        else:
            print("leaf of dimension", len(ns))
            overall = 99
    print("dims", dims, "| ray maxE distribution", dict(sorted(dist.items())), "| overall bound on |E|:", overall)
    import os
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "referee", kind + "_o13_rays.txt"), "w") as fh:
        for r in rays_seen:
            fh.write(" ".join(map(str, r)) + "\n")

if __name__ == "__main__":
    main()
