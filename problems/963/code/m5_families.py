"""m5_families.py -- even candidates next to the 13 one-parameter families of 13-element odd
sets with d <= 5 (depth-11 leaves of indep2 (13,5,o)).

For a family (2-dim flat) write O(t) = R1 + t*R2, t > 0, R1, R2 the boundary rays of the
increasing cone inside the flat (integer vectors).  An even element e of a primitive P with odd
part O(t) and d(P) <= 5 lies in C(O(t)) = intersection over dissociated 5-subsets S of O(t) of
the positive values of the signed forms  sum_{x in S'} eps_x x, |S'| in {2,4}  (Lambda(S)).

* Generic dissociated 5-subsets: no 4-term relation vanishes identically on the family.
* Special t: (a) a 4-term relation vanishes at t (not identically);  (b) two signed forms from
  Lambda(S_i), Lambda(S_j) (S_1..S_k fixed generic dissociated subsets) take equal values at t
  without being equal forms;  (c) for each form f common to S_1..S_k but not to all generic
  subsets, the roots of f - g, g in Lambda(S_f), S_f a generic subset with f not in Lambda(S_f).
  For odd t outside (a), (b), (c) every e in C(O(t)) is f(t) for a form f common to ALL generic
  subsets:  |C(O(t))| <= |F_all|/2  (F_all closed under negation).
* At every special t that is odd-realisable (primitive integer vector all odd) C(O(t)) is
  computed directly, and if |C| >= THRESH the largest E inside C with d(O + E) <= 5 is found.
Output: per family the bound for non-special t, and the maximum |E| over special t.
usage: m5_families.py leaves_file [k=3] [THRESH=12]
"""
import itertools, math, re, sys, os
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dfast import has_dissociated


def parse_eqs(line, n):
    rows = []
    for grp in re.findall(r"\[([^\]]*)\]", line):
        v = [0] * n
        for tok in grp.split():
            v[int(tok[1:]) - 1] = 1 if tok[0] == '+' else -1
        rows.append(v)
    return rows


def kernel(rows, n):
    """rational kernel basis (list of integer vectors)"""
    M = [[Fraction(x) for x in r] for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -M[i][f]
        den = 1
        for x in v:
            den = den * x.denominator // math.gcd(den, x.denominator)
        w = [int(x * den) for x in v]
        g = 0
        for x in w:
            g = math.gcd(g, x)
        basis.append([x // g for x in w])
    return basis


def gaps(x):
    return [x[0]] + [x[i] - x[i - 1] for i in range(1, len(x))]


def boundary_rays(p, q):
    """extreme rays of the 2-dim cone {a p + b q : increasing, positive}"""
    n = len(p)
    gp, gq = gaps(p), gaps(q)
    cons = [(gp[i], gq[i]) for i in range(n)]          # c.(a,b) >= 0
    cand = set()
    for (u, v) in cons:
        for rho in ((v, -u), (-v, u)):
            if rho == (0, 0):
                continue
            if all(a * rho[0] + b * rho[1] >= 0 for (a, b) in cons):
                g = math.gcd(abs(rho[0]), abs(rho[1]))
                cand.add((rho[0] // g, rho[1] // g))
    assert len(cand) == 2, cand
    r1, r2 = sorted(cand)
    if r1[0] * r2[1] - r1[1] * r2[0] < 0:
        r1, r2 = r2, r1
    R1 = primitive([r1[0] * a + r1[1] * b for a, b in zip(p, q)])
    R2 = primitive([r2[0] * a + r2[1] * b for a, b in zip(p, q)])
    for (l, m) in ((1, 1), (1, 3), (3, 1)):
        x = [l * a + m * b for a, b in zip(R1, R2)]
        assert all(g > 0 for g in gaps(x)), "sector error"
    return R1, R2


def rel4(n):
    out = []
    for idx in itertools.combinations(range(n), 4):
        for s in itertools.product((1, -1), repeat=3):
            out.append((idx, (1,) + s))
    return out


def signed_forms(S):
    out = []
    for r in (2, 4):
        for sub in itertools.combinations(S, r):
            for s in itertools.product((1, -1), repeat=r):
                out.append((sub, s))
    return out


def val(form, X):
    return sum(e * X[i] for i, e in zip(form[0], form[1]))


def dissociated(S):
    seen = set()
    for mask in range(1 << len(S)):
        s = sum(S[i] for i in range(len(S)) if mask >> i & 1)
        if s in seen:
            return False
        seen.add(s)
    return True


def C_direct(O, stop=0):
    """C(O) = intersection over dissociated 5-subsets S of |values of 2- and 4-term signed sums|.
    If stop > 0, return None as soon as |C| < stop (C only shrinks)."""
    C = None
    for S in itertools.combinations(O, 5):
        if dissociated(S):
            T = set()
            for r in (2, 4):
                for sub in itertools.combinations(S, r):
                    for s in itertools.product((1, -1), repeat=r - 1):
                        v = sub[0] + sum(a * b for a, b in zip(s, sub[1:]))
                        if v != 0:
                            T.add(abs(v))
            C = T if C is None else C & T
            if stop and len(C) < stop:
                return None
    return sorted(C)


def max_E(O, C):
    best = [[]]
    C = list(C)

    def rec(i, E):
        if len(E) + (len(C) - i) <= len(best[0]):
            return
        if i == len(C):
            best[0] = E[:]
            return
        if not has_dissociated(sorted(O + E + [C[i]]), 6):
            E.append(C[i]); rec(i + 1, E); E.pop()
        rec(i + 1, E)

    rec(0, [])
    return best[0]


def primitive(v):
    g = 0
    for x in v:
        g = math.gcd(g, x)
    return [x // g for x in v]


def analyse(line, k, thresh):
    return analyse_rows(parse_eqs(line, 13), k, thresh)


def analyse_rows(rows, k, thresh):
    n = 13
    basis = kernel(rows, n)
    assert len(basis) == 2
    R1, R2 = boundary_rays(*basis)

    def ab(idx, sg):
        return (sum(s * R1[i] for i, s in zip(idx, sg)), sum(s * R2[i] for i, s in zip(idx, sg)))

    # no relation with odd support vanishes identically (else no odd point)
    for r in (1, 3, 5):
        for idx in itertools.combinations(range(n), r):
            for sg in itertools.product((1, -1), repeat=r - 1):
                assert ab(idx, (1,) + sg) != (0, 0)
    R4 = rel4(n)
    ident = set(idx for (idx, e) in R4 if ab(idx, e) == (0, 0))
    gen_dis = [S for S in itertools.combinations(range(n), 5)
               if not any(sub in ident for sub in itertools.combinations(S, 4))]
    lam = {S: set(ab(*f) for f in signed_forms(S)) for S in gen_dis}
    Fall = set.intersection(*lam.values())
    Fall.discard((0, 0))
    chosen = [gen_dis[0]]
    F = set(lam[gen_dis[0]])
    while len(chosen) < k:
        Snext = min(gen_dis, key=lambda S: len(F & lam[S]))
        chosen.append(Snext)
        F &= lam[Snext]
    F.discard((0, 0))

    def root(da, db):
        if db != 0:
            t = Fraction(-da, db)
            if t > 0:
                return t
        return None

    spec = set()
    for (idx, e) in R4:                                   # (a)
        if idx not in ident:
            t = root(*ab(idx, e))
            if t: spec.add(t)
    for i in range(k):                                    # (b)
        for j in range(i + 1, k):
            for (a1, b1) in lam[chosen[i]]:
                for (a2, b2) in lam[chosen[j]]:
                    t = root(a1 - a2, b1 - b2)
                    if t: spec.add(t)
    for f in F - Fall:                                    # (c)
        Sf = next(S for S in gen_dis if f not in lam[S])
        for g in lam[Sf]:
            t = root(f[0] - g[0], f[1] - g[1])
            if t: spec.add(t)
    # sanity at a few generic points: d <= 5
    for t in (Fraction(1, 1), Fraction(7, 3), Fraction(3, 11)):
        v = primitive([t.denominator * a + t.numerator * b for a, b in zip(R1, R2)])
        assert not has_dissociated(v, 6)
    worst, worst_case, nodd, nbig = 0, None, 0, 0
    for t in spec:
        v = primitive([t.denominator * a + t.numerator * b for a, b in zip(R1, R2)])
        if not all(x % 2 for x in v):
            continue
        assert all(g > 0 for g in gaps(v))
        nodd += 1
        C = C_direct(v, thresh)
        if C is None:
            continue
        nbig += 1
        E = max_E(v, C)
        if len(E) > worst:
            worst, worst_case = len(E), (v, E)
    return dict(R1=R1, R2=R2, ngen=len(gen_dis), Fall=sorted(Fall), Fk=len(F), nspec=len(spec), spec=spec,
                nodd=nodd, nbig=nbig, worst=worst, worst_case=worst_case)


def main(path, k=3, thresh=12):
    for line in open(path):
        if not line.startswith("LEAF") or int(line.split()[2]) != 11:
            continue
        r = analyse(line, k, thresh)
        print("family R1", r['R1'], "R2", r['R2'], "| generic dissociated 5-subsets", r['ngen'],
              "| non-special t: |C| <=", len(r['Fall']) // 2, "(|F_k| =", r['Fk'], ")",
              "| special t", r['nspec'], "odd", r['nodd'], "with |C|>=%d:" % thresh, r['nbig'],
              "| max |E| there", r['worst'], r['worst_case'], flush=True)
        print("   F_all (a,b):", [f for f in r['Fall'] if f > (0, 0)], flush=True)


if __name__ == "__main__":
    a = sys.argv
    main(a[1], int(a[2]) if len(a) > 2 else 3, int(a[3]) if len(a) > 3 else 12)
