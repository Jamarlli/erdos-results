"""fam2.py -- second referee: |O| = 13 => |E| <= 11, own code.

Input: the 13-element odd sets with d <= 5 as listed by the project (rays and families, from
data/m5_o13_all_indep.txt and data/m5_o13_all_os2.txt; the listing itself is checked
elsewhere).  For every listed ray O: check d(O) <= 5 (no dissociated 6-subset), compute
C(O) = intersection over dissociated 5-subsets S of the values |sum_{S'} eps x|, |S'| in {2,4},
and the largest E inside C with d(O u E) <= 5.

Families O(t) = R1 + t R2 (t > 0): my own method (not the project's).  For two 5-subsets
Si, Sj that are dissociated for all but finitely many t, |C(O(t))| <= |Lambda_i(t) n Lambda_j(t)|
whenever both are dissociated at t.  This count is at most its generic value c0 except at the
roots t of f = g (f in Lambda_i, g in Lambda_j as linear forms in t, f != g).  So with a list
of pairs, a t can have |C| >= 12 only if, for every pair, t is a root (cross coincidence or
non-dissociation) and the count there is >= 12.  Candidates come from the first pair, are
filtered by the other pairs, and the survivors with an all-odd point are evaluated exactly.
"""
import itertools, re, random, sys
from fractions import Fraction

random.seed(963)


def is_dissociated(S):
    sums = set()
    for m in range(1 << len(S)):
        s = sum(S[i] for i in range(len(S)) if m >> i & 1)
        if s in sums:
            return False
        sums.add(s)
    return True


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


def creates6(cur, y):
    X = sorted(cur)
    n = len(X)

    def rec(start, sums, cnt):
        if cnt == 6:
            return True
        for i in range(start, n - (6 - cnt) + 1):
            sh = sums << X[i]
            if sums & sh == 0 and rec(i + 1, sums | sh, cnt + 1):
                return True
        return False

    return rec(0, 1 | (1 << y), 1)


SIGNS = {r: list(itertools.product((1, -1), repeat=r)) for r in (2, 4)}


def lam(S):
    out = set()
    for r in (2, 4):
        for sub in itertools.combinations(S, r):
            for sg in SIGNS[r]:
                v = abs(sum(a * b for a, b in zip(sg, sub)))
                if v:
                    out.add(v)
    return out


def C_of(O):
    C = None
    nd = 0
    for S in itertools.combinations(O, 5):
        if is_dissociated(S):
            nd += 1
            L = lam(S)
            C = L if C is None else C & L
    return C, nd


def maxE(O, C):
    C = sorted(C)
    best = [0, []]

    def rec(cur, i):
        if len(cur) > best[0]:
            best[0], best[1] = len(cur), cur[:]
        if len(cur) + len(C) - i <= best[0]:
            return
        for j in range(i, len(C)):
            if not creates6(O + cur, C[j]):
                rec(cur + [C[j]], j + 1)

    rec([], 0)
    return best


def parse(path):
    rays, fams = [], []
    for line in open(path):
        if line.startswith("ray "):
            rays.append(tuple(int(x) for x in re.search(r"\[([^\]]*)\]", line).group(1).split(",")))
        elif line.startswith("family "):
            g = re.findall(r"\[([^\]]*)\]", line)
            fams.append((tuple(int(x) for x in g[0].split(",")), tuple(int(x) for x in g[1].split(","))))
    return rays, fams


base = sys.argv[1]
r1, f1 = parse(base + "/m5_o13_all_indep.txt")
r2, f2 = parse(base + "/m5_o13_all_os2.txt")
rays = sorted(set(r1) | set(r2))
print("rays: indep", len(set(r1)), "os2", len(set(r2)), "union", len(rays), "| families", len(set(f1)), len(set(f2)),
      "same family lists:", set(f1) == set(f2))
fams = sorted(set(f1) | set(f2))

# ---------------- rays ----------------
DO_RAYS = 'rays' in sys.argv[2:]
DO_FAMS = 'fams' in sys.argv[2:]
dist = {}
top = []
for O in (rays if DO_RAYS else []):
    O = list(O)
    assert len(set(O)) == 13 and all(x % 2 == 1 and x > 0 for x in O)
    assert not find_dissociated(O, 6), O
    C, nd = C_of(O)
    m, E = maxE(O, C)
    dist[m] = dist.get(m, 0) + 1
    if m >= 10:
        top.append((m, O, sorted(C), E))
print("rays: all have d <= 5; distribution of max|E|:", dict(sorted(dist.items())))
for m, O, C, E in sorted(top, reverse=True):
    print("  max|E|", m, "O", O, "C", C, "E", E)
sys.stdout.flush()

# ---------------- families ----------------


def forms_of(S, R1, R2, sizes):
    out = []
    for r in sizes:
        for sub in itertools.combinations(S, r):
            for sg in itertools.product((1, -1), repeat=r):
                out.append((sum(e * R1[i] for e, i in zip(sg, sub)), sum(e * R2[i] for e, i in zip(sg, sub))))
    return out


def ternary_forms(S, R1, R2):
    out = []
    for e in itertools.product((-1, 0, 1), repeat=5):
        if any(e):
            out.append((sum(a * R1[i] for a, i in zip(e, S)), sum(a * R2[i] for a, i in zip(e, S))))
    return out


def generic_diss(S, R1, R2):
    return all(f != (0, 0) for f in ternary_forms(S, R1, R2))


def diss_at(S, R1, R2, t):
    return all(a + t * b != 0 for a, b in ternary_forms(S, R1, R2))


def roots(pairs):
    out = set()
    for a, b in pairs:
        if b != 0:
            t = Fraction(-a, b)
            if t > 0:
                out.add(t)
    return out


def count_at(Fi, Fj, t):
    Vi = {abs(a + t * b) for a, b in Fi} - {0}
    Vj = {abs(a + t * b) for a, b in Fj} - {0}
    return len(Vi & Vj)


# ---------------- families (group version) ----------------
import numpy as np


def forms_np(S, R1, R2):
    A, B = [], []
    for r in (2, 4):
        for sub in itertools.combinations(S, r):
            for sg in itertools.product((1, -1), repeat=r):
                A.append(sum(e * R1[i] for e, i in zip(sg, sub)))
                B.append(sum(e * R2[i] for e, i in zip(sg, sub)))
    return np.array(A, dtype=np.int64), np.array(B, dtype=np.int64)


def tern_np(S, R1, R2):
    A, B = [], []
    for e in itertools.product((-1, 0, 1), repeat=5):
        if any(e):
            A.append(sum(a * R1[i] for a, i in zip(e, S)))
            B.append(sum(a * R2[i] for a, i in zip(e, S)))
    return np.array(A, dtype=np.int64), np.array(B, dtype=np.int64)


def frac_set(num, den):
    """positive fractions num/den (den != 0) as reduced (p, q) tuples"""
    m = den != 0
    num, den = num[m], den[m]
    s = np.sign(den)
    num, den = num * s, den * s
    m = num > 0
    num, den = num[m], den[m]
    g = np.gcd(num, den)
    return set(zip((num // g).tolist(), (den // g).tolist()))


def gen_diss(T):
    A, B = T
    return not np.any((A == 0) & (B == 0))


def diss_at(T, p, q):
    A, B = T
    return not np.any(q * A + p * B == 0)


def count_group(FG, p, q):
    vals = None
    for A, B in FG:
        v = np.abs(q * A + p * B)
        v = np.unique(v[v != 0])
        vals = v if vals is None else np.intersect1d(vals, v, assume_unique=True)
    return len(vals)


worst = 0
TG = (1000003, 999331)
FAMSEL = [int(a[4:]) for a in sys.argv[2:] if a.startswith('fam=')]
for fi, (R1, R2) in enumerate(fams if DO_FAMS else []):
    if FAMSEL and fi not in FAMSEL:
        continue
    n = 13
    gen = [S for S in itertools.combinations(range(n), 5) if gen_diss(tern_np(S, R1, R2))]
    sample = random.sample(gen, min(30, len(gen)))
    F = {S: forms_np(S, R1, R2) for S in sample}
    TT = {S: tern_np(S, R1, R2) for S in sample}
    # greedy groups over all generic subsets
    Fall_ = {S: forms_np(S, R1, R2) for S in gen}
    TTall = {S: tern_np(S, R1, R2) for S in gen}
    F.update(Fall_); TT.update(TTall)

    def greedy(first):
        G = [first]
        c = count_group([F[first]], *TG)
        while c > 8 and len(G) < 8:
            nxt = min((count_group([F[S] for S in G + [X]], *TG), X) for X in gen if X not in G)
            if nxt[0] >= c:
                break
            c, G = nxt[0], G + [nxt[1]]
        return c, G

    good = []
    for first in random.sample(gen, 4):
        good.append(greedy(first))
    good.sort(key=lambda z: (z[0], len(z[1])))
    good = [g for g in good if g[0] <= 11]
    assert good, "no group with generic count <= 11"
    c0, G = good[0]
    cand = set()
    for Si, Sj in itertools.combinations(G, 2):
        Ai, Bi = F[Si]
        Aj, Bj = F[Sj]
        num = (Aj[None, :] - Ai[:, None]).ravel()
        den = (Bi[:, None] - Bj[None, :]).ravel()
        cand |= frac_set(num, den)
    for S in G:
        A, B = TT[S]
        cand |= frac_set(-A, B)
    assert TG not in cand
    c1 = [t for t in cand if not all(diss_at(TT[S], *t) for S in G) or count_group([F[S] for S in G], *t) >= 12]
    surv = []
    for t in c1:
        safe = False
        for c, H in good[1:60]:
            if all(diss_at(TT[S], *t) for S in H) and count_group([F[S] for S in H], *t) <= 11:
                safe = True
                break
        if not safe:
            surv.append(t)
    fam_best = 0
    detail = []
    nodd = 0
    for (p, q) in sorted(surv):
        v = [q * R1[i] + p * R2[i] for i in range(n)]
        if any(v[i] <= 0 for i in range(n)) or any(v[i] >= v[i + 1] for i in range(n - 1)):
            continue
        vals = [(x & -x) for x in v]
        if len(set(vals)) != 1:
            continue
        O = [x // vals[0] for x in v]
        nodd += 1
        C, _ = C_of(O)
        if len(C) >= 11:
            m, E = maxE(O, C)
        else:
            m, E = len(C), None
        detail.append((m, O, len(C), E))
        fam_best = max(fam_best, m)
    Cg = None
    for (gp, gq) in ((1000003, 999331), (1000004, 999331), (1000003, 999332)):
        vg = [gq * R1[i] + gp * R2[i] for i in range(n)]
        if len({x & -x for x in vg}) == 1:
            Og = [x // (vg[0] & -vg[0]) for x in vg]
            Cg, _ = C_of(Og)
            break
    worst = max(worst, fam_best, c0)
    print("family R1", list(R1), "R2", list(R2), "| generic diss.", len(gen), "| group generic count", c0,
          "| candidates", len(cand), "->", len(c1), "-> survivors", len(surv), "odd", nodd,
          "| max at odd survivors", fam_best, "| |C| generic odd point", (len(Cg) if Cg is not None else "n/a"))
    for m, O, lc, E in sorted(detail, key=lambda z: -z[0])[:3]:
        print("    ", m, "|C|", lc, O, E)
    sys.stdout.flush()
print("overall bound on |E| for |O| = 13 (families):", worst)
