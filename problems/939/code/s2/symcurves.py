"""G-symmetric special curves for Erdos #939 at r = 5.

A special curve is an identity  k1 A1 + k2 A2 + k3 A3 + k4 A4 = 0  of binary forms of degree d
(A_i = prod_p l_p^{e_i(p)}, no point where >= 3 forms vanish, the 4 forms spanning a 3-space)
whose orbifold  sum_p (1 - 1/m_p),  m_p = max_i ceil(5 / e_i(p)) over e_i(p) > 0,  is <= 2.

Here a finite group G < PGL2(C) permutes the four terms.  For each faithful action of G on the
4 terms, each orbit O has a representative A_O whose divisor is stable under the stabiliser H_O:
a sum of H_O-orbits of points (generic = 1 free parameter, or at fixed points of elements of G
= no parameter).  Expected dimension:
    dim = #free point orbits - [G cyclic] - (D_chi - c + 1),
D_chi = dim of the chi-isotypic part of degree-d forms (for the lifted group), c = #term orbits,
chi a 1-dim character with P_chi(A_O) != 0 for every orbit.

usage:
  python symcurves.py count G dmin dmax [dimmin]          -- list shapes with dim >= dimmin
  python symcurves.py solve G d starts seed [dimmin] [lo:hi]
"""
import sys, itertools, math, cmath, random
import numpy as np
from scipy.optimize import least_squares

W3 = cmath.exp(2j * math.pi / 3)
GEN = {
    'C2': [[[-1, 0], [0, 1]]],
    'C3': [[[W3, 0], [0, 1]]],
    'C4': [[[1j, 0], [0, 1]]],
    'V4': [[[-1, 0], [0, 1]], [[0, 1], [1, 0]]],
    'S3': [[[W3, 0], [0, 1]], [[0, 1], [1, 0]]],
    'D4': [[[1j, 0], [0, 1]], [[0, 1], [1, 0]]],
}
CYCLIC = {'C2', 'C3', 'C4'}
TOL = 1e-8


# ---------------------------------------------------------------- group machinery
def pnorm(M):
    """projective normalisation of a 2x2 matrix"""
    M = np.array(M, dtype=complex)
    flat = M.flatten()
    k = next(i for i in range(4) if abs(flat[i]) > 1e-9)
    return M / flat[k]


def key(M):
    return tuple(np.round(np.concatenate([M.real.flatten(), M.imag.flatten()]), 6) + 0.0)


def gen_group(gens, projective):
    gens = [np.array(g, dtype=complex) for g in gens]
    norm = pnorm if projective else (lambda M: M)
    I = np.eye(2, dtype=complex)
    elems = {key(norm(I)): norm(I)}
    frontier = [norm(I)]
    while frontier:
        new = []
        for A in frontier:
            for g in gens:
                B = norm(A @ g)
                k = key(B)
                if k not in elems:
                    elems[k] = B
                    new.append(B)
        frontier = new
        if len(elems) > 200:
            raise RuntimeError('group too large')
    return list(elems.values())


def mob(M, p):
    """Moebius action on a projective point p = (a, b) (normalised)"""
    v = M @ np.array(p, dtype=complex)
    return pt(v)


def pt(v):
    a, b = complex(v[0]), complex(v[1])
    if abs(b) > abs(a) * 1e-12 and abs(b) > 1e-300:
        return (a / b, 1.0 + 0j)
    return (1.0 + 0j, 0j)


def same(p, q, tol=1e-7):
    return abs(p[0] * q[1] - p[1] * q[0]) < tol * (abs(p[0]) + abs(p[1])) * (abs(q[0]) + abs(q[1]))


def chordal(p, q):
    num = abs(p[0] * q[1] - p[1] * q[0])
    return num / (math.hypot(abs(p[0]), abs(p[1])) * math.hypot(abs(q[0]), abs(q[1])))


def subgroups(PG):
    n = len(PG)
    idx = {key(g): i for i, g in enumerate(PG)}
    mul = [[idx[key(pnorm(PG[i] @ PG[j]))] for j in range(n)] for i in range(n)]
    e = idx[key(pnorm(np.eye(2)))]
    subs = set()
    for r in range(1, n + 1):
        for S in itertools.combinations(range(n), r):
            if e not in S:
                continue
            Ss = set(S)
            if all(mul[a][b] in Ss for a in S for b in S):
                subs.add(frozenset(S))
    return [sorted(s) for s in subs], mul, e


def conj_classes_of_subgroups(PG, subs, mul):
    n = len(PG)
    inv = [next(j for j in range(n) if mul[i][j] == mul[0][0] or False) for i in range(n)]
    e = [i for i in range(n) if all(mul[i][j] == j for j in range(n))][0]
    inv = [next(j for j in range(n) if mul[i][j] == e) for i in range(n)]
    classes = []
    seen = set()
    for S in subs:
        fs = frozenset(S)
        if fs in seen:
            continue
        cl = set()
        for g in range(n):
            T = frozenset(mul[mul[g][s]][inv[g]] for s in S)
            cl.add(T)
        seen |= cl
        classes.append(sorted(S))
    return classes, inv, e


def cosets(n, H, mul):
    reps = []
    covered = set()
    for g in range(n):
        if g in covered:
            continue
        reps.append(g)
        for h in H:
            covered.add(mul[g][h])
    return reps


def faithful_actions(Gname):
    PG = gen_group(GEN[Gname], True)
    n = len(PG)
    subs, mul, e = subgroups(PG)
    classes, inv, e = conj_classes_of_subgroups(PG, subs, mul)
    acts = []
    for r in range(1, 5):
        for combo in itertools.combinations_with_replacement(range(len(classes)), r):
            sizes = [n // len(classes[c]) for c in combo]
            if sum(sizes) != 4:
                continue
            # kernel = intersection of all conjugates of all stabilisers
            ker = set(range(n))
            for c in combo:
                H = classes[c]
                for g in range(n):
                    ker &= {mul[mul[g][h]][inv[g]] for h in H}
            if len(ker) > 1:
                continue
            acts.append([classes[c] for c in combo])
    return PG, mul, inv, e, acts


# ---------------------------------------------------------------- forms
def lin(p):
    a, b = p
    return np.array([b, -a], dtype=complex)        # b X - a Y ; coeff of X^(1-k) Y^k


def form_from_div(div, d):
    F = np.array([1.0 + 0j])
    for p, ex in div:
        L = lin(p)
        for _ in range(ex):
            F = np.convolve(F, L)
    assert len(F) == d + 1, (len(F), d)
    return F


def rho_matrix(M, d):
    """matrix of F -> F o M^{-1} on degree-d forms (coefficient vectors)"""
    Mi = np.linalg.inv(np.array(M, dtype=complex))
    m00, m01, m10, m11 = Mi[0, 0], Mi[0, 1], Mi[1, 0], Mi[1, 1]
    R = np.zeros((d + 1, d + 1), dtype=complex)
    lx = np.array([m00, m01])    # X -> m00 X + m01 Y
    ly = np.array([m10, m11])    # Y -> m10 X + m11 Y
    for k in range(d + 1):
        P = np.array([1.0 + 0j])
        for _ in range(d - k):
            P = np.convolve(P, lx)
        for _ in range(k):
            P = np.convolve(P, ly)
        R[:, k] = P
    return R


class Lifted:
    def __init__(self, Gname, d):
        self.G = gen_group(GEN[Gname], False)
        self.d = d
        self.R = [rho_matrix(g, d) for g in self.G]
        self.chars = self._chars(Gname)
        self.P = []
        for chi in self.chars:
            P = sum(np.conj(c) * R for c, R in zip(chi, self.R)) / len(self.G)
            self.P.append(P)

    def _chars(self, Gname):
        gens = [np.array(g, dtype=complex) for g in GEN[Gname]]
        G = self.G
        idx = {key(g): i for i, g in enumerate(G)}
        n = len(G)
        orders = []
        for g in gens:
            k, A = 1, g.copy()
            while key(A) != key(np.eye(2, dtype=complex)):
                A = A @ g
                k += 1
            orders.append(k)
        out = []
        for vals in itertools.product(*[[cmath.exp(2j * math.pi * j / o) for j in range(o)]
                                        for o in orders]):
            chi = [None] * n
            chi[idx[key(np.eye(2, dtype=complex))]] = 1.0 + 0j
            frontier = [idx[key(np.eye(2, dtype=complex))]]
            ok = True
            while frontier and ok:
                new = []
                for a in frontier:
                    for gi, g in enumerate(gens):
                        b = idx[key(G[a] @ g)]
                        v = chi[a] * vals[gi]
                        if chi[b] is None:
                            chi[b] = v
                            new.append(b)
                        elif abs(chi[b] - v) > 1e-6:
                            ok = False
                            break
                    if not ok:
                        break
                frontier = new
            if ok:
                out.append(chi)
        return out


# ---------------------------------------------------------------- shapes
class Setup:
    def __init__(self, Gname):
        self.Gname = Gname
        self.PG, self.mul, self.inv, self.e, self.acts = faithful_actions(Gname)
        n = len(self.PG)
        # special points: fixed points of nontrivial elements
        sp = []
        for i, g in enumerate(self.PG):
            if i == self.e:
                continue
            w, V = np.linalg.eig(g)
            for k in range(2):
                p = pt(V[:, k])
                if not any(same(p, q) for q in sp):
                    sp.append(p)
        self.special = sp

    def H_orbits_special(self, H):
        orbs = []
        used = [False] * len(self.special)
        for i, p in enumerate(self.special):
            if used[i]:
                continue
            orb = []
            for h in H:
                q = mob(self.PG[h], p)
                if not any(same(q, r) for r in orb):
                    orb.append(q)
            for j, r in enumerate(self.special):
                if any(same(r, q) for q in orb):
                    used[j] = True
            orbs.append(orb)
        return orbs


def div_slots(setup, H, d, maxfree=6, maxsmall=4, maxspec=3, maxspecexp=12):
    """enumerate H-stable divisors of degree d as lists of slots
    slot = ('g', e) generic H-orbit with exponent e (|H| points)
         = ('s', j, e) special H-orbit number j with exponent e
    generic slots with exponent < 5 create |G| orbifold points each: at most maxsmall points."""
    h = len(H)
    G = len(setup.PG)
    sorbs = setup.H_orbits_special(H)
    res = []
    small_cap = maxsmall // G          # number of generic small-exponent slots allowed

    def rec(rem, j, acc):
        if j < len(sorbs):
            size = len(sorbs[j])
            nspec = sum(1 for s in acc if s[0] == 's')
            top = min(rem // size, maxspecexp) if nspec < maxspec else 0
            for e in range(0, top + 1):
                rec(rem - e * size, j + 1, acc + ([('s', j, e)] if e else []))
            return

        def grec(rem2, maxe, acc2, nfree, nsmall):
            if rem2 == 0:
                res.append(acc2)
                return
            if nfree >= maxfree:
                return
            for e in range(min(maxe, rem2 // h), 0, -1):
                ns = nsmall + (1 if e < 5 else 0)
                if ns > small_cap:
                    continue
                grec(rem2 - e * h, e, acc2 + [('g', e)], nfree + 1, ns)
        grec(rem, d, acc, 0, 0)
    rec(d, 0, [])
    return res, sorbs


def build_terms(setup, act, slotlists, sorbs_list, zs):
    """return list of 4 divisors (lists of (point, exponent)) and the orbit structure"""
    PG, mul = setup.PG, setup.mul
    terms = []
    orbit_of = []
    zi = 0
    for oi, H in enumerate(act):
        slots = slotlists[oi]
        sorbs = sorbs_list[oi]
        base = []
        for s in slots:
            if s[0] == 's':
                for p in sorbs[s[1]]:
                    base.append((p, s[2]))
            else:
                z = (zs[zi], 1.0 + 0j)
                zi += 1
                orb = []
                for hh in H:
                    q = mob(PG[hh], z)
                    if not any(same(q, r) for r in orb):
                        orb.append(q)
                for q in orb:
                    base.append((q, s[1]))
        reps = cosets(len(PG), H, mul)
        for g in reps:
            terms.append([(mob(PG[g], p), ex) for p, ex in base])
            orbit_of.append(oi)
    return terms, orbit_of


def merge_div(div):
    out = []
    for p, e in div:
        for k, (q, f) in enumerate(out):
            if same(p, q):
                out[k] = (q, f + e)
                break
        else:
            out.append((p, e))
    return out


def analyse_config(terms):
    """points, exponent table, orbifold sum, validity"""
    pts = []
    for div in terms:
        for p, e in div:
            if not any(same(p, q) for q in pts):
                pts.append(p)
    E = np.zeros((4, len(pts)), dtype=int)
    for i, div in enumerate(terms):
        for p, e in merge_div(div):
            j = next(k for k, q in enumerate(pts) if same(p, q))
            E[i, j] += e
    ok = True
    orb = 0.0
    for j in range(len(pts)):
        col = [e for e in E[:, j] if e > 0]
        if len(col) > 2:
            ok = False
        m = max(math.ceil(5 / e) for e in col)
        orb += 1 - 1 / m
    # distinct terms
    sigs = set()
    for i in range(4):
        s = tuple(E[i])
        if s in sigs:
            ok = False
        sigs.add(s)
    return pts, E, orb, ok


def shape_list(Gname, d, dimmin=0, maxfree=6, verbose=False):
    setup = Setup(Gname)
    lifted = Lifted(Gname, d)
    out = []
    rng = np.random.default_rng(1)
    Dpos = [int(round(np.trace(P).real)) for P in lifted.P]
    if not any(D > 0 for D in Dpos):
        return setup, out
    Dmin = min(D for D in Dpos if D > 0)
    G = len(setup.PG)
    for ai, act in enumerate(setup.acts):
        per_orbit = [div_slots(setup, H, d, maxfree) for H in act]
        need = Dmin - len(act) + 1 + (1 if Gname in CYCLIC else 0) + dimmin
        annotated = []
        nf_max = [max(sum(1 for s in sl if s[0] == 'g') for sl in po[0]) for po in per_orbit]
        for oi, po in enumerate(per_orbit):
            lst = []
            H = act[oi]
            reps = cosets(len(setup.PG), H, setup.mul)
            nf_need = need - (sum(nf_max) - nf_max[oi])
            for sl in po[0]:
                if sum(1 for s in sl if s[0] == 'g') < nf_need:
                    continue
                # orbit-internal check: no point in >= 3 terms of this orbit
                nfz = sum(1 for s in sl if s[0] == 'g')
                zz = list(rng.normal(size=nfz) + 1j * rng.normal(size=nfz))
                base = []
                for s in sl:
                    if s[0] == 's':
                        base += [(p, s[2]) for p in po[1][s[1]]]
                    else:
                        z = (zz.pop(), 1.0 + 0j)
                        orbz = []
                        for hh in H:
                            q = mob(setup.PG[hh], z)
                            if not any(same(q, r) for r in orbz):
                                orbz.append(q)
                        base += [(q, s[1]) for q in orbz]
                cnt = []
                bad = False
                for g in reps:
                    for p, ex in base:
                        q = mob(setup.PG[g], p)
                        for k, (r, c) in enumerate(cnt):
                            if same(q, r):
                                cnt[k] = (r, c + 1)
                                if c + 1 > 2:
                                    bad = True
                                break
                        else:
                            cnt.append((q, 1))
                if bad:
                    continue
                nf = sum(1 for s in sl if s[0] == 'g')
                nsg = sum(1 for s in sl if s[0] == 'g' and s[1] < 5)
                lst.append((nf, nsg, sl))
            annotated.append(lst)
        maxnf = [max(a[0] for a in lst) for lst in annotated]

        def combos(i, nf_sum, small_pts, acc):
            if i == len(annotated):
                if nf_sum >= need:
                    yield list(acc)
                return
            rest = sum(maxnf[i + 1:])
            for nf, nsg, sl in annotated[i]:
                if nf_sum + nf + rest < need:
                    continue
                sp = small_pts + nsg * G
                if sp > 4:
                    continue
                yield from combos(i + 1, nf_sum + nf, sp, acc + [sl])

        for combo in combos(0, 0, 0, []):
            sorbs_list = [po[1] for po in per_orbit]
            nfree = sum(1 for sl in combo for s in sl if s[0] == 'g')
            params = nfree - (1 if Gname in CYCLIC else 0)
            if params < 0 or params - (Dmin - len(act) + 1) < dimmin:
                continue
            # quick orbifold pre-check on special-position slots with small exponents
            nsm = sum(1 for sl in combo for s in sl if s[0] == 's' and s[2] < 5)
            if nsm > 8:
                continue
            zs = rng.normal(size=nfree) + 1j * rng.normal(size=nfree)
            terms, orbit_of = build_terms(setup, act, combo, sorbs_list, zs)
            pts, E, orb, ok = analyse_config(terms)
            if not ok or orb > 2 + 1e-9:
                continue
            A = [form_from_div(t, d) for t in terms]
            reps = [orbit_of.index(o) for o in range(len(act))]
            best = None
            for ci, P in enumerate(lifted.P):
                D = int(round(np.trace(P).real))
                if D == 0:
                    continue
                if all(np.linalg.norm(P @ A[r]) > 1e-8 * np.linalg.norm(A[r]) for r in reps):
                    eqs = D - len(act) + 1
                    if best is None or eqs < best[0]:
                        best = (eqs, ci, D)
            if best is None:
                continue
            dim = params - best[0]
            if dim >= dimmin:
                out.append(dict(G=Gname, d=d, act=ai, combo=combo, dim=dim, chi=best[1],
                                D=best[2], orb=orb, npts=len(pts), E=E, nfree=nfree))
    return setup, out


def describe(setup, sh):
    act = setup.acts[sh['act']]
    parts = []
    for H, sl in zip(act, sh['combo']):
        parts.append('|H|=%d:' % len(H) + ','.join(
            ('g%d' % s[1]) if s[0] == 'g' else ('s%d^%d' % (s[1], s[2])) for s in sl))
    return '%s d=%d act%d dim=%d D=%d orb=%.2f  %s' % (
        sh['G'], sh['d'], sh['act'], sh['dim'], sh['D'], sh['orb'], ' | '.join(parts))


# ---------------------------------------------------------------- solver
def residual_setup(setup, sh):
    act = setup.acts[sh['act']]
    combo = sh['combo']
    d = sh['d']
    per_orbit = [div_slots(setup, H, d, 99)[1] for H in act]
    nfree = sh['nfree']
    cyc = setup.Gname in CYCLIC

    def unpack(x):
        nz = nfree - (1 if cyc and nfree else 0)
        zr = x[:nz] + 1j * x[nz:2 * nz]
        zs = ([1.0 + 0j] if cyc and nfree else []) + list(zr)
        k = x[2 * nz:2 * nz + 3] + 1j * x[2 * nz + 3:2 * nz + 6]
        return zs, np.concatenate([[1.0 + 0j], k])

    def fun(x):
        zs, kap = unpack(x)
        terms, _ = build_terms(setup, act, combo, per_orbit, zs)
        A = [form_from_div(t, d) for t in terms]
        A = [a / np.max(np.abs(a)) for a in A]
        r = sum(k * a for k, a in zip(kap, A))
        return np.concatenate([r.real, r.imag])

    nz = nfree - (1 if cyc and nfree else 0)
    return fun, unpack, 2 * nz + 6, per_orbit


def solve_shape(setup, sh, starts, rng, tol=1e-11):
    fun, unpack, nx, per_orbit = residual_setup(setup, sh)
    act = setup.acts[sh['act']]
    hits = []
    for _ in range(starts):
        x0 = rng.normal(size=nx) * 1.2
        try:
            sol = least_squares(fun, x0, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                                max_nfev=400 * nx) if 2 * (sh['d'] + 1) >= nx else \
                least_squares(fun, x0, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                              max_nfev=400 * nx)
        except Exception:
            continue
        if not np.all(np.isfinite(sol.x)) or np.linalg.norm(sol.fun) > tol:
            continue
        zs, kap = unpack(sol.x)
        terms, orbit_of = build_terms(setup, act, sh['combo'], per_orbit, zs)
        pts, E, orb, ok = analyse_config(terms)
        if not ok:
            continue
        # degeneracy: points collapsing, kappa small, 3-term relations
        dmin = min((chordal(p, q) for p, q in itertools.combinations(pts, 2)), default=1)
        A = np.array([form_from_div(t, sh['d']) for t in terms])
        A = A / np.linalg.norm(A, axis=1)[:, None]
        s3 = min(np.linalg.svd(A[list(c)].T, compute_uv=False)[-1]
                 for c in itertools.combinations(range(4), 3))
        kn = np.abs(kap) / np.max(np.abs(kap))
        if dmin < 1e-4 or s3 < 1e-6 or len(pts) != sh['npts']:
            continue
        hits.append(dict(x=sol.x, zs=zs, kap=kap, dmin=dmin, s3=s3, pts=pts, E=E, terms=terms))
    return hits


def classify_hit(h):
    """rationality test via distinguished points (unique exponent signature)"""
    pts, E = h['pts'], h['E']
    sig = [tuple(E[:, j]) for j in range(len(pts))]
    from collections import Counter
    cnt = Counter(sig)
    dist = [j for j in range(len(pts)) if cnt[sig[j]] == 1]
    if len(dist) < 3:
        return 'few-distinguished(%d)' % len(dist), None
    a, b, c = [pts[j] for j in dist[:3]]

    def T(p):
        # cross-ratio coordinate sending a->0, b->inf, c->1
        def det(u, v):
            return u[0] * v[1] - u[1] * v[0]
        num = det(p, a) * det(c, b)
        den = det(p, b) * det(c, a)
        return num / den if abs(den) > 1e-300 else complex('inf')

    classes = {}
    for j in range(len(pts)):
        if j in dist[:3]:
            continue
        classes.setdefault(sig[j], []).append(T(pts[j]))
    worst = 0.0
    rec = []
    for s, vals in classes.items():
        poly = np.poly(vals)       # elementary symmetric functions
        for co in poly[1:]:
            worst = max(worst, abs(co.imag))
            rec.append(co)
    if worst > 1e-6:
        return 'non-real', rec
    # rational recognition
    from fractions import Fraction
    bad = 0
    for co in rec:
        fr = Fraction(co.real).limit_denominator(1000)
        if abs(float(fr) - co.real) > 1e-10 * max(1, abs(co.real)):
            bad += 1
    return ('RATIONAL?' if bad == 0 else 'real-irrational'), rec


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'count':
        G, d0, d1 = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
        dimmin = int(sys.argv[5]) if len(sys.argv) > 5 else 0
        for d in range(d0, d1 + 1):
            setup, shl = shape_list(G, d, dimmin)
            print('== %s d=%d : %d shapes with dim >= %d' % (G, d, len(shl), dimmin), flush=True)
            for sh in shl:
                print('   ', describe(setup, sh))
    elif mode == 'solve':
        G, d, starts, seed = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        dimmin = int(sys.argv[6]) if len(sys.argv) > 6 else 0
        setup, shl = shape_list(G, d, dimmin)
        lo, hi = 0, len(shl)
        if len(sys.argv) > 7:
            lo, hi = map(int, sys.argv[7].split(':'))
        rng = np.random.default_rng(seed)
        print('== %s d=%d : %d shapes, solving %d:%d' % (G, d, len(shl), lo, hi), flush=True)
        for k in range(lo, min(hi, len(shl))):
            sh = shl[k]
            hits = solve_shape(setup, sh, starts, rng)
            tag = 'HIT ' if hits else 'none'
            print(tag, k, describe(setup, sh), len(hits), flush=True)
            seen = []
            for h in hits:
                cl, rec = classify_hit(h)
                sig = tuple(np.round(sorted(abs(z) for z in h['zs']), 5))
                if sig in seen:
                    continue
                seen.append(sig)
                print('     %s dmin=%.2e s3=%.2e zs=%s' % (cl, h['dmin'], h['s3'],
                      np.round(h['zs'], 6)), flush=True)
