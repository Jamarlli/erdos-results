"""Fast solver for symmetric shapes: compiled plan + holomorphic Jacobian.

usage: python fastsolve.py shapes.txt starts seed [filter] [lo:hi]
"""
import sys, re, itertools, math
import numpy as np
from scipy.optimize import least_squares
from symcurves import Setup, div_slots, cosets, CYCLIC, analyse_config, classify_hit, chordal
from solve_all import parse, quad_invariants, ratcheck

_setups = {}


def get_setup(G):
    if G not in _setups:
        _setups[G] = Setup(G)
    return _setups[G]


def binom_pow(a, b, e):
    """coefficients of (b X - a Y)^e, index k = coeff of X^(e-k) Y^k"""
    k = np.arange(e + 1)
    c = np.array([math.comb(e, int(i)) for i in k], dtype=float)
    return c * (b ** (e - k)) * ((-a) ** k)


def build_plan(setup, act, combo, d):
    PG, mul = setup.PG, setup.mul
    per_orbit = [div_slots(setup, H, d, 99)[1] for H in act]
    plan = []          # per term: list of (kind, data, e)
    orbit_of = []
    j = 0
    slot_index = []
    for oi, H in enumerate(act):
        base = []
        for s in combo[oi]:
            if s[0] == 's':
                for p in per_orbit[oi][s[1]]:
                    base.append(('fixed', p, s[2]))
            else:
                for h in H:
                    base.append(('gen', (j, PG[h]), s[1]))
                j += 1
        for g in cosets(len(PG), H, mul):
            term = []
            for kind, data, e in base:
                if kind == 'fixed':
                    v = PG[g] @ np.array(data, dtype=complex)
                    term.append(('fixed', (v[0], v[1]), e))
                else:
                    jj, M = data
                    term.append(('gen', (jj, PG[g] @ M), e))
            plan.append(term)
            orbit_of.append(oi)
    return plan, j


class Compiled:
    def __init__(self, G, d, ai, combo):
        self.setup = get_setup(G)
        self.d = d
        self.act = self.setup.acts[ai]
        self.plan, self.nfree = build_plan(self.setup, self.act, combo, d)
        self.cyc = G in CYCLIC and self.nfree > 0
        self.nz = self.nfree - (1 if self.cyc else 0)
        self.nx = 2 * (self.nz + 3)

    def zs(self, x):
        n = self.nz + 3
        zr = x[:self.nz] + 1j * x[n:n + self.nz]
        return np.concatenate([[1.0 + 0j], zr]) if self.cyc else zr

    def kap(self, x):
        n = self.nz + 3
        return np.concatenate([[1.0 + 0j], x[self.nz:n] + 1j * x[n + self.nz:2 * n]])

    def forms(self, z, want_deriv=False):
        A = []
        dA = []   # list per term of dict j -> derivative vector
        for term in self.plan:
            facs = []
            for kind, data, e in term:
                if kind == 'fixed':
                    a, b = data
                    facs.append((binom_pow(a, b, e), None))
                else:
                    jj, M = data
                    a = M[0, 0] * z[jj] + M[0, 1]
                    b = M[1, 0] * z[jj] + M[1, 1]
                    P = binom_pow(a, b, e)
                    if want_deriv:
                        # d/dz (b X - a Y)^e = e (bX - aY)^(e-1) (M10 X - M00 Y)
                        Pd = e * np.convolve(binom_pow(a, b, e - 1),
                                             np.array([M[1, 0], -M[0, 0]]))
                        facs.append((P, (jj, Pd)))
                    else:
                        facs.append((P, None))
            F = np.array([1.0 + 0j])
            for P, _ in facs:
                F = np.convolve(F, P)
            A.append(F)
            if want_deriv:
                dd = {}
                for idx, (P, der) in enumerate(facs):
                    if der is None:
                        continue
                    jj, Pd = der
                    G = Pd
                    for k2, (Q, _) in enumerate(facs):
                        if k2 != idx:
                            G = np.convolve(G, Q)
                    dd[jj] = dd.get(jj, 0) + G
                dA.append(dd)
        return A, dA

    def fun(self, x):
        z = self.zs(x)
        k = self.kap(x)
        A, _ = self.forms(z)
        r = sum(ki * a for ki, a in zip(k, A))
        return np.concatenate([r.real, r.imag])

    def jac(self, x):
        z = self.zs(x)
        k = self.kap(x)
        A, dA = self.forms(z, True)
        n = self.nz + 3
        J = np.zeros((self.d + 1, n), dtype=complex)
        off = 1 if self.cyc else 0
        for i in range(4):
            for jj, v in dA[i].items():
                col = jj - off
                if col >= 0:
                    J[:, col] += k[i] * v
        for i in range(1, 4):
            J[:, self.nz + i - 1] = A[i]
        return np.block([[J.real, -J.imag], [J.imag, J.real]])

    def points_terms(self, z):
        terms = []
        for term in self.plan:
            div = []
            for kind, data, e in term:
                if kind == 'fixed':
                    a, b = data
                else:
                    jj, M = data
                    a = M[0, 0] * z[jj] + M[0, 1]
                    b = M[1, 0] * z[jj] + M[1, 1]
                if abs(b) > 1e-12 * abs(a):
                    p = (a / b, 1.0 + 0j)
                else:
                    p = (1.0 + 0j, 0j)
                div.append((p, e))
            terms.append(div)
        return terms


def solve(C, starts, rng, npts_expected, tol=1e-12):
    hits = []
    for _ in range(starts):
        x0 = rng.normal(size=C.nx)
        try:
            sol = least_squares(C.fun, x0, jac=C.jac, method='lm', xtol=1e-15, ftol=1e-15,
                                gtol=1e-15, max_nfev=80 * C.nx)
        except Exception:
            continue
        if not np.all(np.isfinite(sol.x)):
            continue
        z = C.zs(sol.x)
        k = C.kap(sol.x)
        A, _ = C.forms(z)
        scale = max(np.max(np.abs(ki * a)) for ki, a in zip(k, A))
        if scale == 0 or np.linalg.norm(sol.fun) / scale > tol:
            continue
        terms = C.points_terms(z)
        pts, E, orb, ok = analyse_config(terms)
        if not ok or len(pts) != npts_expected:
            continue
        dmin = min((chordal(p, q) for p, q in itertools.combinations(pts, 2)), default=1)
        An = np.array([a / np.linalg.norm(a) for a in A])
        s3 = min(np.linalg.svd(An[list(c)].T, compute_uv=False)[-1]
                 for c in itertools.combinations(range(4), 3))
        if dmin < 1e-5 or s3 < 1e-7:
            continue
        hits.append(dict(x=sol.x, zs=z, kap=k, dmin=dmin, s3=s3, pts=pts, E=E, terms=terms))
    return hits


if __name__ == '__main__':
    fname, starts, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    filt = sys.argv[4] if len(sys.argv) > 4 and sys.argv[4] != '-' else ''
    lo, hi = (map(int, sys.argv[5].split(':')) if len(sys.argv) > 5 else (0, 10**9))
    rng = np.random.default_rng(seed)
    lines = [l for l in open(fname) if parse(l) and (not filt or filt in l)]
    for li, line in enumerate(lines):
        if not (lo <= li < hi):
            continue
        G, d, ai, dim, D, combo = parse(line)
        C = Compiled(G, d, ai, combo)
        z0 = np.random.default_rng(5).normal(size=C.nfree) + 1j
        pts0, E0, orb0, ok0 = analyse_config(C.points_terms(z0))
        hits = solve(C, starts, rng, len(pts0))
        print(('HIT ' if hits else 'none'), li, line.strip(), len(hits), flush=True)
        seen = []
        for h in hits:
            sig = tuple(np.round(sorted(abs(k) for k in h['kap'] / h['kap'][0]), 4))
            if sig in seen:
                continue
            seen.append(sig)
            cl, rec = classify_hit(h)
            extra = ''
            if cl.startswith('few'):
                qi = quad_invariants(h)
                if qi is not None:
                    extra = ' quad-inv: ' + ratcheck(qi)
            print('     %s%s dmin=%.2e s3=%.2e zs=%s kap=%s' % (
                cl, extra, h['dmin'], h['s3'], np.round(h['zs'], 6),
                np.round(h['kap'] / np.max(np.abs(h['kap'])), 5)), flush=True)
