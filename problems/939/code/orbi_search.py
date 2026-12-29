"""Search for "special curves" of the r = 5 problem.

A special curve is a 4-term identity  sum_i kappa_i A_i = 0  of binary forms of degree d
(over C), A_i = prod_p l_p^{e_i(p)}, whose induced Campana orbifold on P^1 has chi >= 0.
Points p:
  special points with fixed position: 'inf' (l = Y), 0 (l = X), -1 (l = X + Y);
  in the 4-point framework a movable special point lam (l = X - lam*Y);
  var points: l = X - t*Y with t unknown, exponent >= 5, each in exactly one form.
At a special point the exponent is 0 or >= the framework minimum:
  55   : inf>=1, 0>=1               2 points, cover z -> z^5 (spherical)
  235  : inf>=1, 0>=2, -1>=3        3 points, icosahedral; contains every 3-point spherical case
  333  : inf>=2, 0>=2, -1>=2        Euclidean, cover = elliptic curve with j = 0
  2222 : all four >= 3              Euclidean, cover = intersection of two quadrics
(A point where a form vanishes to order e < 5 forces orbifold multiplicity ceil(5/e) there.)

Shape filters: at most 2 forms vanish at any point (joint coprimality); every special point
is a genuine orbifold point (some 0 < e < 5) -- for 55 at least one; no two root-free
forms with equal exponents; truncated SMT (Wronskian) bound d <= sum N2 - 6 - s2;
expected dimension >= dimmin.

usage: python orbi_search.py FW d starts seed [lo:hi] [--count] [--dimmin=k]
"""
import sys, math, itertools
import numpy as np
from scipy.optimize import least_squares

FW = {
    '55':   [('inf', None, 1), ('fix', 0.0, 1)],
    '235':  [('inf', None, 1), ('fix', 0.0, 2), ('fix', -1.0, 3)],
    '333':  [('inf', None, 2), ('fix', 0.0, 2), ('fix', -1.0, 2)],
    '2222': [('inf', None, 3), ('fix', 0.0, 3), ('fix', -1.0, 3), ('lam', None, 3)],
}
SYM = {'55': True, '235': False, '333': True, '2222': True}


def parts_ge5(total, maxe=None):
    if maxe is None:
        maxe = total
    if total == 0:
        yield ()
        return
    for e in range(min(total, maxe), 4, -1):
        for rest in parts_ge5(total - e, e):
            yield (e,) + rest


def form_types(d, mins):
    out = []
    for sp in itertools.product(*[[0] + list(range(m, d + 1)) for m in mins]):
        E = sum(sp)
        if E <= d:
            for ex in parts_ge5(d - E):
                out.append((sp, ex))
    return out


def canon(forms, sym):
    k = len(forms[0][0])
    perms = itertools.permutations(range(k)) if sym else [tuple(range(k))]
    best = None
    for p in perms:
        f = tuple(sorted((tuple(sp[j] for j in p), ex) for sp, ex in forms))
        if best is None or f < best:
            best = f
    return best


def shape_stats(fw, d, forms):
    pts = FW[fw]
    nv = sum(len(ex) for _, ex in forms)
    n2 = 0
    s2 = 0
    for sp, ex in forms:
        n2 += 2 * len(ex) + sum(min(e, 2) for e in sp)
    for j in range(len(pts)):
        if sum(1 for sp, _ in forms if sp[j] >= 2) == 2:
            s2 += 1
    nlam = sum(1 for p in pts if p[0] == 'lam')
    nfix = len(pts) - nlam
    torus = max(0, 3 - nfix)
    dim = nv + nlam + 3 - torus - (d + 1)
    return n2, s2, dim


def shapes(fw, d, dimmin=-99):
    pts = FW[fw]
    mins = [p[2] for p in pts]
    types = form_types(d, mins)
    seen = set()
    out = []
    for combo in itertools.combinations_with_replacement(types, 4):
        ok = True
        used = 0
        for j in range(len(pts)):
            users = [sp[j] for sp, _ in combo if sp[j] > 0]
            if len(users) > 2:
                ok = False
                break
            if any(e < 5 for e in users):
                used += 1
        if not ok:
            continue
        if fw == '55':
            if used < 1:
                continue
        elif used < len(pts):
            continue
        mono = [sp for sp, ex in combo if len(ex) == 0]
        if len(set(mono)) < len(mono):
            continue
        if fw == '55' and len(mono) >= 3:      # Hajos: <=3 monomials cannot give a 5-fold root
            continue
        n2, s2, dim = shape_stats(fw, d, combo)
        if d > n2 - 6 - s2 or dim < dimmin:
            continue
        c = canon(combo, SYM[fw])
        if c in seen:
            continue
        seen.add(c)
        out.append((c, dim))
    return out


def lin_pow(t, e):
    return np.array([math.comb(e, k) * (-t) ** k for k in range(e + 1)], dtype=complex)


class Shape:
    def __init__(self, fw, d, forms):
        self.fw, self.d, self.forms = fw, d, forms
        self.pts = FW[fw]
        self.nv = sum(len(ex) for _, ex in forms)
        self.lam = any(p[0] == 'lam' for p in self.pts)
        self.nvar = self.nv + (1 if self.lam else 0) + 3
        # factor list per form: (kind, key, e); key = fixed value, or index into w
        self.fac = []
        pos = 0
        lam_idx = self.nv
        for sp, ex in forms:
            fl = []
            for (kind, val, _), e in zip(self.pts, sp):
                if e == 0:
                    continue
                if kind == 'inf':
                    fl.append(('inf', None, e))
                elif kind == 'fix':
                    fl.append(('fix', val, e))
                else:
                    fl.append(('var', lam_idx, e))
            for e in ex:
                fl.append(('var', pos, e))
                pos += 1
            self.fac.append(fl)

    def kap(self, w):
        return np.concatenate([[1.0 + 0j], w[self.nvar - 3:]])

    def form(self, i, w, skip=None):
        p = np.array([1.0 + 0j])
        for kind, key, e in self.fac[i]:
            if kind == 'inf':
                q = np.zeros(e + 1, dtype=complex)
                q[-1] = 1.0
            else:
                t = key if kind == 'fix' else w[key]
                if kind == 'var' and key == skip:
                    q = -e * np.concatenate([[0j], lin_pow(t, e - 1)])
                else:
                    q = lin_pow(t, e)
            p = np.convolve(p, q)
        return p

    def res_jac(self, w):
        kap = self.kap(w)
        A = [self.form(i, w) for i in range(4)]
        r = sum(k * a for k, a in zip(kap, A))
        J = np.zeros((self.d + 1, self.nvar), dtype=complex)
        for v in range(self.nvar - 3):
            for i in range(4):
                if any(kind == 'var' and key == v for kind, key, _ in self.fac[i]):
                    J[:, v] += kap[i] * self.form(i, w, skip=v)
        for i in range(1, 4):
            J[:, self.nvar - 4 + i] = A[i]
        return r, J

    def fun(self, x):
        w = x[:self.nvar] + 1j * x[self.nvar:]
        r, _ = self.res_jac(w)
        return np.concatenate([r.real, r.imag])

    def jac(self, x):
        w = x[:self.nvar] + 1j * x[self.nvar:]
        _, J = self.res_jac(w)
        return np.block([[J.real, -J.imag], [J.imag, J.real]])

    def points(self, w):
        """all distinct points involved (finite values; inf as None), with labels"""
        P = []
        for kind, val, _ in self.pts:
            if kind == 'inf':
                P.append(('S', None))
            elif kind == 'fix':
                P.append(('S', val))
        if self.lam:
            P.append(('L', w[self.nv]))
        for v in range(self.nv):
            P.append(('V', w[v]))
        return P


def chord(a, b):
    if a is None and b is None:
        return 0.0
    if a is None or b is None:
        x = b if a is None else a
        return 1 / math.sqrt(1 + abs(x) ** 2)
    return abs(a - b) / math.sqrt((1 + abs(a) ** 2) * (1 + abs(b) ** 2))


def analyse(sh, w):
    kap = sh.kap(w)
    A = np.array([sh.form(i, w) for i in range(4)])
    nrm = np.linalg.norm(A, axis=1)
    An = A / nrm[:, None]
    kn = kap * nrm
    kn = kn / np.linalg.norm(kn)
    P = sh.points(w)
    dmin = 1.0
    for i in range(len(P)):
        for j in range(i + 1, len(P)):
            if P[i][0] == 'S' and P[j][0] == 'S':
                continue
            dmin = min(dmin, chord(P[i][1], P[j][1]))
    s3 = min(np.linalg.svd(An[list(c)].T, compute_uv=False)[-1]
             for c in itertools.combinations(range(4), 3))
    return dict(kmin=float(np.min(np.abs(kn))), dmin=dmin, s3=float(s3), w=w, kap=kn)


def run(sh, starts, rng, tol=1e-10):
    hits = []
    m, n = 2 * (sh.d + 1), 2 * sh.nvar
    method = 'lm' if m >= n else 'trf'
    for _ in range(starts):
        x0 = rng.normal(size=n) * 1.5
        try:
            sol = least_squares(sh.fun, x0, jac=sh.jac, method=method, xtol=1e-14,
                                ftol=1e-14, gtol=1e-14, max_nfev=300)
        except Exception:
            continue
        w = sol.x[:sh.nvar] + 1j * sol.x[sh.nvar:]
        kap = sh.kap(w)
        scale = max(np.max(np.abs(k * sh.form(i, w))) for i, k in enumerate(kap))
        if not np.isfinite(scale) or scale == 0 or np.linalg.norm(sol.fun) / scale > tol:
            continue
        info = analyse(sh, w)
        if info['kmin'] < 1e-4 or info['dmin'] < 1e-4 or info['s3'] < 1e-6:
            continue
        hits.append(info)
    return hits


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    opts = dict(a[2:].split('=') if '=' in a else (a[2:], '1') for a in sys.argv[1:] if a.startswith('--'))
    fw, d = args[0], int(args[1])
    dimmin = int(opts.get('dimmin', -99))
    shp = shapes(fw, d, dimmin)
    if 'count' in opts:
        from collections import Counter
        print(fw, d, len(shp), sorted(Counter(dm for _, dm in shp).items()))
        if 'list' in opts:
            for k, (c, dm) in enumerate(shp):
                print(k, dm, c)
        sys.exit(0)
    starts, seed = int(args[2]), int(args[3])
    lo, hi = 0, len(shp)
    if len(args) > 4:
        lo, hi = map(int, args[4].split(':'))
    rng = np.random.default_rng(seed)
    print(f"framework {fw} degree {d}: {len(shp)} shapes (dim >= {dimmin}), running {lo}:{hi}",
          flush=True)
    for idx in range(lo, min(hi, len(shp))):
        c, dm = shp[idx]
        sh = Shape(fw, d, list(c))
        hits = run(sh, starts, rng)
        print(('HIT ' if hits else 'none'), idx, dm, c, len(hits), flush=True)
        for info in hits[:2]:
            print('   kmin=%.2e dmin=%.2e s3=%.2e' % (info['kmin'], info['dmin'], info['s3']))
            print('     w', np.round(info['w'], 8))
            print('     kappa', np.round(info['kap'], 8))
