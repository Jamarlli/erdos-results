"""Faster numerical search for 4-term identities  sum_i kappa_i T_i = 0  of binary forms of
degree d over C, where  T_i = X^a Y^b prod_j (X - t_j Y)^{e_j},  e_j >= 5  (free points X=0, Y=0).

Affine roots t_j (complex), kappa_1 = 1 fixed.  Analytic (holomorphic) Jacobian, real LM.
A converged point is kept if the residual is ~0 and it is nondegenerate.

usage: python fast_search.py d starts seed [shape-index-range a:b]
"""
import sys, math, itertools
import numpy as np
from scipy.optimize import least_squares

def lin_pow(t, e):
    i = np.arange(e + 1)
    return np.array([math.comb(e, k) for k in range(e + 1)], dtype=complex) * (-t) ** i

class Shape:
    def __init__(self, terms, d):
        self.terms = terms; self.d = d
        self.nroots = [len(t[2]) for t in terms]
        self.nr = sum(self.nroots)
        self.nvar = self.nr + 3  # roots + kappa_2..4

    def split(self, w):
        roots = []; pos = 0
        for n in self.nroots:
            roots.append(w[pos:pos + n]); pos += n
        kap = np.concatenate([[1.0 + 0j], w[pos:pos + 3]])
        return roots, kap

    def term(self, i, roots_i, skip=None):
        a, b, exps = self.terms[i]
        p = np.array([1.0 + 0j])
        for j, (t, e) in enumerate(zip(roots_i, exps)):
            if j == skip:
                # derivative factor: d/dt (X - tY)^e = -e Y (X - tY)^{e-1}
                q = -e * np.concatenate([[0j], lin_pow(t, e - 1)])
            else:
                q = lin_pow(t, e)
            p = np.convolve(p, q)
        v = np.zeros(self.d + 1, dtype=complex)
        v[b:b + len(p)] = p
        return v

    def res_jac(self, w):
        roots, kap = self.split(w)
        d = self.d
        T = [self.term(i, roots[i]) for i in range(4)]
        r = sum(k * t for k, t in zip(kap, T))
        J = np.zeros((d + 1, self.nvar), dtype=complex)
        col = 0
        for i in range(4):
            for j in range(self.nroots[i]):
                J[:, col] = kap[i] * self.term(i, roots[i], skip=j); col += 1
        for i in range(1, 4):
            J[:, col] = T[i]; col += 1
        return r, J

    def fun(self, x):
        w = x[:self.nvar] + 1j * x[self.nvar:]
        r, _ = self.res_jac(w)
        return np.concatenate([r.real, r.imag])

    def jac(self, x):
        w = x[:self.nvar] + 1j * x[self.nvar:]
        _, J = self.res_jac(w)
        return np.block([[J.real, -J.imag], [J.imag, J.real]])

def analyse(sh, w):
    roots, kap = sh.split(w)
    T = np.array([sh.term(i, roots[i]) for i in range(4)])
    nrm = np.linalg.norm(T, axis=1)
    Tn = T / nrm[:, None]
    kn = kap * nrm; kn = kn / np.linalg.norm(kn)
    allr = np.concatenate([r for r in roots]) if sh.nr else np.array([])
    # chordal distance to 0, inf and between roots
    def ch(a, b):
        if b is None:
            return 1 / math.sqrt(1 + abs(a) ** 2)
        return abs(a - b) / math.sqrt((1 + abs(a) ** 2) * (1 + abs(b) ** 2))
    dfree = min([min(ch(a, 0), ch(a, None)) for a in allr] + [1])
    dpair = min([ch(allr[i], allr[j]) for i in range(len(allr)) for j in range(i + 1, len(allr))] + [1])
    s3 = min(np.linalg.svd(Tn[list(c)].T, compute_uv=False)[-1] for c in itertools.combinations(range(4), 3))
    return dict(kmin=float(np.min(np.abs(kn))), dfree=dfree, dpair=dpair, s3=float(s3), roots=roots, kap=kn)

def run(sh, starts, rng, tol=1e-10):
    hits = []
    for _ in range(starts):
        x0 = np.concatenate([rng.normal(size=sh.nvar) * 1.5, rng.normal(size=sh.nvar) * 1.5])
        try:
            sol = least_squares(sh.fun, x0, jac=sh.jac, method='lm', xtol=1e-14, ftol=1e-14,
                                gtol=1e-14, max_nfev=300)
        except Exception:
            continue
        w = sol.x[:sh.nvar] + 1j * sol.x[sh.nvar:]
        roots, kap = sh.split(w)
        T = np.array([sh.term(i, roots[i]) for i in range(4)])
        scale = max(np.max(np.abs(k * t)) for k, t in zip(kap, T))
        if scale == 0 or np.linalg.norm(sol.fun) / scale > tol:
            continue
        info = analyse(sh, w)
        if info['kmin'] < 1e-4 or info['dfree'] < 1e-4 or info['dpair'] < 1e-4 or info['s3'] < 1e-6:
            continue
        hits.append(info)
    return hits

if __name__ == '__main__':
    sys.path.insert(0, '.')
    from freept_search import shapes_for_degree
    d = int(sys.argv[1]); starts = int(sys.argv[2]); seed = int(sys.argv[3])
    shapes = shapes_for_degree(d)
    lo, hi = 0, len(shapes)
    if len(sys.argv) > 4:
        lo, hi = map(int, sys.argv[4].split(':'))
    rng = np.random.default_rng(seed)
    print(f"degree {d}: {len(shapes)} shapes, running {lo}:{hi}", flush=True)
    for idx in range(lo, min(hi, len(shapes))):
        sh = Shape(shapes[idx], d)
        hits = run(sh, starts, rng)
        print(('HIT ' if hits else 'none'), idx, shapes[idx], len(hits), flush=True)
        for info in hits[:2]:
            print('   kmin=%.2e dfree=%.2e dpair=%.2e s3=%.2e' % (info['kmin'], info['dfree'], info['dpair'], info['s3']))
            for r in info['roots']:
                print('     roots', np.round(r, 8))
            print('     kappa', np.round(info['kap'], 8))
