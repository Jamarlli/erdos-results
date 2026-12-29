"""High-precision Gauss-Newton polish of a numerical hit (decides genuine vs spurious).

A genuine solution of an (overdetermined) identity system converges quadratically to a
residual ~ 10^-(dps-5); a spurious near-degenerate point stalls.  Works on orbi_search
shapes; for the 2-point framework it first rescales t -> mu t (torus) so that max|t| = 1.

usage (from python): polish(fw, d, forms, w0, dps=60) -> (relative residual, w)
"""
import mpmath as mp
from orbi_search import FW


def lin_pow(t, e):
    return [mp.binomial(e, k) * (-t) ** k for k in range(e + 1)]


def conv(p, q):
    r = [mp.mpc(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def factors(fw, forms):
    pts = FW[fw]
    nv = sum(len(ex) for _, ex in forms)
    fac = []
    pos = 0
    for sp, ex in forms:
        fl = []
        for (kind, val, _), e in zip(pts, sp):
            if e:
                fl.append(('inf', None, e) if kind == 'inf' else
                          ('fix', val, e) if kind == 'fix' else ('var', nv, e))
        for e in ex:
            fl.append(('var', pos, e))
            pos += 1
        fac.append(fl)
    nlam = sum(1 for p in pts if p[0] == 'lam')
    return fac, nv + nlam


def form(fl, w, skip=None):
    p = [mp.mpc(1)]
    for kind, key, e in fl:
        if kind == 'inf':
            q = [mp.mpc(0)] * e + [mp.mpc(1)]
        else:
            t = mp.mpf(key) if kind == 'fix' else w[key]
            if kind == 'var' and key == skip:
                q = [mp.mpc(0)] + [-e * x for x in lin_pow(t, e - 1)]
            else:
                q = lin_pow(t, e)
        p = conv(p, q)
    return p


def polish(fw, d, forms, w0, dps=60, iters=60):
    mp.mp.dps = dps
    fac, npos = factors(fw, forms)
    w = [mp.mpc(complex(x)) for x in w0]
    if fw == '55':
        # torus: t -> mu t, kappa_i -> kappa_i mu^{b_i}, b_i = exponent of Y (point 'inf')
        mu = 1 / max(abs(w[k]) for k in range(npos))
        for k in range(npos):
            w[k] *= mu
        b = [sp[0] for sp, _ in forms]
        for i in range(1, 4):
            w[npos + i - 1] *= mu ** (b[i] - b[0])
    n = len(w)
    for _ in range(iters):
        kap = [mp.mpc(1)] + w[npos:]
        A = [form(fac[i], w) for i in range(4)]
        r = [sum(kap[i] * A[i][k] for i in range(4)) for k in range(d + 1)]
        J = mp.matrix(d + 1, n)
        for v in range(npos):
            for i in range(4):
                if any(kd == 'var' and ky == v for kd, ky, _ in fac[i]):
                    dA = form(fac[i], w, skip=v)
                    for k in range(d + 1):
                        J[k, v] += kap[i] * dA[k]
        for i in range(1, 4):
            for k in range(d + 1):
                J[k, npos + i - 1] = A[i][k]
        JH = J.H
        try:
            delta = mp.lu_solve(JH * J, -(JH * mp.matrix(r)))
        except ZeroDivisionError:
            break
        w = [w[k] + delta[k] for k in range(n)]
    kap = [mp.mpc(1)] + w[npos:]
    A = [form(fac[i], w) for i in range(4)]
    r = [sum(kap[i] * A[i][k] for i in range(4)) for k in range(d + 1)]
    scale = max(abs(kap[i] * c) for i in range(4) for c in A[i])
    return mp.norm(mp.matrix(r)) / scale, w


if __name__ == '__main__':
    # python polish.py FW d starts seed "<forms literal>"  -- rerun LM and polish every hit
    import sys, ast
    import numpy as np
    from orbi_search import Shape, run
    fw, d, starts, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    forms = ast.literal_eval(sys.argv[5])
    sh = Shape(fw, d, forms)
    hits = run(sh, starts, np.random.default_rng(seed))
    print(len(hits), 'LM hits')
    for h in hits:
        res, w = polish(fw, d, forms, h['w'])
        print('  LM kmin=%.1e dmin=%.1e s3=%.1e  -> polished rel. residual %s' %
              (h['kmin'], h['dmin'], h['s3'], mp.nstr(res, 5)))
        print('     w =', [mp.nstr(x, 12) for x in w])
