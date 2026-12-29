"""Analyse the candidate factors found by sym2222_d8.py (odd case).

For every root q of a candidate factor, find the partners s (other roots of the same or another
candidate factor) with J(q) = J(s); rebuild the configuration (points +-1, +-q, +-mu, +-mu*s),
verify the identity numerically, test degeneracy and compute the cross-ratios of the 8 points
(a rational model exists iff all cross-ratios are rational).
"""
import itertools
import mpmath as mp

mp.mp.dps = 50

factors = {
    'quartic': [5, 218, 534, 218, 5],
    'octic': [7, 290, -722, -94810, -210938, -94810, -722, 290, 7],
}


def polymul(a, b):
    r = [mp.mpc(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def form(p, q):
    # (x - p)^3 (x - q)^5 as list of coefficients of x^8..x^0 ; coefficient of Y^k is index k
    F = [mp.mpc(1)]
    for _ in range(3):
        F = polymul(F, [1, -p])
    for _ in range(5):
        F = polymul(F, [1, -q])
    return F   # F[k] = coeff of x^(8-k) = coeff of Y^k


def odd(F):
    return {k: F[k] for k in range(9) if k % 2 == 1}


def J(c):
    return (c[1] * c[5] / c[3] ** 2, c[3] * c[7] / c[5] ** 2)


def cr(a, b, c, d):
    return (a - c) * (b - d) / ((a - d) * (b - c))


roots = {}
for name, co in factors.items():
    roots[name] = mp.polyroots(co, maxsteps=200, extraprec=200)

allroots = [(n, z) for n in roots for z in roots[n]]
for (n1, q) in allroots:
    c1 = odd(form(1, q))
    J1 = J(c1)
    for (n2, s) in allroots:
        if abs(s - q) < mp.mpf(10) ** -30:
            continue
        c3 = odd(form(1, s))
        J3 = J(c3)
        if abs(J1[0] - J3[0]) + abs(J1[1] - J3[1]) > mp.mpf(10) ** -25:
            continue
        # find mu with c1_k ~ mu^k c3_k : (c1_3/c1_1)/(c3_3/c3_1) = mu^2
        mu2 = (c1[3] / c1[1]) / (c3[3] / c3[1])
        for mu in (mp.sqrt(mu2), -mp.sqrt(mu2)):
            # configuration: A3 has special point mu, free point mu*s
            r, ss = mu, mu * s
            c3b = odd(form(r, ss))
            kappa = -c1[1] / c3b[1]
            res = max(abs(c1[k] + kappa * c3b[k]) for k in c1)
            if res > mp.mpf(10) ** -30:
                continue
            pts = [mp.mpc(1), mp.mpc(-1), q, -q, r, -r, ss, -ss]
            dmin = min(abs(a - b) for a, b in itertools.combinations(pts, 2))
            # cross ratios relative to the frame (1, -1, q)
            crs = [cr(pts[0], pts[1], pts[2], z) for z in pts[3:]]
            print(f'{n1} q={mp.nstr(q, 12)}  {n2} s={mp.nstr(s, 12)}  mu={mp.nstr(mu, 12)}'
                  f'  res={mp.nstr(res, 3)} dmin={mp.nstr(dmin, 3)} kappa={mp.nstr(kappa, 10)}')
            for z, c in zip(pts[3:], crs):
                print('      CR(1,-1;q,%s) = %s' % (mp.nstr(z, 8), mp.nstr(c, 20)))
