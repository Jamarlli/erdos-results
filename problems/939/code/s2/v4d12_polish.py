"""Polish and identify the real V4-symmetric F55 identity of degree 12:
  k1 (X^2 - cXY - Y^2)^6 + k2 (X^2 + cXY - Y^2)^6 + XY [k3 (X^2 - u Y^2)^5 + k4 (u X^2 - Y^2)^5] = 0
(u = w^2).  Unknowns c, u, k2, k3, k4 (k1 = 1); 13 coefficient equations; Gauss-Newton in mpmath.
"""
import mpmath as mp
import cypari2
pari = cypari2.Pari()
mp.mp.dps = 80


def pmul(a, b):
    r = [mp.mpf(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def ppow(a, e):
    r = [mp.mpf(1)]
    for _ in range(e):
        r = pmul(r, a)
    return r


def forms(c, u):
    A1 = ppow([1, -c, -1], 6)
    A2 = ppow([1, c, -1], 6)
    A3 = pmul([0, 1, 0], ppow([1, 0, -u], 5))
    A4 = pmul([0, 1, 0], ppow([u, 0, -1], 5))
    return A1, A2, A3, A4


def resid(v):
    c, u, k2, k3, k4 = v
    A1, A2, A3, A4 = forms(c, u)
    return [A1[i] + k2 * A2[i] + k3 * A3[i] + k4 * A4[i] for i in range(13)]


def newton(v):
    for it in range(100):
        r = resid(v)
        J = mp.matrix(13, 5)
        for j in range(5):
            h = mp.mpf(10) ** (-40)
            vp = list(v)
            vp[j] += h
            rp = resid(vp)
            for i in range(13):
                J[i, j] = (rp[i] - r[i]) / h
        R = mp.matrix(r)
        dv = mp.lu_solve(J.T * J, J.T * R)
        v = [v[j] - dv[j] for j in range(5)]
        if mp.norm(dv) < mp.mpf(10) ** (-70):
            break
    return v, mp.norm(mp.matrix(resid(v)))


z, w = mp.mpf('0.664945'), mp.mpf('1.430643')
v0 = [z - 1 / z, w ** 2, mp.mpf(-1), mp.mpf('-0.02357'), mp.mpf('0.02357')]
v, res = newton(v0)
print('residual', mp.nstr(res, 5))
names = ['c', 'u', 'k2', 'k3', 'k4']
for n, x in zip(names, v):
    print(n, mp.nstr(x, 40))
c, u = v[0], v[1]
for label, x in [('c', c), ('c^2', c ** 2), ('u', u), ('k3', v[3])]:
    p = pari.algdep(pari(mp.nstr(x, 75)), 8)
    print('algdep', label, ':', p, ' factor:', pari.factor(p)[0])
