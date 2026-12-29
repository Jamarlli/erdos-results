"""The even-case solution q = (-17 + sqrt(-35))/18, s = conj(q) = 1/q: rebuild the configuration,
verify the identity, compute cross-ratios and recognise them (algdep)."""
import itertools
import mpmath as mp
import cypari2
pari = cypari2.Pari()

mp.mp.dps = 60


def polymul(a, b):
    r = [mp.mpc(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def form(p, q):
    F = [mp.mpc(1)]
    for _ in range(3):
        F = polymul(F, [1, -p])
    for _ in range(5):
        F = polymul(F, [1, -q])
    return F


def even(F):
    return {k: F[k] for k in range(9) if k % 2 == 0}


def cr(a, b, c, d):
    return (a - c) * (b - d) / ((a - d) * (b - c))


q = (-17 + mp.sqrt(-35)) / 18
s = 1 / q
c1 = even(form(1, q))
c3 = even(form(1, s))
mu2 = (c1[2] / c1[0]) / (c3[2] / c3[0])
print('mu^2 =', mu2)
for mu in (mp.sqrt(mu2), -mp.sqrt(mu2)):
    c3b = even(form(mu, mu * s))
    kappa = -c1[0] / c3b[0]
    res = max(abs(c1[k] + kappa * c3b[k]) for k in c1)
    print('mu', mu, 'kappa', kappa, 'res', mp.nstr(res, 3))
    if res > 1e-40:
        continue
    pts = [mp.mpc(1), mp.mpc(-1), q, -q, mu, -mu, mu * s, -mu * s]
    names = ['p1', 'p2', 'q1', 'q2', 'p3', 'p4', 'q3', 'q4']
    print('dmin', min(abs(a - b) for a, b in itertools.combinations(pts, 2)))
    for i in range(3, 8):
        c = cr(pts[0], pts[1], pts[2], pts[i])
        rec = pari.algdep(pari(str(mp.nstr(c.real, 55))) + pari('I') * pari(str(mp.nstr(c.imag, 55))), 4)
        print('  CR(p1,p2;q1,%s) = %s   algdep: %s' % (names[i], mp.nstr(c, 25), rec))
