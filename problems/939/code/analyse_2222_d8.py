"""Polish the F2222 degree-8 hit {l_lam^3 L1^5, l_-1^3 L2^5, l_0^3 L3^5, l_inf^3 L4^5} and
identify its configuration (algebraic numbers via PARI algdep)."""
import mpmath as mp
import cypari2
from polish import polish

pari = cypari2.Pari()
forms = [((0, 0, 0, 3), (5,)), ((0, 0, 3, 0), (5,)), ((0, 3, 0, 0), (5,)), ((3, 0, 0, 0), (5,))]
w0 = [-0.5 + 0.21921059j, 0.25480941 - 0.18498559j, -1.25480941 - 0.18498559j,
      -0.5 + 0.03425215j, -0.5 - 0.95671484j, -0.5 + 0.18670757j, -0.5 - 0.18670757j,
      -1.92956737j]
res, w = polish('2222', 8, forms, w0, dps=80, iters=80)
print('relative residual after polish:', mp.nstr(res, 5))
names = ['t(lam-form)', 't(-1-form)', 't(0-form)', 't(inf-form)', 'lam', 'k2', 'k3', 'k4']
for n, x in zip(names, w):
    print('  %-12s %s' % (n, mp.nstr(x, 30)))
mp.mp.dps = 80


def cr(a, b, c, d):      # cross-ratio, None = infinity
    def df(x, y):
        return None if (x is None or y is None) else x - y
    num = [df(d, a), df(c, b)]
    den = [df(d, b), df(c, a)]
    N = mp.mpf(1)
    D = mp.mpf(1)
    for x in num:
        if x is not None:
            N *= x
    for x in den:
        if x is not None:
            D *= x
    return N / D


t = w[:4]
lam = w[4]
inv = {'lam (special 4th point)': lam,
       'CR(inf,0;-1,lam)': cr(None, 0, -1, lam),
       'CR(inf,0;t_inf,t_0)': cr(None, 0, t[3], t[2])}
for k, v in inv.items():
    for deg in (2, 4, 6, 8):
        re = pari.algdep(pari(str(mp.nstr(v.real, 70))), deg) if abs(v.imag) < mp.mpf(10)**-60 else None
        if re is not None:
            print('  ', k, 'real, algdep deg', deg, ':', re)
            break
    else:
        x = pari('x')
        z = pari(f"{mp.nstr(v.real, 70)} + {mp.nstr(v.imag, 70)}*I")
        print('  ', k, '=', mp.nstr(v, 25), ' algdep(8):', pari.algdep(z, 8))
