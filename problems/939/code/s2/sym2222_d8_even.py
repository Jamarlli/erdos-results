"""Even case of the C2 ansatz for F2222 d=8 shape l^3 M^5: check the candidate factors of the
eliminant of the first two invariant equations against the third one."""
import itertools
import mpmath as mp

mp.mp.dps = 50
factors = {
    'quad': [9, 17, 9],
    'deg10': [488520, 4312800, 13864506, 22945842, 21923188, 12618494, 4432295, 932389,
              109828, 6057, 81],
    'q2+5q+1': [1, 5, 1],
    '10q2+15q+3': [10, 15, 3],
}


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


def J(c):
    ks = sorted(c)
    return [c[ks[i]] * c[ks[i + 2]] / c[ks[i + 1]] ** 2 for i in range(len(ks) - 2)]


allr = []
for n, co in factors.items():
    for z in mp.polyroots(co, maxsteps=300, extraprec=300):
        allr.append((n, z))
for (n1, q) in allr:
    c = even(form(1, q))
    if min(abs(v) for v in c.values()) < 1e-20:
        print(n1, mp.nstr(q, 10), 'some even coefficient vanishes:',
              [mp.nstr(c[k], 5) for k in sorted(c)])
        continue
    Jq = J(c)
    best = None
    for (n2, s) in allr:
        if abs(s - q) < 1e-30:
            continue
        c2 = even(form(1, s))
        if min(abs(v) for v in c2.values()) < 1e-20:
            continue
        Js = J(c2)
        d = [abs(a - b) for a, b in zip(Jq, Js)]
        if best is None or sum(d) < best[0]:
            best = (sum(d), n2, s, d)
    print(n1, mp.nstr(q, 12), 'best partner', best[1], mp.nstr(best[2], 12),
          'J-diffs', [mp.nstr(x, 3) for x in best[3]])
