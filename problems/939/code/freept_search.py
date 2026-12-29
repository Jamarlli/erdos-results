"""Numerical search for 4-term identities  k1 f1 + k2 f2 + k3 f3 + k4 f4 = 0  among binary
forms of degree d over C, where each term is

    f = X^a * Y^b * prod_j (alpha_j X - beta_j Y)^{e_j},   e_j >= 5,

i.e. 5-full away from the two "free" points X=0, Y=0 (which a substitution X=U^5, Y=V^5,
or a norm-form substitution for a conjugate pair, makes 5-full).

Shape = list of 4 terms (a, b, (e_1,...,e_k)).  Unknowns: the (alpha_j, beta_j) (kept on the
unit sphere of C^2 by a penalty) and the kappas (unit norm).  Residual = coefficient vector.
Many random starts with scipy least_squares (LM-like TRF); a converged point is reported only
if it is nondegenerate (no kappa ~ 0, roots far from free points and from each other,
no three forms nearly dependent).

usage: python freept_search.py d starts [seed] [maxshapes]
"""
import sys, itertools, math
import numpy as np
from scipy.optimize import least_squares

def binom_poly(alpha, beta, e):
    # coefficients of (alpha X - beta Y)^e in basis X^{e-i} Y^i, i = 0..e
    i = np.arange(e + 1)
    c = np.array([math.comb(e, k) for k in range(e + 1)], dtype=complex)
    return c * alpha ** (e - i) * (-beta) ** i

def term_coeffs(a, b, roots, exps, d):
    # vector of length d+1 : coefficient of X^{d-i} Y^i
    p = np.array([1.0 + 0j])
    for (al, be), e in zip(roots, exps):
        p = np.convolve(p, binom_poly(al, be, e))
    v = np.zeros(d + 1, dtype=complex)
    # multiply by X^a Y^b : shifts index by b (Y power)
    v[b:b + len(p)] = p
    return v

def unpack(z, shape):
    n = len(z) // 2
    w = z[:n] + 1j * z[n:]
    pos = 0
    roots = []
    for (a, b, exps) in shape:
        r = []
        for _ in exps:
            r.append((w[pos], w[pos + 1]))
            pos += 2
        roots.append(r)
    kap = w[pos:pos + 4]
    return roots, kap

def residual(z, shape, d):
    roots, kap = unpack(z, shape)
    tot = np.zeros(d + 1, dtype=complex)
    pens = []
    for (a, b, exps), r, k in zip(shape, roots, kap):
        tot += k * term_coeffs(a, b, r, exps, d)
        for (al, be) in r:
            pens.append(abs(al) ** 2 + abs(be) ** 2 - 1.0)
    pens.append(np.sum(np.abs(kap) ** 2) - 1.0)
    res = np.concatenate([tot.real, tot.imag, np.array(pens)])
    return res

def chordal(p, q):
    (a1, b1), (a2, b2) = p, q
    num = abs(a1 * b2 - a2 * b1)
    den = math.sqrt((abs(a1) ** 2 + abs(b1) ** 2) * (abs(a2) ** 2 + abs(b2) ** 2))
    return num / den

def analyse(z, shape, d):
    roots, kap = unpack(z, shape)
    F = np.array([term_coeffs(a, b, r, exps, d) for (a, b, exps), r in zip(shape, roots)])
    norms = np.linalg.norm(F, axis=1)
    Fn = F / norms[:, None]
    s = np.linalg.svd(Fn.T, compute_uv=False)
    # kappa in normalized basis
    kn = np.array(kap) * norms
    kn = kn / np.linalg.norm(kn)
    # min distance of roots to free points and among themselves
    allr = [rt for r in roots for rt in r]
    dfree = min([min(chordal(rt, (1, 0)), chordal(rt, (0, 1))) for rt in allr] + [1.0])
    dpair = 1.0
    for i in range(len(allr)):
        for j in range(i + 1, len(allr)):
            dpair = min(dpair, chordal(allr[i], allr[j]))
    # three-term dependence: smallest singular value among triples
    s3 = min(np.linalg.svd(Fn[list(c)].T, compute_uv=False)[-1]
             for c in itertools.combinations(range(4), 3))
    return dict(sig4=s[-1], sig3=s3, kmin=np.min(np.abs(kn)), dfree=dfree, dpair=dpair,
                roots=roots, kap=kn)

def shapes_for_degree(d, maxroots=None):
    # enumerate term types (a, b, exps) of degree d with exps nonincreasing, e >= 5
    def exps_lists(total, maxe):
        # partitions of total into parts >= 5 (nonincreasing)
        if total == 0:
            yield ()
            return
        for e in range(min(total, maxe), 4, -1):
            for rest in exps_lists(total - e, e):
                yield (e,) + rest
    types = []
    for free in range(0, d + 1):
        for ex in exps_lists(d - free, d - free):
            if len(ex) == 0 and free != d:
                continue
            for a in range(free + 1):
                types.append((a, free - a, ex))
    types = sorted(set(types))
    out = []
    for combo in itertools.combinations_with_replacement(types, 4):
        na = sum(1 for t in combo if t[0] > 0)
        nb = sum(1 for t in combo if t[1] > 0)
        if na > 2 or nb > 2:
            continue
        nmono = sum(1 for t in combo if len(t[2]) == 0)
        monos = [t for t in combo if len(t[2]) == 0]
        if len(set(monos)) < len(monos):
            continue
        if nmono >= 3:
            continue
        # truncated SMT (Cartan, N=2, q=4): d <= sum N^(2) - 6
        N2 = sum(2 * len(t[2]) + min(t[0], 2) + min(t[1], 2) for t in combo)
        if d > N2 - 6:
            continue
        if na + nb == 0:
            continue  # no free point used: Plasma's setting (searched d=10, 15)
        out.append(list(combo))
    return out

def search(shape, d, starts, rng):
    nr = sum(len(t[2]) for t in shape)
    nvar = 2 * nr + 4
    hits = []
    for _ in range(starts):
        z0 = rng.normal(size=2 * nvar)
        try:
            sol = least_squares(residual, z0, args=(shape, d), method='lm',
                                xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        except Exception:
            continue
        r = np.linalg.norm(sol.fun)
        if r > 1e-9:
            continue
        info = analyse(sol.x, shape, d)
        if info['kmin'] < 1e-3 or info['dfree'] < 1e-3 or info['dpair'] < 1e-3 or info['sig3'] < 1e-5:
            continue
        hits.append((r, info))
    return hits

if __name__ == '__main__':
    d = int(sys.argv[1]); starts = int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    maxshapes = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
    rng = np.random.default_rng(seed)
    shapes = shapes_for_degree(d)
    print(f"degree {d}: {len(shapes)} shapes", flush=True)
    for sh in shapes[:maxshapes]:
        hits = search(sh, d, starts, rng)
        tag = 'HIT' if hits else 'none'
        print(tag, sh, len(hits), flush=True)
        for r, info in hits[:3]:
            print('   res=%.2e sig3=%.2e kmin=%.2e dfree=%.2e dpair=%.2e' % (
                r, info['sig3'], info['kmin'], info['dfree'], info['dpair']))
            for rt in info['roots']:
                print('     roots', [complex(be / al) if abs(al) > 1e-12 else 'inf' for al, be in rt])
            print('     kappa', np.round(info['kap'], 6))
