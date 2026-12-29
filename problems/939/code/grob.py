"""Exact (Groebner) decision of whether a shape admits a nondegenerate identity over C.

Unknowns: affine positions t_v of the var points (and lam), k2, k3, k4 (k1 = 1).
2-point framework: the torus t -> mu t is fixed by t_0 = 1.
Nondegeneracy (Rabinowitsch variable s):  all k_i != 0, every var point != 0, -1 (if
-1 is special) and != lam, lam != 0, -1, and var points of the same form pairwise distinct.
Var points of *different* forms may coincide (shared roots allowed).
Groebner basis {1}  <=>  no nondegenerate identity of that shape exists over C.

usage: python grob.py FW d [lo:hi]      (shapes from orbi_search.shapes)
"""
import sys, time
import sympy as sp
from orbi_search import FW, shapes


def system(fw, d, forms):
    pts = FW[fw]
    X, Y = sp.symbols('X Y')
    nv = sum(len(ex) for _, ex in forms)
    T = list(sp.symbols(f't0:{nv}'))
    lam = sp.Symbol('lam') if any(p[0] == 'lam' for p in pts) else None
    K = [sp.Integer(1)] + list(sp.symbols('k2:5'))
    subs = {}
    if fw == '55':
        subs[T[0]] = sp.Integer(1)
    A = []
    nondeg = list(K[1:])
    pos = 0
    for sp_, ex in forms:
        f = sp.Integer(1)
        for (kind, val, _), e in zip(pts, sp_):
            if e:
                if kind == 'inf':
                    f *= Y**e
                elif kind == 'fix':
                    f *= (X - sp.Rational(int(val)) * Y)**e
                else:
                    f *= (X - lam * Y)**e
        mine = []
        for e in ex:
            f *= (X - T[pos] * Y)**e
            mine.append(T[pos])
            pos += 1
        for i in range(len(mine)):
            for j in range(i + 1, len(mine)):
                nondeg.append(mine[i] - mine[j])
        A.append(f)
    for t in T:
        nondeg.append(t)
        if any(p[0] == 'fix' and p[1] == -1.0 for p in pts):
            nondeg.append(t + 1)
        if lam is not None:
            nondeg.append(t - lam)
    if lam is not None:
        nondeg += [lam, lam + 1]
    expr = sp.expand(sum(k * a for k, a in zip(K, A)).subs(subs))
    eqs = sp.Poly(expr, X, Y).coeffs()
    s = sp.Symbol('s')
    nd = sp.prod([x.subs(subs) for x in nondeg])
    eqs = [e for e in eqs if e != 0] + [sp.expand(s * nd - 1)]
    gens = [t for t in T if t not in subs] + ([lam] if lam is not None else []) + K[1:] + [s]
    return eqs, gens


def decide(fw, d, forms, timeout=None):
    eqs, gens = system(fw, d, forms)
    G = sp.groebner(eqs, *gens, order='grevlex')
    return G


if __name__ == '__main__':
    fw, d = sys.argv[1], int(sys.argv[2])
    shp = shapes(fw, d)
    lo, hi = 0, len(shp)
    if len(sys.argv) > 3:
        lo, hi = map(int, sys.argv[3].split(':'))
    print(f"framework {fw} degree {d}: {len(shp)} shapes, groebner {lo}:{hi}", flush=True)
    for idx in range(lo, min(hi, len(shp))):
        c, dm = shp[idx]
        t0 = time.time()
        G = decide(fw, d, list(c))
        empty = (len(G.exprs) == 1 and G.exprs[0] == 1)
        print(('EMPTY ' if empty else 'SOLNS '), idx, dm, c, '%.1fs' % (time.time() - t0), flush=True)
        if not empty:
            for g in G.exprs[:12]:
                print('     ', sp.factor(g))
