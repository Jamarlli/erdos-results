"""Exact elimination for small shapes: kappa eliminated through the 4x4 minors.

sum k_i A_i = 0 with all k_i != 0 and no 3-term relation  <=>  the (d+1) x 4 coefficient
matrix M(t) has rank 3 and every 3 columns are independent.  We compute a lex Groebner basis
of the ideal of 4x4 minors in the t-variables (2-point framework: t_0 = 1 by the torus),
solve it (all complex solutions, finite case), and test every solution for nondegeneracy:
var points distinct from 0, -1 (if special), each other within a form; every triple of
columns of M of rank 3.  Exact radicals are used where sympy can, else 60-digit numerics
on the exact Groebner basis.

usage: python exact_minors.py FW d idx        (idx into orbi_search.shapes(FW, d))
"""
import sys, itertools
import sympy as sp
import mpmath as mp
from orbi_search import FW, shapes


def matrix(fw, d, forms):
    pts = FW[fw]
    X, Y = sp.symbols('X Y')
    nv = sum(len(ex) for _, ex in forms)
    T = list(sp.symbols(f't0:{nv}'))
    lam = sp.Symbol('lam') if any(p[0] == 'lam' for p in pts) else None
    subs = {T[0]: sp.Integer(1)} if fw == '55' else {}
    cols, owner = [], []
    pos = 0
    for i, (spx, ex) in enumerate(forms):
        f = sp.Integer(1)
        for (kind, val, _), e in zip(pts, spx):
            if e:
                f *= Y**e if kind == 'inf' else (X - sp.Integer(int(val)) * Y)**e if kind == 'fix' else (X - lam * Y)**e
        for e in ex:
            f *= (X - T[pos] * Y)**e
            owner.append(i)
            pos += 1
        f = sp.expand(f.subs(subs))
        cols.append([f.coeff(X, d - k).coeff(Y, k) for k in range(d + 1)])
    M = sp.Matrix(d + 1, 4, lambda r, c: cols[c][r])
    gens = [t for t in T if t not in subs] + ([lam] if lam is not None else [])
    return M, gens, T, owner, subs, lam


def run(fw, d, forms):
    M, gens, T, owner, subs, lam = matrix(fw, d, forms)
    minors = []
    for rows in itertools.combinations(range(d + 1), 4):
        m = sp.expand(M.extract(list(rows), [0, 1, 2, 3]).det())
        if m != 0:
            minors.append(m)
    G = sp.groebner(minors, *gens, order='lex')
    if G.exprs == [1]:
        return 'EMPTY', []
    sols = sp.solve(G.exprs, gens, dict=True)
    good = []
    for s in sols:
        vals = {g: s.get(g, g) for g in gens}
        free = set().union(*[sp.sympify(v).free_symbols for v in vals.values()])
        tag = ''
        if free:   # component of positive dimension: test a random (generic) point of it
            import random
            rnd = {f: sp.Rational(random.randint(-997, 997), random.randint(1, 997)) for f in free}
            vals = {g: sp.sympify(v).subs(rnd) for g, v in vals.items()}
            tag = 'POSDIM-'
        tv = [sp.N(T[k].subs(subs).subs(vals), 60) for k in range(len(T))]
        bad = False
        tol = sp.Float(10) ** -40
        for k, t in enumerate(tv):
            if abs(t) < tol or (any(p[0] == 'fix' and p[1] == -1.0 for p in FW[fw]) and abs(t + 1) < tol):
                bad = True
            for j in range(k):
                if owner[j] == owner[k] and abs(tv[j] - t) < tol:
                    bad = True
        # joint coprimality: no point (var root) common to 3 or more forms
        for k, t in enumerate(tv):
            if len({owner[j] for j in range(len(tv)) if abs(tv[j] - t) < tol}) >= 3:
                bad = True
        mp.mp.dps = 60
        Mn = mp.matrix([[mp.mpmathify(sp.N(M[r, c].subs(vals), 60)) for c in range(4)]
                        for r in range(M.rows)])
        for c in itertools.combinations(range(4), 3):
            sub = mp.matrix([[Mn[r, j] for j in c] for r in range(M.rows)])
            sv = mp.svd_c(sub, compute_uv=False)
            if min(abs(x) for x in sv) < mp.mpf(10) ** -40:
                bad = True
        good.append((tag + ('degenerate' if bad else 'NONDEGENERATE'), s))
    return 'SOLUTIONS', good


if __name__ == '__main__':
    fw, d, idx = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    c, dm = shapes(fw, d)[idx]
    status, sols = run(fw, d, list(c))
    print(fw, d, idx, dm, c, status)
    for tag, s in sols:
        print('   ', tag, s)
