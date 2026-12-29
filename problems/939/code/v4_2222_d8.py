"""Exact V4-symmetric solutions of the F2222 degree-8 shape  {l_p^3 L_p^5 : p special}.

Special points {a, -a, 1/a, -1/a}, var points {t, -t, 1/t, -1/t} (V4 = <z->-z, z->1/z>).
A1 = (X-aY)^3 (X-tY)^5,  A2 = A1(X,-Y),  A3 = A1(Y,X),  A4 = A1(Y,-X).
R = A1 + e A2 + d A3 + e d A4 (characters e, d = +-1); R(X,-Y) = e R, R(Y,X) = d R, so
only 2 or 3 coefficients are independent: a square (or overdetermined) system in (a, t).
"""
import itertools
import sympy as sp

X, Y, a, t = sp.symbols('X Y a t')
A1 = (X - a*Y)**3 * (X - t*Y)**5
A2 = A1.subs(Y, -Y)
A3 = A1.subs({X: Y, Y: X}, simultaneous=True)
A4 = A1.subs({X: Y, Y: -X}, simultaneous=True)
bad = sp.expand(a * t * (a**4 - 1) * (t**4 - 1) * (t - a) * (t + a) * (a*t - 1) * (a*t + 1))
allsols = []
for e, d in itertools.product((1, -1), repeat=2):
    R = sp.Poly(sp.expand(A1 + e*A2 + d*A3 + e*d*A4), X, Y)
    eqs = []
    for k in range(9):
        c = R.coeff_monomial(X**(8 - k) * Y**k)
        if c != 0:
            eqs.append(sp.factor(c))
    # drop trivial factors (powers of a, t) and keep the distinct equations
    eqs = list({sp.factor(sp.cancel(q / sp.gcd(q, bad**4))) for q in eqs})
    G = sp.groebner([sp.numer(sp.together(q)) for q in eqs] + [sp.Symbol('s') * bad - 1],
                    sp.Symbol('s'), t, a, order='lex')
    polys_a = [g for g in G.exprs if g.free_symbols <= {a}]
    print(f"e={e:+d} d={d:+d}: {len(eqs)} equations; univariate in a:",
          [sp.factor(g) for g in polys_a])
    if G.exprs == [1]:
        continue
    for g in polys_a:
        for fac, _ in sp.factor_list(g)[1]:
            allsols.append((e, d, fac))
print("candidate factors in a:", allsols)
