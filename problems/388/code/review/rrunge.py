"""Reviewer: Runge cutoffs in the X variable (X = 2a+k-1) and in Pinter's a variable.
Cutoff = first integer strictly larger than every real root of Q, S, 2Q-1+S, 2Q-1-S."""
import sys
from fractions import Fraction
from math import lcm
import sympy as sp

def cutoff(Fpoly, var):
    n = Fpoly.degree(); m = n // 2
    F = [sp.Rational(c) for c in reversed(Fpoly.all_coeffs())]
    lead = F[n]
    r = sp.sqrt(lead)
    assert r.is_rational
    g = [sp.Rational(0)] * (m + 1); g[m] = r
    for d in range(m - 1, -1, -1):
        s = sum(g[i] * g[m + d - i] for i in range(d + 1, m) if d < m + d - i < m)
        g[d] = (F[m + d] - s) / (2 * r)
    D = 1
    for c in g:
        D = lcm(D, int(sp.fraction(c)[1]))
    Q = sp.Poly(sum(int(c * D) * var**e for e, c in enumerate(g)), var)
    S = sp.Poly(D * D * Fpoly.as_expr() - Q.as_expr()**2, var)
    best = None
    for p in (Q, S, 2 * Q - 1 + S, 2 * Q - 1 - S):
        rts = sp.Poly(p, var).real_roots()
        if rts:
            mx = max(rts)
            fl = sp.floor(mx) if not mx.is_Integer else mx
            best = max(best, int(fl)) if best is not None else int(fl)
    return D, S.degree(), best + 1

a, X = sp.symbols("a X")
for k in [int(t) for t in sys.argv[1:]]:
    m = k // 2
    Pa = sp.Poly(sp.prod([a + i for i in range(k)]) + 1, a)
    Da, dSa, a0 = cutoff(Pa, a)
    FX = sp.Poly(sp.prod([X**2 - (2 * i - 1)**2 for i in range(1, m + 1)]) + 2**k, X)
    DX, dSX, X0 = cutoff(FX, X)
    print(f"k={k}: a-variable D={Da} degS={dSa} a0={a0} | X-variable D={DX} degS={dSX} X0={X0} (X0-k+1)/2={(X0-k+1)/2}", flush=True)
