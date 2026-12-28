# Runge data for P_k(x)+1 = square, k even.
# X = 2x+k-1, F(X) = prod_{j=1}^{m} (X^2-(2j-1)^2) + 2^k = 4^m (P_k(x)+1), m = k/2.
# Q = D*G in Z[X] (G = polynomial part of sqrt F), S = D^2 F - Q^2, deg S < m.
# Prints, for each k: D, deg S, exact Runge cutoff X0 (all X >= X0 have 0 < |S| < 2Q-1, Q > 0),
# and the cost of the split (brute force X < X1, j-enumeration above X1).
import sys, math
from fractions import Fraction
from math import lcm
import sympy as sp

Xs = sp.Symbol('X')

def runge(k):
    m = k // 2
    F = sp.Integer(1)
    for j in range(1, m + 1):
        F *= (Xs**2 - (2*j - 1)**2)
    F = sp.Poly(sp.expand(F + 2**k), Xs)
    c = F.all_coeffs()[::-1]  # low -> high
    G = [Fraction(0)] * (m + 1)
    G[m] = Fraction(1)
    for d in range(m - 1, -1, -1):
        s = sum(G[i] * G[m + d - i] for i in range(d + 1, m + 1) if 0 <= m + d - i <= m)
        G[d] = (Fraction(int(c[m + d])) - s) / 2
    D = lcm(*[g.denominator for g in G])
    Q = sp.Poly(sum(int(g * D) * Xs**i for i, g in enumerate(G)), Xs)
    S = sp.Poly(D**2 * F.as_expr() - Q.as_expr()**2, Xs)
    assert S.degree() < m
    return m, D, F, Q, S

import cypari2
pari = cypari2.Pari()
pari.set_real_precision(300)

def largest_real_root(p):
    if p.degree() <= 0:
        return -math.inf
    r = pari.polrootsreal(pari(str(p.as_expr()).replace('**', '^')), precision=2000)
    return max(int(pari.floor(t)) for t in r) if len(r) else -math.inf

def positive_from(p, a):
    # exact: p(a) > 0 and p has no real root in [a, +oo) (PARI polsturm = exact Sturm count)
    P = pari(str(p.as_expr()).replace('**', '^'))
    return p.eval(a) > 0 and int(pari.polsturm(P, [a, pari('+oo')])) == 0

def cutoff(Q, S):
    # X0 = 1 + floor(max real root of Q, S, 2Q-1-S, 2Q-1+S); beyond it signs are those of leading coeffs
    polys = [Q, S, 2*Q - 1 - S, 2*Q - 1 + S]
    r = max(largest_real_root(p) for p in polys)
    X0 = r + 1
    # exact check at X0: all four positive there (leading coeffs of 2Q-1+-S, Q positive; S nonzero)
    lc = S.LC()
    sS = S if lc > 0 else -S
    for p in (Q, 2*Q - 1 - S, 2*Q - 1 + S, sS):
        assert positive_from(p, X0)
    return X0

if __name__ == '__main__':
    ks = [int(a) for a in sys.argv[1:]] or list(range(6, 42, 2))
    for k in ks:
        m, D, F, Q, S = runge(k)
        X0 = cutoff(Q, S)
        e = S.degree()
        print(f"k={k} m={m} D={D} degS={e} X0={X0} (x0={(X0-k+1)//2}) log10X0={math.log10(X0):.2f}", flush=True)
