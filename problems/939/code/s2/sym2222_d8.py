"""Exact solution of the C2-symmetric ansatz for the F2222 degree-8 shape
    A_i = l_i^3 M_i^5   (each term: one special point to order 3, one free point to order 5)
with an involution tau: t -> -t swapping A1 <-> A2 and A3 <-> A4.

A1 = (X - pY)^3 (X - qY)^5,  A2 = A1(-X, Y),  A3 = (X - rY)^3 (X - sY)^5,  A4 = A3(-X, Y).
Identity  (A1 -+ A2) + kappa (A3 -+ A4) = 0  <=>  odd (even) parts of A1, A3 proportional.

The torus t -> mu t and scaling act on the coefficient vector (c_k) (k = Y-degree) by
c_k -> lam mu^k c_k.  Torus invariants (odd case, k = 1,3,5,7): J1 = c1 c5 / c3^2,
J2 = c3 c7 / c5^2.  Normalising p = r = 1, a solution is a pair q != s with
J(q) = J(s): a node of the plane curve q -> (J1(q), J2(q)).
Even case (k = 0,2,4,6,8): three invariants c0 c4/c2^2, c2 c6/c4^2, c4 c8/c6^2.
"""
import sys
import cypari2
pari = cypari2.Pari()
pari.allocatemem(200 * 10**6)

parity = sys.argv[1] if len(sys.argv) > 1 else 'odd'


def ycoeffs(F, par):
    # F(x) = A(x, 1); coefficient of Y^k is coefficient of x^(8-k)
    out = {}
    for k in range(0, 9):
        if (k % 2 == 1) == (par == 'odd'):
            out[k] = pari.polcoef(F, 8 - k, 'x')
    return out


def invariants(c):
    ks = sorted(c)
    J = []
    for i in range(len(ks) - 2):
        a, b, d = ks[i], ks[i + 1], ks[i + 2]
        J.append((c[a] * c[d], c[b] ** 2))   # numerator, denominator
    return J


def build(var):
    F = (pari('x') - 1) ** 3 * (pari('x') - pari(var)) ** 5
    return invariants(ycoeffs(F, parity))


Jq = build('q')
Js = build('s')
eqs = []
for (nq, dq), (ns, ds) in zip(Jq, Js):
    E = nq * ds - ns * dq
    E = pari.simplify(E / (pari('q') - pari('s')))
    E = pari.numerator(pari.simplify(E))
    eqs.append(E)
    print('eq degrees (q,s):', pari.poldegree(E, 'q'), pari.poldegree(E, 's'))

R = pari.polresultant(eqs[0], eqs[1], 's')
print('eliminant degree in q:', pari.poldegree(R, 'q'))
if R == 0:
    print('eliminant vanishes identically: common component')
    g = pari.gcd(eqs[0], eqs[1])
    print('gcd:', g)
    sys.exit(0)
fa = pari.factor(R)
for i in range(len(fa[0])):
    f = fa[0][i]
    print('   factor deg', pari.poldegree(f, 'q'), 'mult', fa[1][i], ':', str(f)[:200])
