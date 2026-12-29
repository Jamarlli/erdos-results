"""Genus-1 curves without orbifold points for Erdos #939 at r = 5.

E_b : y^2 + (1-b)xy - b y = x^3 - b x^2   (Tate normal form, P = (0,0) of order 5).
For k = 1..4 let f_k in L(5O) = <1, x, y, x^2, xy> have divisor 5(kP) - 5(O).
[-1] swaps kP <-> -kP, so f_4 ~ f_1 o [-1], f_3 ~ f_2 o [-1].
Odd parts: o_k = (c2_k + c4_k x) w / 2 with w = 2y + (1-b)x - b.
If o_1 || o_2 there is a 4-term relation  (f1 - f1o[-1]) = c (f2 - f2o[-1]),
i.e. a degree-5 map E -> {x1+x2+x3 = x4} meeting each line in one point to order 5.
This script computes the condition polynomial in b.
"""
import sympy as sp

b, x, t = sp.symbols('b x t')
y = sp.Symbol('y')
F = y**2 + (1 - b)*x*y - b*y - x**3 + b*x**2
pts = {1: (0, 0), 2: (b, b**2), 3: (b, 0), 4: (0, b)}
for k, (xk, yk) in pts.items():
    assert sp.simplify(F.subs({x: xk, y: yk})) == 0, k

N = 6


def local_y(xk, yk):
    """power series y(t), x = xk + t, to order t^N"""
    ys = yk
    for _ in range(N + 1):
        # Newton step on F(xk+t, y) = 0
        Fv = F.subs({x: xk + t, y: ys})
        Fy = sp.diff(F, y).subs({x: xk + t, y: ys})
        ys = sp.series(ys - Fv / Fy, t, 0, N).removeO()
        ys = sp.expand(ys)
    return ys


cs = sp.symbols('c0:5')
basis = lambda X, Y: [1, X, Y, X**2, X*Y]
fk = {}
for k, (xk, yk) in pts.items():
    ys = local_y(xk, yk)
    X = xk + t
    f = sum(c * bb for c, bb in zip(cs, basis(X, ys)))
    f = sp.expand(sp.series(sp.expand(f), t, 0, 5).removeO())
    eqs = [sp.expand(f.coeff(t, j)) for j in range(5)]
    M = sp.Matrix([[sp.diff(e, c) for c in cs] for e in eqs])
    ns = M.nullspace()
    assert len(ns) == 1, (k, len(ns))
    v = ns[0]
    v = sp.simplify(v / [e for e in v if e != 0][-1])
    fk[k] = [sp.factor(e) for e in v]
    print('f_%d coeffs (1, x, y, x^2, xy):' % k, fk[k])

cond = sp.factor(sp.together(fk[1][2] * fk[2][4] - fk[1][4] * fk[2][2]))
print('condition o1 || o2 :', cond)
# also the 'even' condition e1 || e2 (codim 2) for completeness
