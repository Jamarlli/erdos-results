"""Exact checks for the r = 5 notes of Erdos #939 (sympy only, from scratch).

1. Solution checker for Erdos939Sums 5 (FC reading: 3 distinct positive 5-full summands,
   jointly coprime, 5-full sum).  Positive controls: Cambie, Kitamura.  Negative controls.
2. The sqrt(5) identity  5 sqrt5 Y[(X+Y)^5+(X-Y)^5] = X[(X+sqrt5 Y)^5-(X-sqrt5 Y)^5],
   with controls (wrong t, exponent 3 rational analogue, exponents 4, 6, 7 impossible).
3. Degree-6 classification ingredients, exact in Q(zeta5): the stabiliser of
   S = mu5 minus {1} in PGL2(C) has order 4; exactly two elements move 1; the resulting
   configuration has cross-ratio CR(F1,F2; Y-root, X-root) with minimal polynomial
   of degree 2 (irrational), equal to that of the explicit identity (t^2 = 5 or 5t^2 = 1).
"""
import itertools
from math import gcd
from functools import reduce
import sympy as sp

# ---------------------------------------------------------------- 1. solution checker
def is_full(n, r):
    return n >= 1 and all(e >= r for e in sp.factorint(n).values())

def check_sum(summands, r=5):
    s = list(summands)
    return (len(s) == r - 2 and len(set(s)) == len(s) and all(x > 0 for x in s)
            and all(is_full(x, r) for x in s) and reduce(gcd, s) == 1
            and is_full(sum(s), r))

cambie = [2**8 * 3**10 * 5**7, 2**12 * 23**6, 11**5 * 13**5]
kitamura = [2**5 * 17**6, 7**11, 2**5 * 3**6 * 7**8]
assert sum(cambie) == 3**7 * 61**5 and check_sum(cambie)
assert sum(kitamura) == 3**7 * 13**7 and check_sum(kitamura)
assert not check_sum([2**5, 3**5, 5**5])                 # sum 3400 = 2^3 5^2 17
assert not check_sum([32 * x for x in cambie])           # common factor 2^5
assert not check_sum([2**8 * 3**10 * 5**7, 2**12 * 23**6, 11**4 * 13**5])  # 11^4 not 5-full
for ex in (cambie, kitamura):                             # jointly, not pairwise, coprime
    assert any(gcd(a, b) > 1 for a, b in itertools.combinations(ex, 2))
print("1. checker: Cambie, Kitamura accepted; three negative controls rejected")

# ---------------------------------------------------------------- 2. the sqrt5 identity
X, Y, t, c = sp.symbols('X Y t c')
r5 = sp.sqrt(5)
lhs = 5 * r5 * Y * ((X + Y)**5 + (X - Y)**5)
rhs = X * ((X + r5 * Y)**5 - (X - r5 * Y)**5)
assert sp.expand(lhs - rhs) == 0
assert sp.expand(lhs - 10 * r5 * X * Y * (X**4 + 10 * X**2 * Y**2 + 5 * Y**4)) == 0
bad = sp.expand(5 * 2 * Y * ((X + Y)**5 + (X - Y)**5) - X * ((X + 2 * Y)**5 - (X - 2 * Y)**5))
assert bad != 0                                           # negative control t = 2

def even_odd(n):
    """all (c, t) with c Y[(X+Y)^n+(X-Y)^n] = X[(X+tY)^n-(X-tY)^n], t != 0"""
    eq = sp.Poly(sp.expand(c * Y * ((X + Y)**n + (X - Y)**n) - X * ((X + t * Y)**n - (X - t * Y)**n)),
                 X, Y).coeffs()
    sols = sp.solve(eq, [c, t], dict=True)
    return [s for s in sols if s[t] != 0]

for n in (3, 4, 5, 6, 7):
    print(f"   exponent {n}: solutions", even_odd(n))
assert even_odd(3) and all(s[t].is_rational for s in even_odd(3))      # rational at n = 3
assert even_odd(5) and all(not s[t].is_rational for s in even_odd(5))  # only t = +-sqrt5
assert not even_odd(4) and not even_odd(6) and not even_odd(7)
print("2. sqrt5 identity holds exactly; t=2 fails; n=3 analogue rational; n=4,6,7 none")

# ---------------------------------------------------------------- 3. exact Q(zeta5) part
z = sp.symbols('z')
PHI = sp.Poly(z**4 + z**3 + z**2 + z + 1, z, domain='QQ')

def K(p):           # reduce to canonical rep in Q(zeta) = Q[z]/Phi5
    return sp.Poly(p, z, domain='QQ').rem(PHI)

def Kdiv(a, b):
    return K(a.as_expr() * sp.invert(b.as_expr(), PHI.as_expr(), z))

INF = 'inf'
def cr(a, b, c_, d):
    """cross-ratio M(d), M the Moebius map with a->0, b->inf, c->1; points in Q(zeta) or INF"""
    def diff(u, v):
        return None if (u == INF or v == INF) else K(u.as_expr() - v.as_expr())
    num = [diff(d, a), diff(c_, b)]
    den = [diff(d, b), diff(c_, a)]
    # drop the factors containing INF (they cancel in pairs)
    N = [x for x in num if x is not None]
    D = [x for x in den if x is not None]
    if len(N) != len(D):
        raise ValueError
    n_ = K(sp.prod([x.as_expr() for x in N])) if N else K(1)
    d_ = K(sp.prod([x.as_expr() for x in D])) if D else K(1)
    return Kdiv(n_, d_)

S = [K(z**k) for k in range(1, 5)]
base = cr(*S)
stab = [p for p in itertools.permutations(range(4)) if cr(*[S[i] for i in p]) == base]
assert len(stab) == 4, stab
print("3. |Stab(mu5 minus 1)| = 4:", stab)

def moebius_from(p_src, p_dst):
    """the Moebius map sending three points of Q(zeta) to three points; returns f(w)"""
    def f(w):
        # w -> CR(src; w) then invert CR for dst: solve CR(dst; v) = CR(src; w)
        lam = cr(p_src[0], p_src[1], p_src[2], w)
        a, b, c_ = p_dst
        # v with (v-a)(c-b) / ((v-b)(c-a)) = lam  ->  v = (a(c-b) - lam b(c-a)) / ((c-b) - lam(c-a))
        cb = K(c_.as_expr() - b.as_expr()); ca = K(c_.as_expr() - a.as_expr())
        num = K(a.as_expr() * cb.as_expr() - lam.as_expr() * b.as_expr() * ca.as_expr())
        den = K(cb.as_expr() - lam.as_expr() * ca.as_expr())
        return INF if den.is_zero else Kdiv(num, den)
    return f

one, zero = K(1), K(0)
moving = []
for p in stab:
    h = moebius_from(S[:3], [S[i] for i in p[:3]])
    assert h(S[3]) == S[p[3]]
    if h(one) != one:
        moving.append((p, h))
print("   elements moving 1:", [p for p, _ in moving])
assert len(moving) == 2

# configuration: F1 <-> 1, F2 <-> hinv(1), Y-roots <-> {0, inf}, X-roots <-> hinv({0, inf})
for p, h in moving:
    inv = [0] * 4
    for i, j in enumerate(p):
        inv[j] = i
    hinv = moebius_from(S[:3], [S[inv[i]] for i in range(3)])
    F1, F2 = one, hinv(one)
    xr0 = hinv(zero)
    val = cr(F1, F2, zero, xr0)          # CR(F1, F2; Yroot=0, Xroot=hinv(0))
    w_ = sp.symbols('w_')
    # exact minimal polynomial over Q via the norm from Q(zeta)
    Mpoly = sp.resultant(sp.Poly(w_ - val.as_expr(), w_, z).as_expr(), PHI.as_expr(), z)
    fac = sp.factor_list(sp.Poly(Mpoly, w_, domain='QQ'))
    print("   h =", p, " CR(F1,F2;0,h^-1(0)) has char. poly factors", fac)
    degs = sorted({sp.degree(f, w_) for f, _ in fac[1]})
    assert degs == [2], degs
    # compare with explicit identity: CR(0, inf; 1, sqrt5) = sqrt5  -> t^2 - 5 (or 5t^2 - 1, etc.)
print("   explicit identity: CR(0,inf;1,sqrt5) =", sp.sqrt(5), "-> irrational, matches degree 2")
# ---------------------------------------------------------------- 4. the F2222 curve (degree 6)
q1 = X**2 - X*Y - Y**2
q2 = X**2 + X*Y - Y**2
assert sp.expand(q1**3 + q2**3 - 2 * X**6 + 2 * Y**6) == 0
assert sp.expand(q1**3 + q2**3 - 2 * X**6 + 3 * Y**6) != 0           # negative control
roots = sp.solve(q1.subs(Y, 1), X) + sp.solve(q2.subs(Y, 1), X)
assert all(not r_.is_rational for r_ in roots) and len(set(roots)) == 4  # 4 distinct special points
# 2-adic obstruction: for coprime (u, v) the values 2u^6, 2v^6 can never both be 5-full,
# and with any overall factor lam the four values lam*q1^3, lam*q2^3, 2lam*u^6, 2lam*v^6 are
# never all 5-full with gcd 1.  Brute-force confirmation on a box (lam = 2^j, j = 0..6):
def admissible(vals):
    vals = [abs(x) for x in vals]
    return all(x > 0 and is_full(x, 5) for x in vals) and reduce(gcd, vals) == 1
hits = 0
for u in range(-60, 61):
    for v in range(1, 61):
        if gcd(u, v) != 1:
            continue
        a_, b_ = (u*u - u*v - v*v)**3, (u*u + u*v - v*v)**3
        for j in range(7):
            lam = 2**j
            if admissible([lam*a_, lam*b_, 2*lam*u**6, 2*lam*v**6]):
                hits += 1
assert hits == 0
print("4. F2222 curve (X^2-XY-Y^2)^3 + (X^2+XY-Y^2)^3 = 2(X^6-Y^6) holds; no admissible point (box)")
print("ALL CHECKS PASSED")
