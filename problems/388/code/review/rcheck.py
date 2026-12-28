"""Reviewer's independent checker for the j-side certificates of #388.

Written from the statement and the certificate format only (author's code not read).
Usage: rcheck.py k [part nparts]
"""
import sys, gzip
from fractions import Fraction
from math import lcm
import gmpy2
from gmpy2 import mpz
import sympy as sp

k = int(sys.argv[1])
part, nparts = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, 1)
m = k // 2
assert k == 2 * m

# F(X) = prod_{i=1}^m (X^2-(2i-1)^2) + 2^k, coefficients low->high
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r

F = [1]
for i in range(1, m + 1):
    F = pmul(F, [-(2 * i - 1) ** 2, 0, 1])
F[0] += 2 ** k

# sanity: F(2x+k-1) == 4^m (P_k(x)+1) for a few x
for x in (1, 2, 3, 17, 10**6 + 3):
    X = 2 * x + k - 1
    P = 1
    for i in range(k):
        P *= x + i
    assert sum(c * X**e for e, c in enumerate(F)) == 4**m * (P + 1)

# G: monic degree m with deg(F - G^2) < m. Solve top-down for g_{m-1},...,g_0.
g = [Fraction(0)] * (m + 1)
g[m] = Fraction(1)
for d in range(m - 1, -1, -1):
    # coefficient of X^{m+d} in G^2: 2 g_m g_d + sum_{i+j=m+d, d<i,j<m} g_i g_j
    s = sum(g[i] * g[m + d - i] for i in range(d + 1, m) if d < m + d - i < m)
    g[d] = (Fraction(F[m + d]) - s) / 2
D = 1
for c in g:
    D = lcm(D, c.denominator)
Q = [int(c * D) for c in g]
Q2 = pmul(Q, Q)
S = [D * D * F[i] - (Q2[i] if i < len(Q2) else 0) for i in range(len(F))]
assert all(c == 0 for c in S[m:]), "deg S >= m"
while S and S[-1] == 0:
    S.pop()

# read certificate header
import os
fn = os.environ.get("CERT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", f"k{k}_jside.txt.gz"))
fh = gzip.open(fn, "rt")
hdr = {}
for _ in range(8):
    parts = fh.readline().split()
    hdr[parts[0]] = parts[1:]
assert int(hdr["k"][0]) == k
cD = int(hdr["D"][0]); xmax = int(hdr["xmax"][0]); X1 = int(hdr["X1"][0])
sig = int(hdr["sigma"][0]); J = int(hdr["J"][0])
cQ = [int(t) for t in hdr["Q"]]; cS = [int(t) for t in hdr["S"]]
while cS and cS[-1] == 0:
    cS.pop()
assert cD == D, (cD, D)
assert cQ == Q, "Q mismatch"
assert cS == S, "S mismatch"
assert X1 == 2 * xmax + k + 1, "X1 does not match x = xmax+1"
print(f"k={k}: D={D}, deg S={len(S)-1}, xmax={xmax}, X1={X1}, sigma={sig}, J={J}")

X = sp.symbols("X")
def P(c):
    return sp.Poly(list(reversed(c)), X)
pF, pQ, pS = P(F), P(Q), P(S)
pQd, pSd = pQ.diff(X), pS.diff(X)
if sig == -1:
    mono = pQ * pSd - pS * pQd
else:
    mono = 4 * pQ * (pQd * pS - pQ * pSd) - pS * pSd
conds = {"Q": pQ, "Q'": pQd, "F": pF, "sigma*S": sig * pS, "mono": mono}
u = sp.symbols("u")
for name, p in conds.items():
    sh = sp.Poly(p.as_expr().subs(X, X1 + u), u)
    coeffs = sh.all_coeffs()
    if all(c > 0 for c in coeffs):
        how = "all Taylor coefficients at X1 positive"
    else:
        # fallback: value at X1 positive and no real root in [X1, oo)
        assert p.eval(X1) > 0, name
        nr = sh.count_roots(0, None)  # roots in [0, oo) in u
        assert nr == 0, (name, nr)
        how = f"p(X1)>0 and count_roots=0 ({sum(1 for c in coeffs if c <= 0)} nonpositive Taylor coeffs)"
    print(f"  condition {name} > 0 on [X1,oo): {how}")

Qz = [mpz(c) for c in Q]; Sz = [mpz(c) for c in S]
def ev(c, x):
    r = mpz(0)
    for a in reversed(c):
        r = r * x + a
    return r
def H(j, x):
    q = ev(Qz, x); s = ev(Sz, x)
    return j * j + 2 * j * q - s

QX1 = ev(Qz, mpz(X1))
assert QX1 > J, "Q(X1) <= J"
# |phi(X1)| < J. phi has sign sigma; phi > -J (sig=-1) <=> H_{-J}(X1) < 0 when Q-J>0.
if sig == -1:
    assert H(-J, mpz(X1)) < 0, "J too small"
else:
    assert H(J, mpz(X1)) > 0, "J too small"  # phi < J <=> H_J > 0 when Q+J>0

nL = nB = 0
for t in range(1, J):
    line = fh.readline().split()
    j = int(line[0])
    assert j == sig * t, (j, t)
    if (t - 1) % nparts != part:
        continue
    if line[1] == "L":
        h = H(j, mpz(X1))
        # phi(X1) already strictly on the zero side of j
        assert (h < 0) if sig == -1 else (h > 0), ("L fails", j)
        nL += 1
    else:
        n = mpz(int(line[1]))
        assert n >= X1
        a, b = H(j, n), H(j, n + 1)
        assert a != 0 and b != 0 and (a > 0) != (b > 0), ("bracket fails", j)
        nB += 1
rest = fh.read().split()
assert rest == [], "trailing data"
print(f"k={k} part {part}/{nparts}: OK, {nB} brackets, {nL} left-of-X1, j = {sig}..{sig*(J-1)}")
