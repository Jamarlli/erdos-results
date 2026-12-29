"""Degree-10 genus-1 special curves (Erdos 939, r = 5), [-1]-symmetric dim-0 cases.

Input: data/s3/d10_pencil{1,2}.txt from d10.gp: for f(c) in pencil C_k (sections of O(10 O) with
divisor 5(Q)+5(kT-Q)), B = odd-part coefficients (x^0..x^3), E = even-part coefficients (x^0..x^5),
polynomials in (b, c).  E_b: y^2 + (1-b)xy - by = x^3 - bx^2, T = (0,0) of order 5.

case i  : B_k1(b,c1) = lam * B_k2(b,c2)          (4 eqs; unknowns b, c1, c2, lam)
case ii : even part of f in C_k has catalecticant rank <= 2 (Waring rank 2):
          u^T H(b,c) = 0, u = (1,u1,u2) + random normalisation   (4 eqs; unknowns b, c, u1, u2)
Random-start Newton (complex), then mpmath polish and algdep on b.
usage: python d10solve.py i|ii k1 [k2] nstarts seed
"""
import sys, re, random, cmath
import numpy as np
import sympy as sp
import mpmath as mp

b, c = sp.symbols('b c')
import os
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 's3') + os.sep


def load(k):
    txt = open(DATA + 'd10_pencil%d.txt' % k).read()
    out = {}
    for line in txt.strip().split('\n'):
        name, vec = line.split('=', 1)
        vec = vec.strip()[1:-1]
        items = [sp.sympify(s.replace('^', '**')) for s in split_top(vec)]
        out[name] = items
    return out


def split_top(s):
    parts, depth, cur = [], 0, ''
    for ch in s:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        if ch == ',' and depth == 0:
            parts.append(cur)
            cur = ''
        else:
            cur += ch
    parts.append(cur)
    return parts


mode = sys.argv[1]
k1 = int(sys.argv[2])
if mode == 'i':
    k2 = int(sys.argv[3]); nst = int(sys.argv[4]); seed = int(sys.argv[5])
else:
    nst = int(sys.argv[3]); seed = int(sys.argv[4])
random.seed(seed)
np.random.seed(seed)

P = {k: load(k) for k in (1, 2)}
disc = b**5 * (b**2 - 11*b - 1)

if mode == 'i':
    c1, c2, lam = sp.symbols('c1 c2 lam')
    B1 = [e.subs(c, c1) for e in P[k1]['B']]
    B2 = [e.subs(c, c2) for e in P[k2]['B']]
    eqs = [B1[i] - lam * B2[i] for i in range(4)]
    vars_ = [b, c1, c2, lam]
else:
    u1, u2 = sp.symbols('u1 u2')
    Ev = P[k1]['E']
    a = [Ev[i] / sp.binomial(5, i) for i in range(6)]
    H = sp.Matrix([[a[0], a[1], a[2], a[3]], [a[1], a[2], a[3], a[4]], [a[2], a[3], a[4], a[5]]])
    u = sp.Matrix([[1, u1, u2]])
    eqs = list(u * H)
    vars_ = [b, c, u1, u2]

F = sp.lambdify(vars_, eqs, 'numpy')
J = sp.lambdify(vars_, sp.Matrix(eqs).jacobian(vars_), 'numpy')
Fm = sp.lambdify(vars_, eqs, 'mpmath')
Jm = sp.lambdify(vars_, sp.Matrix(eqs).jacobian(vars_), 'mpmath')


def newton(z, it=60):
    for _ in range(it):
        f = np.array(F(*z), dtype=complex)
        if not np.all(np.isfinite(f)):
            return None, 1e99
        Jv = np.array(J(*z), dtype=complex)
        try:
            dz = np.linalg.lstsq(Jv, -f, rcond=None)[0]
        except Exception:
            return None, 1e99
        step = 1.0
        z = z + step * dz
        if np.max(np.abs(z)) > 1e6:
            return None, 1e99
    f = np.array(F(*z), dtype=complex)
    return z, np.max(np.abs(f)) / (1 + np.max(np.abs(z))) ** 6


def polish(z):
    mp.mp.dps = 60
    zm = mp.matrix([mp.mpc(complex(v)) for v in z])
    for _ in range(40):
        f = mp.matrix(Fm(*zm))
        Jv = mp.matrix(Jm(*zm))
        try:
            dz = mp.lu_solve(Jv, -f)
        except ZeroDivisionError:
            return None, None
        zm = zm + dz
        if mp.norm(dz) < mp.mpf(10) ** -55:
            break
    res = mp.norm(mp.matrix(Fm(*zm)))
    return zm, res


sols = []
for s in range(nst):
    z0 = np.array([complex(random.gauss(0, 2), random.gauss(0, 2)) for _ in vars_])
    z, r = newton(z0)
    if z is None or r > 1e-9:
        continue
    bv = z[0]
    if abs(complex(disc.subs(b, bv))) < 1e-6:
        continue
    if mode == 'i' and (abs(z[3]) < 1e-6 or abs(z[3]) > 1e6):
        continue
    if mode == 'i' and k1 == k2 and abs(z[1] - z[2]) < 1e-5:
        continue
    if any(abs(bv - q[0]) < 1e-6 and abs(z[1] - q[1]) < 1e-6 for q in sols):
        continue
    sols.append(z)

print('mode', mode, 'pencils', k1, (k2 if mode == 'i' else ''), ': %d distinct nondegenerate solutions' % len(sols))
for z in sols:
    zm, res = polish(z)
    if zm is None:
        print('  polish failed', z)
        continue
    bv = zm[0]
    rec = mp.findpoly(bv.real, 4, maxcoeff=10**6) if abs(bv.imag) < 1e-40 else None
    print('  b = %s  res=%s  others=%s' % (mp.nstr(bv, 20), mp.nstr(res, 3), [mp.nstr(v, 10) for v in zm[1:]]))
    print('     real' if abs(bv.imag) < 1e-40 else '     complex', ' findpoly(b, deg<=4):', rec)
