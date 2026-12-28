# Primary solver for P_k(x)+1 = square (k = 0 mod 4 in practice; works for any even k).
# Usage: solve.py k xmax            -> writes data/k<k>_jside.txt.gz (certificate of the j-side)
#
# Notation: X = 2x+k-1, F(X) = prod_{i=1}^{m}(X^2-(2i-1)^2) + 2^k = 4^m (P_k(x)+1), m = k/2.
# Q = D*G in Z[X] (G = polynomial part of sqrt F), S = D^2 F - Q^2, deg S < m.
# If F(X) = W^2 (W >= 0 integer) then V = D*W satisfies V^2 = Q^2 + S, so
# j := V - Q = phi(X) := sqrt(Q^2+S) - Q is an integer and H_j(X) = j^2 + 2jQ(X) - S(X) = 0.
# Brute force (C sieve, separate step) covers x <= xmax, i.e. odd X < X1 := 2*xmax+k+1.
# On [X1, oo): Q>0, Q'>0, F>0, sigma*S>0, Pmono>0 (see NOTES) => phi strictly monotone, sigma*phi>0,
# |phi| <= |phi(X1)| < J.  For each j = sigma*t, 1 <= t <= J-1, we exhibit n >= X1 with
# H_j(n), H_j(n+1) nonzero and of opposite sign (so phi(n), phi(n+1) lie strictly on both sides of j
# and no integer X has phi(X) = j), or show H_j(X1) has the sign meaning phi(X1) is already past j.
import sys, os, gzip, math
import gmpy2
from gmpy2 import mpz
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from runge import runge, pari, Xs
import sympy as sp

def coeffs(p):  # low -> high, python ints
    return [int(c) for c in p.all_coeffs()[::-1]]

def ev(c, x):
    r = mpz(0)
    for a in reversed(c):
        r = r * x + a
    return r

def sturm_none(p, a):
    P = pari(str(p.as_expr()).replace('**', '^'))
    return int(pari.polsturm(P, [a, pari('+oo')])) == 0

def main():
    k, xmax = int(sys.argv[1]), int(sys.argv[2])
    m, D, F, Q, S = runge(k)
    X1 = 2 * xmax + k + 1
    qc, sc, fc = coeffs(Q), coeffs(S), coeffs(F)
    dQ, dS = Q.diff(Xs), S.diff(Xs)
    sigma = 1 if ev(sc, X1) > 0 else -1
    # (C1),(C2): signs at X1 and no real roots in [X1, oo)
    # monotonicity of phi: sigma=+1 needs Pp = 4Q(Q'S-QS') - S S' > 0 ; sigma=-1 needs Pm = Q S' - S Q' > 0
    Pmono = (4 * Q * (dQ * S - Q * dS) - S * dS) if sigma == 1 else (Q * dS - S * dQ)
    for name, p in (('Q', Q), ('Qp', dQ), ('F', F), ('sS', sigma * S), ('mono', Pmono)):
        assert p.eval(X1) > 0 and sturm_none(p, X1), name
    q1, s1 = ev(qc, X1), ev(sc, X1)
    # |phi(X1)| = |S|/(Q+sqrt(Q^2+S)); J = floor(|phi(X1)|)+1
    V1 = gmpy2.isqrt(q1 * q1 + s1)      # floor sqrt
    phi_floor_abs = abs(V1 - q1) + 1    # safe upper estimate, verified below
    J = int(phi_floor_abs) + 1
    def H(j, x):
        return j * j + 2 * j * ev(qc, x) - ev(sc, x)
    # (C3): |phi(X1)| < J  and Q(X1) > J
    if sigma == 1:
        assert H(J, X1) > 0
    else:
        assert H(-J, X1) < 0
    assert q1 > J
    print(f"k={k} D={D} X1={X1} sigma={sigma} J={J}", flush=True)
    # float approximations of the root X_j of phi(X)=j, by Newton in log scale (vectorized)
    qf = np.array([float(c) for c in qc]); sf = np.array([float(c) for c in sc])
    def phi_f(X):
        iX = 1.0 / X
        qs = np.zeros_like(X); ss = np.zeros_like(X)
        for i in range(0, m + 1):            # Q/X^m = sum q_i (1/X)^(m-i)
            qs = qs * iX + qf[i]
        for i in range(0, m + 1):            # S/X^m  (sc has length <= m)
            ss = ss * iX + (sf[i] if i < len(sf) else 0.0)
        r = ss / qs                          # S/Q
        t = (r / qs) * X ** (-float(m))
        return r / (1.0 + np.sqrt(1.0 + t))
    ts = np.arange(1, J, dtype=np.float64)
    e = 2.0 if m % 2 == 0 else 1.0
    Xg = np.full(ts.shape, float(X1))
    # initial guess from |phi| ~ |phi(X1)| (X1/X)^e
    p1 = abs(float(phi_f(np.array([float(X1)]))[0]))
    Xg = float(X1) * (p1 / ts) ** (1.0 / e)
    for _ in range(6):
        ph = np.abs(phi_f(Xg))
        Xg = Xg * (ph / ts) ** (1.0 / e)
    out = gzip.open(f"{os.path.dirname(__file__)}/../data/k{k}_jside.txt.gz", "wt")
    out.write(f"k {k}\nD {D}\nxmax {xmax}\nX1 {X1}\nsigma {sigma}\nJ {J}\n")
    out.write("Q " + " ".join(map(str, qc)) + "\n")
    out.write("S " + " ".join(map(str, sc)) + "\n")
    nleft = 0; walks = 0
    for idx in range(J - 1):
        t = idx + 1
        j = sigma * t
        # sign convention: H_j(x) < 0  <=>  phi(x) > j
        hX1 = H(j, X1)
        if (sigma == 1 and hX1 > 0) or (sigma == -1 and hX1 < 0):
            out.write(f"{j} L\n"); nleft += 1; continue   # phi(X1) already past j: root left of X1
        def before(x):   # phi(x) strictly beyond j (|phi(x)| > t)?
            h = H(j, x)
            assert h != 0, ("SOLUTION?", j, x)
            return (h < 0) if sigma == 1 else (h > 0)
        g = int(Xg[idx]) if np.isfinite(Xg[idx]) else X1
        g = max(X1, g)
        if before(g):
            lo, step = g, 1
            hi = lo + step
            while before(hi):
                lo = hi; step *= 2; hi = lo + step; walks += 1
        else:
            hi, step = g, 1
            lo = max(X1, hi - step)
            while not before(lo):
                hi = lo; step *= 2; lo = max(X1, hi - step); walks += 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if before(mid): lo = mid
            else: hi = mid
            walks += 1
        n = lo
        a, b = H(j, n), H(j, n + 1)
        assert a != 0 and b != 0 and ((a < 0) != (b < 0))
        out.write(f"{j} {n}\n")
    out.close()
    print(f"k={k} j-side done: J-1={J-1} brackets, left-of-X1={nleft}, extra walk steps={walks}", flush=True)

if __name__ == '__main__':
    main()
