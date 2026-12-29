"""Rational-model test for identities of 4 terms that are powers of binary quadratics.

Given 4 quadratics Q_i (numerically), the configuration has a model over Q with every Q_i
rational (up to a scalar) iff (1) the normalised Gram matrix of the SL2-invariant pairing
<Q,R> = a c' + a' c - b b'/2 is rational, and (2) the ternary form it defines is isotropic over Q
(the Brauer-Severi conic of the twist has a rational point).

usage: python conic_test.py  (runs the built-in cases)
"""
import itertools
from fractions import Fraction
import numpy as np
import cypari2
pari = cypari2.Pari()


def pairing(Q, R):
    return Q[0] * R[2] + Q[2] * R[0] - Q[1] * R[1] / 2


def quad_from_roots(r1, r2):
    # (X - r1 Y)(X - r2 Y)
    return (1.0 + 0j, -(r1 + r2), r1 * r2)


def rat(x, den=10**4, tol=1e-9):
    if abs(x.imag) > tol * max(1, abs(x)):
        return None
    f = Fraction(x.real).limit_denominator(den)
    if abs(float(f) - x.real) > tol * max(1, abs(x.real)):
        return None
    return f


def test(Qs, label):
    G = np.array([[pairing(Q, R) for R in Qs] for Q in Qs])
    # normalise: v1 = Q1/sqrt(G11), vj = Qj/(c1 G1j)
    j0 = 0
    n = len(Qs)
    Gam = np.zeros((n, n), dtype=complex)
    for i in range(n):
        for j in range(n):
            if i == 0 and j == 0:
                Gam[i, j] = 1
            elif i == 0 or j == 0:
                Gam[i, j] = 1
            else:
                Gam[i, j] = G[0, 0] * G[i, j] / (G[0, i] * G[0, j])
    R = [[rat(Gam[i, j]) for j in range(n)] for i in range(n)]
    if any(R[i][j] is None for i in range(n) for j in range(n)):
        print(label, ': Gram not rational ->', np.round(Gam, 6))
        return None
    M = pari.matrix(3, 3, [str(R[i][j]) for i in range(3) for j in range(3)])
    det = pari.matdet(M)
    sol = pari.qfsolve(M)
    iso = not (pari.type(sol) == 't_INT')
    print(label, ': Gram rational', [[str(R[i][j]) for j in range(3)] for i in range(3)],
          'det', det, '-> isotropic' if iso else '-> ANISOTROPIC (no rational model)', sol)
    return iso


if __name__ == '__main__':
    s2, i = np.sqrt(2), 1j
    # D4 d=10 solution: Q1 = X^2 + sqrt2 i XY + Y^2, Q2 = X^2 - sqrt2 XY - Y^2, Q3, Q4
    Qs = [(1, s2 * i, 1), (1, -s2, -1), (1, -s2 * i, 1), (1, s2, -1)]
    test(Qs, 'D4 d=10 (hand)')
    # Plasma Q(omega): Q_k = w^{2k} U^2 + U V - 2 w^k V^2, and 3UV
    w = np.exp(2j * np.pi / 3)
    Qs = [(w ** (2 * k), 1, -2 * w ** k) for k in range(3)] + [(0, 3, 0)]
    test(Qs, 'Plasma S3 d=10')
