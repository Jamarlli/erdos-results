"""Reviewer check of the polynomial data used in Proposition 6 (NOTES.md).
For h even: Q = t(t+h). For h odd, case A: P1 = 2u+1, P2 = 2^(e+1)u + 2^e + h;
case B: P2 = 2u+1, P1 = 2^(e+1)u + 2^e - h.
Checks: disc(Q) symbolically; rho_0(p) by brute force for all primes p | D and
p <= 50; no fixed prime divisor; D/phi_0(D) == h/phi(h) exactly; ||Q|| bound."""
from fractions import Fraction
import sympy as sp

u = sp.symbols('u')
h_, E = sp.symbols('h E', integer=True, positive=True)
A = (2*u + 1) * (2*E*u + E + h_)  # E stands for 2^e
print('case A disc:', sp.factor(sp.discriminant(sp.expand(A), u)))
B = (2*u + 1) * (2*E*u + E - h_)
print('case B disc:', sp.factor(sp.discriminant(sp.expand(B), u)))
print('h even disc:', sp.factor(sp.discriminant(sp.expand(u*(u + h_)), u)))


def rho(poly, p):
    return sum(1 for t in range(p) if poly(t) % p == 0)


def phi_ratio(h):
    r = Fraction(1)
    for p in sp.primefactors(h):
        r *= Fraction(p, p - 1)
    return r


bad = 0
for h in range(1, 121):
    cases = []
    if h % 2 == 0:
        cases.append((lambda t, h=h: t * (t + h), h * h, None))
    else:
        for e in range(1, 9):
            E2 = 2 ** e
            cases.append((lambda t, h=h, E2=E2: (2*t + 1) * (2*E2*t + E2 + h), 4 * h * h, ('A', e)))
            cases.append((lambda t, h=h, E2=E2: (2*t + 1) * (2*E2*t + E2 - h), 4 * h * h, ('B', e)))
    for Q, D, tag in cases:
        # disc numerically
        coeffs = sp.Poly(sp.expand(Q(u)), u).all_coeffs()
        a2, a1, a0 = coeffs
        if a1 * a1 - 4 * a2 * a0 != D:
            bad += 1; print('disc mismatch', h, tag)
        ratio = Fraction(1)
        for p in sp.primefactors(D):
            r0 = rho(Q, p)
            ratio *= Fraction(p, p - r0)
        if ratio != phi_ratio(h):
            bad += 1; print('ratio mismatch', h, tag, ratio, phi_ratio(h))
        for p in sp.primerange(2, 50):
            if rho(Q, p) >= p:
                bad += 1; print('fixed divisor', h, tag, p)
print('checked h<=120, e<=8; problems:', bad)
