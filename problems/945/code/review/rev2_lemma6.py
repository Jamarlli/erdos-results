"""Second review of #945 v2: Lemma 6 algebra against Tenenbaum's Theoreme 1 *as printed*.

Tenenbaum (arXiv:1710.04877, Th. 1) bounds the count by (beta*D/phi_0(beta*D))^K e^M ...,
where beta is the LEADING COEFFICIENT of Q = prod Q_j and D = disc(Q). NOTES v2 quotes the
factor as (D/phi_0(D))^K, without beta. This script, written independently of the author's
check_lemma6.py, builds S_1, S_2 exactly as in Lemma 6 Steps 1-2 for every pair of forms with
1 <= alpha_j <= A, |beta_j| <= A, Delta != 0 and checks:
  (1) S_j primitive, gamma_j >= 1, det(S_1,S_2) = +-Delta/(c_1 c_2), disc(S_1 S_2) = det^2;
  (2) S_1 S_2 has no fixed prime divisor (p = 2, 3 by brute force; p >= 5 impossible);
  (3) rho_0(p) < p for every p | beta*D (so beta*D/phi_0(beta*D) is finite);
  (4) beta*D/phi_0(beta*D) <= prod_{p | gamma_1 gamma_2 Delta_S} (1-1/p)^{-1}
        <= 4 (alpha_1/phi(alpha_1)) (alpha_2/phi(alpha_2)) (|Delta|/phi(|Delta|));
  (5) how often beta*D/phi_0(beta*D) > D/phi_0(D), i.e. how often the misquote matters;
  (6) on sample u, the omega-difference of (P_1,P_2) minus that of (S_1,S_2) lies in the
      window allowed by Steps 1-2.
Usage: rev2_lemma6.py A
"""
import sys
from fractions import Fraction
from math import gcd

A = int(sys.argv[1])
NMAX = 20 * A * A + 1000
om = [0] * (NMAX + 1)
for p in range(2, NMAX + 1):
    if om[p] == 0:
        for q in range(p, NMAX + 1, p):
            om[q] += 1
isprime = lambda p: p >= 2 and om[p] == 1 and all(p % q for q in range(2, int(p ** 0.5) + 1))


def primes_of(n):
    n = abs(n); out = []; p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def phiratio(n):
    r = Fraction(1)
    for p in primes_of(n):
        r *= Fraction(p, p - 1)
    return r


def omega(n):
    n = abs(n)
    return om[n] if n <= NMAX else len(primes_of(n))


fails = 0; checked = 0; misquote_matters = 0; worst = Fraction(0)
for a1 in range(1, A + 1):
    for b1 in range(-A, A + 1):
        for a2 in range(1, A + 1):
            for b2 in range(-A, A + 1):
                Delta = a1 * b2 - a2 * b1
                if Delta == 0:
                    continue
                checked += 1
                c1, c2 = gcd(a1, b1), gcd(a2, b2)
                R = [(a1 // c1, b1 // c1), (a2 // c2, b2 // c2)]
                DR = Delta // (c1 * c2)
                ok = Delta % (c1 * c2) == 0
                # fixed divisor at 2 of R1 R2?
                fixed2 = all((R[0][0] * t + R[0][1]) * (R[1][0] * t + R[1][1]) % 2 == 0 for t in (0, 1))
                if not fixed2:
                    systems = [(None, R)]
                else:
                    systems = []
                    for s in (0, 1):
                        i = 0 if (R[0][0] * s + R[0][1]) % 2 == 0 else 1
                        ip = 1 - i
                        Ri, Rip = R[i], R[ip]
                        vi, vip = Ri[0] * s + Ri[1], Rip[0] * s + Rip[1]
                        ok &= vi % 2 == 0 and vip % 2 == 1
                        T = [None, None]
                        T[i] = (Ri[0], vi // 2)
                        T[ip] = (2 * Rip[0], vip)
                        systems.append((s, T))
                for s, S in systems:
                    (g1, e1), (g2, e2) = S
                    ok &= g1 >= 1 and g2 >= 1 and gcd(g1, e1) == 1 and gcd(g2, e2) == 1
                    det = g1 * e2 - g2 * e1
                    ok &= abs(det) == abs(DR)
                    # Q = S1 S2 = g1 g2 t^2 + (g1 e2 + g2 e1) t + e1 e2
                    qa, qb, qc = g1 * g2, g1 * e2 + g2 * e1, e1 * e2
                    D = qb * qb - 4 * qa * qc
                    ok &= D == det * det
                    for p in (2, 3):
                        if all((qa * t * t + qb * t + qc) % p == 0 for t in range(p)):
                            ok = False
                    betaD = qa * D
                    ratio_bD = Fraction(1); ratio_D = Fraction(1)
                    for p in primes_of(betaD):
                        rho0 = sum(1 for t in range(p) if (qa * t * t + qb * t + qc) % p == 0)
                        if rho0 >= p:
                            ok = False; continue
                        f = Fraction(p, p - rho0)
                        ratio_bD *= f
                        if D % p == 0:
                            ratio_D *= f
                    bound1 = Fraction(1)
                    for p in primes_of(g1 * g2 * det):
                        bound1 *= Fraction(p, p - 1)
                    bound2 = 4 * phiratio(a1) * phiratio(a2) * phiratio(Delta)
                    ok &= ratio_bD <= bound1 <= bound2
                    ok &= ratio_D <= phiratio(Delta)  # the (correct) bound NOTES proves for D alone
                    if ratio_bD > phiratio(Delta):
                        misquote_matters += 1
                    worst = max(worst, ratio_bD / phiratio(Delta))
                    # (6) omega windows on sample u
                    for u in range(3 * A + 3, 3 * A + 40):
                        if s is not None and u % 2 != s:
                            continue
                        t = u if s is None else (u - s) // 2
                        dP = omega(a1 * u + b1) - omega(a2 * u + b2)
                        dS = omega(g1 * t + e1) - omega(g2 * t + e2)
                        lo_, hi_ = -omega(c2), omega(c1)     # dP - dR in [-omega(c2), omega(c1)]
                        if s is not None:
                            lo_, hi_ = lo_ - 1, hi_ + 1      # the factor 2 moves one side by 1
                        if not (lo_ <= dP - dS <= hi_):
                            ok = False
                if not ok:
                    fails += 1
                    if fails < 10:
                        print("FAIL", a1, b1, a2, b2)
print(f"pairs of forms: {checked}, failures: {fails}")
print(f"systems where beta*D/phi_0(beta*D) > |Delta|/phi(|Delta|) (misquote matters): {misquote_matters}")
print(f"max of [beta*D/phi_0(beta*D)] / [|Delta|/phi(|Delta|)]: {float(worst):.4f}")
print("LEMMA6 REVIEW2 OK" if fails == 0 else "LEMMA6 REVIEW2 FAILED")
