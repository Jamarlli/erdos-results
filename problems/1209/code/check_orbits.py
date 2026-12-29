"""Independent checker for data/orbits_p_le_1e6.txt (Erdos #1209, iii.b).

Pure Python standard library only (no PARI, no sympy).
1. Sieve of smallest prime factors up to P; check that the certificate lists
   exactly the primes p <= P, in order.
2. For each odd p: verify N = ord_{p^2}(2) by 2^N = 1 (mod p^2) and
   2^(N/s) != 1 for every prime s | N, factoring N from scratch with the sieve
   (N divides p(p-1)); recompute a, T; verify ordT = ord_T(2) in the same way;
   recompute r = max(a-1,0) + ordT + [N even] and the Wieferich flag
   (2^(p-1) = 1 mod p^2).
3. Rigorous bound: since log(1-x) <= -x - x^2/2 on [0,1),
   log prod_{p<=P} (1 - r_p/p^2) <= -S, S = sum (x_p + x_p^2/2), x_p = r_p/p^2.
   S is bounded below with exact integer arithmetic (floor of S*10^40 term by
   term).  Prints the largest E with S >= E * 2.302585093 (> ln 10), so that
   prod < 10^(-E).  Also prints partial bounds at a few checkpoints.
4. For information only (not part of the certificate): the same rigorous
   bound using log(1-x) <= -x alone, and a floating-point log10 of the product.
Usage: check_orbits.py certificate P
"""
import sys
import math
from fractions import Fraction

cert, P = sys.argv[1], int(sys.argv[2])

spf = list(range(P + 1))
i = 2
while i * i <= P:
    if spf[i] == i:
        for j in range(i * i, P + 1, i):
            if spf[j] == j:
                spf[j] = i
    i += 1


def primes_of(n):
    """prime divisors of n, where every prime factor of n is <= P"""
    out = set()
    while n > 1:
        if n > P:
            raise ValueError("factor out of sieve range")
        q = spf[n]
        out.add(q)
        while n % q == 0:
            n //= q
    return out


def is_order(g, n, mod, prime_divs):
    if pow(g, n, mod) != 1 % mod:
        return False
    return all(pow(g, n // s, mod) != 1 for s in prime_divs)


def prime_divisors_from(n, candidates):
    out = set()
    for s in candidates:
        if n % s == 0:
            out.add(s)
            while n % s == 0:
                n //= s
    if n != 1:
        raise ValueError("incomplete factorisation")
    return out


def nextp(p):
    q = p + 1
    while q <= P and spf[q] != q:
        q += 1
    return q


SCALE = 10**40
LN10_UP = Fraction(2302585093, 10**9)   # ln 10 = 2.302585092994... < this
checkpoints = [10**3, 10**4, 10**5, 10**6]
expected_primes = iter([q for q in range(2, P + 1) if spf[q] == q])
S_int = 0
S1_int = 0          # rigorous lower bound for sum x_p alone (information)
logprod = 0.0       # float sum of log(1 - x_p) (information)
count = 0
wief = []
with open(cert) as f:
    for line in f:
        if line.startswith("#"):
            continue
        p, N, a, T, ordT, r, W = map(int, line.split())
        assert p == next(expected_primes), ("missing or extra prime", p)
        if p == 2:
            # R_2 = {2^(2^k) mod 4} = {2 (k=0), 0 (k>=1)}
            assert r == 2
        else:
            m = p * p
            pm1 = primes_of(p - 1)
            Ndivs = prime_divisors_from(N, pm1 | {p})
            assert (p * (p - 1)) % N == 0
            assert is_order(2, N, m, Ndivs), ("bad N", p)
            aa, TT = 0, N
            while TT % 2 == 0:
                TT //= 2
                aa += 1
            assert (aa, TT) == (a, T)
            if T == 1:
                assert ordT == 1
            else:
                # ord_T(2) divides lcm over q|T of (q-1)q^(e-1); its prime
                # factors are among {p} and primes dividing q-1 for q | p-1.
                cand = {p} | pm1
                for q in prime_divisors_from(T, pm1 | {p}):
                    cand |= primes_of(q - 1)
                odivs = prime_divisors_from(ordT, cand)
                assert is_order(2, ordT, T, odivs), ("bad ordT", p)
            rr = max(a - 1, 0) + ordT + (1 if N % 2 == 0 else 0)
            assert rr == r, ("bad r", p)
            assert W == (1 if pow(2, p - 1, m) == 1 else 0)
            if W:
                wief.append(p)
            assert 0 < r < m
        pp = p * p
        # floor((r/p^2 + r^2/(2 p^4)) * SCALE)
        S_int += (2 * r * pp + r * r) * SCALE // (2 * pp * pp)
        S1_int += r * SCALE // pp
        logprod += math.log1p(-r / pp)
        count += 1
        while checkpoints and p <= checkpoints[0] < nextp(p):
            Sc = Fraction(S_int, SCALE)
            print(f"  P={checkpoints[0]}: prod < 10^(-{int(Sc / LN10_UP)})")
            checkpoints.pop(0)
assert next(expected_primes, None) is None, "certificate stops early"
S = Fraction(S_int, SCALE)
E = int(S / LN10_UP)
assert S >= E * LN10_UP
print("primes checked:", count, " Wieferich:", wief)
print("S_lower =", float(S))
E1 = int(Fraction(S1_int, SCALE) / LN10_UP)
print(f"info: with log(1-x) <= -x alone the same method gives only < 10^(-{E1})")
print(f"info: float log10 prod = {logprod / math.log(10):.2f}")
print(f"VERIFIED: prod_(p<={P}) (1 - r_p/p^2) < exp(-S_lower) < 10^(-{E})")
