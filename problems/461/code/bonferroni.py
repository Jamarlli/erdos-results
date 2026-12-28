"""Rigorous lower bound for Problem K (and hence for B_{1/2}(t) = min_n #{m in W : s_t(m) >= sqrt t}).

Problem K: residues a_p mod p for the primes sqrt(t) < p < t; U = union of the lines
S_p = {0 <= i < t : i = a_p mod p}.  Two lines with p != p' share at most one point
(pp' > t), and |S_p| >= floor(t/p).  Bonferroni on any set A of such primes:
    |U| >= sum_{p in A} floor(t/p) - C(|A|, 2).
The best A is an initial segment of the primes (longest lines first).
Dawson-Sankoff refinement: for every integer k >= 1 and integer r >= 0,
    [r >= 1] >= 2r/(k+1) - 2*C(r,2)/(k(k+1)),
so |U| >= 2I/(k+1) - 2*C(|A|,2)/(k(k+1)) with I = sum floor(t/p)  (k = 1 is Bonferroni).
Every position of U has s_t(m) >= p > sqrt t, so the bound is also a bound for B_{1/2}(t).

usage: python bonferroni.py t1 t2 ...
"""
import sys, math
from sympy import primerange


def bound(t, kmax=30):
    from fractions import Fraction
    ps = [p for p in primerange(2, t) if p * p > t]
    best, arg = Fraction(0), (0, 1)
    for k in range(1, kmax + 1):
        s = 0
        for L, p in enumerate(ps, 1):
            s += t // p
            val = Fraction(2 * s, k + 1) - Fraction(L * (L - 1), k * (k + 1))
            if val > best:
                best, arg = val, (L, k)
    return -(-best.numerator // best.denominator), arg, len(ps)   # ceil


if __name__ == "__main__":
    for a in sys.argv[1:]:
        t = int(a)
        b, (L, k), n = bound(t)
        lt = math.log(t)
        print(f"t={t}  primes in (sqrt t, t): {n}  best initial segment L={L}, k={k}  "
              f"|U| >= {b}  ({b / t:.4f} t)   loglog t/log t = {math.log(lt) / lt:.4f}")
