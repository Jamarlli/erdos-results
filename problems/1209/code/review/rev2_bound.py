"""Second adversarial review, #1209 Theorem A: rigorous bound from the r_p list.

Input: file of lines "p r" (from rev2_orbits.c, recomputed independently of the
certificate). For each cutoff P, computes with exact rationals (fractions.Fraction is
too slow for 78k terms, so exact integers scaled by a power of ten, rounded DOWN):
  S1 = sum x_p,  S2 = sum (x_p + x_p^2/2),  x_p = r_p / p^2,
and, since log(1-x) <= -x - x^2/2 on [0,1), prod (1-x_p) <= exp(-S2).
It then decides S2 > K ln 10 with ln 10 < 2.302585093 (upper bound), i.e. product < 10^-K.
It also checks 0 <= r_p < p^2 for every p and computes the float log10 of the product.
"""
import math
import sys

SCALE = 10 ** 40
LN10_UP = 2302585093 * SCALE // 10 ** 9 + 1  # > ln 10 * SCALE  (ln 10 = 2.30258509299...)


def run():
    rows = [tuple(map(int, l.split())) for l in open(sys.argv[1]) if l.strip()]
    cutoffs = sorted(int(c) for c in sys.argv[2].split(","))
    s1 = s2 = 0
    flog = 0.0
    idx = 0
    report = {}
    for i, (p, r) in enumerate(rows):
        q = p * p
        assert 0 < r < q, (p, r)
        t1 = r * SCALE // q
        t2 = r * r * SCALE // (2 * q * q)
        s1 += t1
        s2 += t1 + t2
        flog += math.log1p(-r / q)
        nxt = rows[i + 1][0] if i + 1 < len(rows) else None
        while idx < len(cutoffs) and (nxt is None or nxt > cutoffs[idx]):
            report[cutoffs[idx]] = (i + 1, s1, s2, flog)
            idx += 1
    for P in cutoffs:
        n, a1, a2, fl = report[P]
        # largest K with a2 > K * ln10 (rigorous, using the upper bound for ln 10)
        K2 = (a2 - 1) // LN10_UP
        K1 = (a1 - 1) // LN10_UP
        print(f"P={P}: primes={n}  S_lower(x+x^2/2) >= {a2 / SCALE:.6f}  S_lower(x) >= {a1 / SCALE:.6f}")
        print(f"   rigorous: prod < 10^-{K2} (with x^2/2 term), < 10^-{K1} (with -x alone);  float log10 prod = {fl / math.log(10):.4f}")


if __name__ == "__main__":
    run()
