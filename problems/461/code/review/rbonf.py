"""Referee recomputation of the explicit Bonferroni bounds (L6, L6'), written from scratch.

(1) Problem K (primes only): for primes sqrt(t) < p < t sorted ascending, initial segment of
    length L gives |U| >= sum floor(t/p) - L(L-1)/2. Report max over L (any L is valid).
(2) All moduli d in [T, t), T = ceil(sqrt t): a family D gives
    #{s_t >= T} >= sum_D floor(t/d) - sum_{d<d' in D} ceil(t/lcm(d,d')).
    D is rebuilt here by a greedy rule, and the final bound is recomputed from scratch over
    all pairs of D (not from marginal gains).
usage: rbonf.py t [t ...]
"""
import sys
from math import gcd, isqrt
import numpy as np


def primes_upto(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, isqrt(N) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


def problem_k(t):
    ps = [int(p) for p in primes_upto(t - 1) if p * p > t]
    best = (0, 0); acc = 0
    for L, p in enumerate(ps, 1):
        acc += t // p
        val = acc - L * (L - 1) // 2
        if val > best[0]:
            best = (val, L)
    return best


def all_moduli(t):
    T = isqrt(t - 1) + 1  # ceil(sqrt t)
    D = []
    d = T
    while d < t and t // d > len(D):
        g = t // d - sum(-(-t // (d // gcd(d, e) * e)) for e in D)
        if g > 0:
            D.append(d)
        d += 1
    tot = sum(t // d for d in D)
    for i in range(len(D)):
        a = D[i]
        for b in D[i + 1:]:
            tot -= -(-t // (a // gcd(a, b) * b))
    return T, tot, D


if __name__ == "__main__":
    for a in sys.argv[1:]:
        t = int(a)
        kv, L = problem_k(t)
        line = f"t={t}: ProblemK >= {kv} ({kv/t:.4f}t, L={L})"
        if t <= 10 ** 6:
            T, tot, D = all_moduli(t)
            line += f";  all-moduli T={T}: >= {tot} ({tot/t:.4f}t, |D|={len(D)})"
        print(line, flush=True)
