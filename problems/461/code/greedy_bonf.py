"""Rigorous lower bound for  min_n #{m in (n, n+t] : s_t(m) >= T}  (e.g. T = sqrt t).

For every integer d in [T, t) the multiples S_d of d in the window satisfy d | s_t(m), so
s_t(m) >= d >= T on S_d.  For any family D of such d (whatever n is):
    |S_d| >= floor(t/d),   |S_d cap S_d'| <= ceil(t / lcm(d, d'))   (an AP of difference lcm),
so by Bonferroni
    #{m : s_t(m) >= T} >= |union S_d| >= sum_D floor(t/d) - sum_{pairs} ceil(t/lcm(d,d')).
D is chosen greedily (d ascending from T, keep d if its marginal gain is > 0); any D gives a
valid bound, the greedy only tries to make it large.  Pure integer arithmetic.

usage: python greedy_bonf.py t [T]        (default T = ceil(sqrt t))
"""
import sys
from math import gcd, isqrt


def greedy(t, T):
    D, total = [], 0
    d = T
    while d < t and t // d > len(D):
        gain = t // d
        for e in D:
            l = d // gcd(d, e) * e
            gain -= -(-t // l)
            if gain <= 0:
                break
        if gain > 0:
            D.append(d)
            total += gain
        d += 1
    return total, D


if __name__ == "__main__":
    t = int(sys.argv[1])
    T = int(sys.argv[2]) if len(sys.argv) > 2 else isqrt(t - 1) + 1
    total, D = greedy(t, T)
    print(f"t={t} T={T}: #{{m : s_t(m) >= T}} >= {total}  ({total / t:.4f} t)  |D|={len(D)}  "
          f"D starts {D[:12]}")
