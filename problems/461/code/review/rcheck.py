"""Referee checker for Erdos #461 (written from scratch, shares no code with code/*.py).

Method: valuation profiles by sieving from n itself.
For each prime p < t and k = 1, 2, ...: the first position i in [0,t) with p^k | n+1+i is
r_k = (-(n+1)) mod p^k (computed from the big integer n directly).  If r_k < t we add 1 to
v_p at positions r_k, r_k + p^k, ...; stop at the first k with r_k >= t (then no position
is divisible by p^k, nor by any higher power).  The smooth part is identified with its
exponent profile (a tuple), so equality of values = equality of profiles (unique factorisation).
Spot checks: for a few positions, multiply out the profile and check that m / s is coprime
to every prime < t and that s | m (exact big-integer arithmetic).

usage:
  rcheck.py n FILE t            -> n read from FILE (decimal)
  rcheck.py conf FILE           -> config "t f" + "p q o" lines, o = -(n+1) mod q; n by sympy crt
  rcheck.py int N t             -> literal n
Prints f, #(s >= t), and #(s >= T) for T in a few thresholds.
"""
import sys
from math import isqrt, gcd


def primes_lt(t):
    return [p for p in range(2, t) if all(p % q for q in range(2, isqrt(p) + 1))]


def profiles(n, t):
    ps = primes_lt(t)
    prof = [dict() for _ in range(t)]
    for p in ps:
        pk = p
        while True:
            r = (-(n + 1)) % pk
            if r >= t:
                break
            for i in range(r, t, pk):
                prof[i][p] = prof[i].get(p, 0) + 1
            pk *= p
    return ps, prof


def value(pr):
    v = 1
    for p, a in pr.items():
        v *= p ** a
    return v


def analyse(n, t, thresholds=()):
    ps, prof = profiles(n, t)
    keys = [tuple(sorted(pr.items())) for pr in prof]
    f = len(set(keys))
    vals = [value(pr) for pr in prof]
    assert len(set(vals)) == f
    # spot checks with exact arithmetic
    P = 1
    for p in ps:
        P *= p
    for i in list(range(0, t, max(1, t // 25))) + [t - 1]:
        m = n + 1 + i
        s = vals[i]
        assert m % s == 0, ("s does not divide m", i)
        assert gcd(m // s, P) == 1, ("m/s not t-rough", i)
    out = {"f": f, "ge_t": sum(v >= t for v in vals)}
    for T in thresholds:
        out[T] = sum(v >= T for v in vals)
    return out, vals, prof


def load_conf(fn):
    from sympy.ntheory.modular import crt
    lines = [l for l in open(fn).read().split("\n") if l.strip()]
    t, claim = map(int, lines[0].split())
    mods, res = [], []
    for l in lines[1:]:
        p, q, o = map(int, l.split())
        mods.append(q)
        res.append((-(1 + o)) % q)
    assert sorted(set(p for p in [int(l.split()[0]) for l in lines[1:]])) == primes_lt(t)
    n, M = crt(mods, res)
    return int(n), t, claim


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "n":
        n = int(open(sys.argv[2]).read().strip()); t = int(sys.argv[3]); claim = None
    elif mode == "conf":
        n, t, claim = load_conf(sys.argv[2])
    else:
        n = int(sys.argv[2]); t = int(sys.argv[3]); claim = None
    thr = [float(x) for x in sys.argv[3:]] if mode == "conf" else [float(x) for x in sys.argv[4:]]
    out, _, _ = analyse(n, t, thr)
    print(f"t={t} digits(n)={len(str(n))} claim={claim} " + " ".join(f"{k}={v}" for k, v in out.items()))
