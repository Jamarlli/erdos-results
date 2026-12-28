"""Independent recount of #{m in (n, n+t] : s_t(m) >= T} for a configuration file written by
anneal_e (same format as anneal: "t B" then "p q o").  Rebuilds n by CRT and factors the
actual integers (functions from check.py), so it shares nothing with anneal_e.c.

usage: python count_thr.py config_file T
"""
import sys
from check import primes_below, crt, f_value


def main():
    fn, T = sys.argv[1], float(sys.argv[2])
    lines = open(fn).read().split("\n")
    t, claim = map(int, lines[0].split())
    conf = {}
    for ln in lines[1:]:
        if ln.strip():
            p, q, o = map(int, ln.split())
            conf[p] = (q, o)
    ps = primes_below(t)
    assert sorted(conf) == ps
    n, _ = crt([((-(1 + conf[p][1])) % conf[p][0], conf[p][0]) for p in ps])
    f, vals = f_value(n, t)
    B = sum(1 for v in vals if v >= T)
    print(f"t={t} T={T:g}: count(s>=T)={B} claimed={claim} ({B / t:.4f} t); f={f}")


if __name__ == "__main__":
    main()
