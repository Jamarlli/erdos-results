"""Check a Problem K configuration written by kakeya.c (independent of kakeya.c's bookkeeping).

Problem K: residues a_p mod p for every prime p with sqrt(t) < p < t;
U = union of {0 <= i < t : i = a_p mod p}.  A saved configuration is an upper bound for
min |U| at that t (an annealing result, not a minimum).  This script only recounts |U|.

Checks: the file lists exactly the primes p < t with p*p > t, each once; 0 <= a_p < p;
the union size equals the claimed best.  usage: python kcheck.py file [file ...]
"""
import sys
from sympy import primerange


def check(fn):
    lines = open(fn).read().split("\n")
    t, lo, np_, claim = lines[0].split()
    t, np_, claim = int(t), int(np_), int(claim)
    rows = [tuple(map(int, ln.split())) for ln in lines[1:] if ln.strip()]
    ps = [p for p, a in rows]
    want = [p for p in primerange(2, t) if p * p > t]
    assert ps == want, "prime list differs from the primes in (sqrt t, t)"
    assert len(rows) == np_
    cov = bytearray(t)
    for p, a in rows:
        assert 0 <= a < p
        for i in range(a, t, p):
            cov[i] = 1
    u = sum(cov)
    print(f"{fn.rsplit('/', 1)[-1]}: t={t} primes={len(rows)} |U|={u} ({u / t:.4f} t) claimed={claim} "
          f"{'OK' if u == claim else 'MISMATCH'}")
    return u == claim


if __name__ == "__main__":
    ok = all([check(f) for f in sys.argv[1:]])
    sys.exit(0 if ok else 1)
