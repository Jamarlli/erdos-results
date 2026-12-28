"""From-scratch checker for Erdos #461 certificates.

Reads a configuration file ("t f" then lines "p q o" with o = -(n+1) mod q, q = p^{e_p}),
rebuilds n by CRT (n = -(1+o_p) mod q_p for every prime p < t), and computes
f(n,t) literally: s_t(m) = product of the prime factors p < t of m, with multiplicity,
for every m in [n+1, n+t], by trial division of the actual big integers.
Independent of anneal.c (no hashing, no valuation shortcuts, no periodicity argument).

usage: python check.py config_file [--perturb] [--dump-n FILE]
  --perturb : negative control, changes one residue and reports the new f.
  --dump-n  : also write n in decimal to FILE (so the certificate can be checked from n alone,
              e.g. direct(n, t) below).
"""
import sys
from math import prod


def primes_below(t):
    s = bytearray([1]) * max(t, 2)
    s[0] = s[1] = 0
    for i in range(2, int(t ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(t) if s[i]]


def crt(residues):
    n, M = 0, 1
    for r, q in residues:
        # solve n' = n mod M, n' = r mod q
        k = ((r - n) * pow(M, -1, q)) % q
        n, M = n + M * k, M * q
    return n % M, M


def smooth_part(m, ps):
    s = 1
    for p in ps:
        while m % p == 0:
            m //= p
            s *= p
    return s


def f_value(n, t):
    ps = primes_below(t)
    vals = [smooth_part(m, ps) for m in range(n + 1, n + t + 1)]
    return len(set(vals)), vals


def main():
    fn = sys.argv[1]
    lines = open(fn).read().split("\n")
    t, fclaim = map(int, lines[0].split())
    conf = {}
    for ln in lines[1:]:
        if ln.strip():
            p, q, o = map(int, ln.split())
            conf[p] = (q, o)
    ps = primes_below(t)
    assert sorted(conf) == ps, "config must list exactly the primes below t"
    for p in ps:
        q, o = conf[p]
        e = 0
        qq = 1
        while qq < t:
            qq *= p
            e += 1
        assert q == qq, (p, q, qq)
    if "--perturb" in sys.argv:
        # negative control: move the residue of the median prime by one step
        p = ps[len(ps) // 2]
        q, o = conf[p]
        conf[p] = (q, (o + 1) % q)
    res = [((-(1 + conf[p][1])) % conf[p][0], conf[p][0]) for p in ps]
    n, M = crt(res)
    if "--dump-n" in sys.argv:
        open(sys.argv[sys.argv.index("--dump-n") + 1], "w").write(str(n) + "\n")
    f, vals = f_value(n, t)
    print(f"t={t} digits(n)={len(str(n))} f_claimed={fclaim} f_direct={f} ratio={f/t:.6f}")
    if "--perturb" not in sys.argv:
        assert f == fclaim, "MISMATCH"
        # second, even more literal route for small t: factor with sympy
        if t <= 400:
            import sympy
            vals2 = []
            for m in range(n + 1, n + t + 1):
                fac = sympy.factorint(m, limit=t)  # partial factorisation by primes < t
                vals2.append(prod(pp ** a for pp, a in fac.items() if pp < t and sympy.isprime(pp)))
            assert len(set(vals2)) == f, "sympy route mismatch"
            print("sympy route agrees")
        print("OK")


if __name__ == "__main__":
    main()


def direct(n, t):
    """Positive controls: f(n,t) straight from the definition for given n."""
    return f_value(n, t)[0]
