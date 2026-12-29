"""Second review, #1209 Remark C: exact density of the covered set.

n is covered if for every class j in Z/12 some p in {2} u {odd p listed} has
p | n + x_p(j), where x_p(j) = 2^(2^k) mod p for k = j (mod 12), k large.
By CRT the residues n mod p are independent and uniform. Exact DP over primes on the
distribution of the covered subset of Z/12, as integer counts of residue tuples
(denominator = product of the primes). Then compare with the author's fraction.
Usage: rev2_cover.py cycles_file author_cover_file
"""
import sys
from fractions import Fraction

FULL = (1 << 12) - 1


def main():
    primes = []
    for line in open(sys.argv[1]):
        v = list(map(int, line.split()))
        primes.append((v[0], v[1:13]))
    # p = 2: 2^(2^k) = 0 mod 2, so n = 0 mod 2 covers every class, n = 1 covers none.
    cnt = {0: 1, FULL: 1}
    den = 2
    for p, xs in primes:
        # residue n covers {j : x_j = -n mod p}
        masks = {}
        for j, x in enumerate(xs):
            n = (-x) % p
            masks[n] = masks.get(n, 0) | (1 << j)
        ms = list(masks.values())
        rest = p - len(ms)
        new = {}
        for s, c in cnt.items():
            new[s] = new.get(s, 0) + c * rest
            for m in ms:
                t = s | m
                new[t] = new.get(t, 0) + c
        cnt = new
        den *= p
    P = Fraction(cnt.get(FULL, 0), den)
    print(f"primes used = {len(primes) + 1}")
    print(f"P_cover = {float(P):.15f}, 1 - P_cover = {float(1 - P):.15f}")
    print("1 - P_cover < 0.2394130 :", 1 - P < Fraction(2394130, 10 ** 7))
    txt = open(sys.argv[2]).read()
    a = txt.split("P_cover=")[1].split()[0]
    num, d = a.split("/")
    Q = Fraction(int(num), int(d))
    print("author fraction equal:", P == Q)
    # trivial bound: only primes whose cycle is constant (L_p = 1) plus p = 2
    triv = Fraction(1, 2)
    for p, xs in primes:
        if len(set(xs)) == 1:
            triv *= Fraction(p - 1, p)
    print(f"trivial classes only (n even or n = -x mod p with L_p = 1): upper density <= {float(triv):.6f}")


if __name__ == "__main__":
    main()
