#!/usr/bin/env python3
"""Rebuild a certificate from its algebraic description and compare (standard library only).

Usage: python3 t5_rebuild.py EDGEFILE m k r a1,b1 a2,b2 ...
Group: pairs (a, b), a mod m, b mod k, product (a, b)(c, d) = (a + r^b c, b + d), which is
the semidirect product Z_m x| Z_k with y x y^-1 = x^r (needs r^k = 1 mod m, gcd(r, m) = 1).
Connection set S = {(a_i, b_i)}; checks S is closed under inverses and avoids the identity.
Vertex (a, b) gets label a*k + b.  Edges {g, g s}.  Prints MATCH iff the edge set equals
the one in EDGEFILE.
"""
import sys
from math import gcd


def main():
    path, m, k, r = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    S = [tuple(int(x) for x in s.split(',')) for s in sys.argv[5:]]
    assert gcd(r, m) == 1 and pow(r, k, m) == 1 % m, "not a valid semidirect product"

    def mul(g, h):
        return ((g[0] + pow(r, g[1], m) * h[0]) % m, (g[1] + h[1]) % k)

    def inv(g):
        # (a, b)^-1 = (-r^{-b} a, -b)
        b = (-g[1]) % k
        return ((-pow(r, b, m) * g[0]) % m, b)

    Sset = set((a % m, b % k) for a, b in S)
    assert len(Sset) == len(S), "repeated generator"
    assert (0, 0) not in Sset, "identity in S"
    for s in Sset:
        assert mul(s, inv(s)) == (0, 0)
        assert inv(s) in Sset, "S not closed under inverses: %s" % (s,)
    edges = set()
    for a in range(m):
        for b in range(k):
            g = (a, b)
            for s in Sset:
                h = mul(g, s)
                u, v = a * k + b, h[0] * k + h[1]
                edges.add((min(u, v), max(u, v)))
    tok = open(path).read().split()
    N, E = int(tok[0]), int(tok[1])
    cert = set()
    for i in range(E):
        u, v = int(tok[2 + 2 * i]), int(tok[3 + 2 * i])
        cert.add((min(u, v), max(u, v)))
    print("rebuilt: N =", m * k, "E =", len(edges), "| certificate: N =", N, "E =", len(cert))
    if N == m * k and edges == cert:
        print("MATCH: the certificate is Cay(Z_%d x|_%d Z_%d, S) with |S| = %d" % (m, r, k, len(S)))
        return 0
    print("MISMATCH")
    return 1


if __name__ == "__main__":
    sys.exit(main())
