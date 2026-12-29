"""Reviewer rebuild: Cay(Z_m x|_r Z_k, S) from the formula, compared with a certificate.
Usage: rv_rebuild.py FILE m k r a,b a,b ...
Checks that the law (a,b)(c,d) = (a + r^b c mod m, b + d mod k) is a group (r^k = 1 mod m,
gcd(r,m)=1), that S is inverse-closed and avoids the identity, and that the edge set
{ {g, g s} } with label(a,b) = a*k + b equals the certificate's edge set."""
import sys
from math import gcd

fn, m, k, r = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
S = [tuple(int(x) for x in p.split(',')) for p in sys.argv[5:]]
assert gcd(r, m) == 1 and pow(r, k, m) == 1, "not a group law"
mul = lambda g, h: ((g[0] + pow(r, g[1], m) * h[0]) % m, (g[1] + h[1]) % k)
inv = lambda g: ((-pow(r, (-g[1]) % k, m) * g[0]) % m, (-g[1]) % k)
for g in S:
    assert mul(g, inv(g)) == (0, 0)
Sset = set(S)
assert len(Sset) == len(S), "repeated generator"
assert (0, 0) not in Sset, "identity in S"
assert all(inv(s) in Sset for s in S), "S not inverse-closed"
lab = lambda g: g[0] * k + g[1]
cay = set()
for a in range(m):
    for b in range(k):
        g = (a, b)
        for s in S:
            cay.add(frozenset((lab(g), lab(mul(g, s)))))
with open(fn) as f:
    N, E = map(int, f.readline().split())
    cert = set(frozenset(map(int, l.split())) for l in f if l.strip())
print("group order", m * k, "N", N, "|S|", len(S), "cayley edges", len(cay), "cert edges", len(cert), "E", E)
print("MATCH" if cay == cert and N == m * k and E == len(cert) else "MISMATCH")
