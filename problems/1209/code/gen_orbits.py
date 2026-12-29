"""Certificate generator for Erdos #1209 (iii.b), density bound.

For every prime p <= P write one line
    p N a T ordT r W
where
    N    = ord_{p^2}(2)            (for p = 2: written as 0, see below)
    a    = v_2(N), T = N / 2^a     (odd part)
    ordT = ord_T(2)  (1 if T = 1)
    r    = |R_p|, R_p = {2^(2^k) mod p^2 : k >= 0}
         = max(a-1,0) + ordT + [N even]
    W    = 1 if p is a base-2 Wieferich prime (N = ord_p(2)), else 0.
p = 2 is special: R_2 = {2, 0} mod 4, r = 2.

Uses PARI (cypari2) znorder. Usage: gen_orbits.py P outfile
"""
import sys
import cypari2

pari = cypari2.Pari()
pari.allocatemem(64 * 10**6, silent=True)

P = int(sys.argv[1])
out = open(sys.argv[2], "w")
out.write("# p N a T ordT r W   (R_p = {2^(2^k) mod p^2 : k>=0}, r=|R_p|)\n")
out.write("2 0 0 0 0 2 0\n")
for p in pari.primes([3, P]):
    p = int(p)
    N = int(pari.znorder(pari.Mod(2, p * p)))
    d = int(pari.znorder(pari.Mod(2, p)))
    a = 0
    T = N
    while T % 2 == 0:
        T //= 2
        a += 1
    ordT = int(pari.znorder(pari.Mod(2, T))) if T > 1 else 1
    r = max(a - 1, 0) + ordT + (1 if N % 2 == 0 else 0)
    out.write(f"{p} {N} {a} {T} {ordT} {r} {1 if N == d else 0}\n")
out.close()
