"""For Erdos #1209 (iii.c): cycle of 2^(2^k) mod p.

d = ord_p(2) = 2^a * m (m odd).  For k >= a the residue 2^(2^k) mod p depends
only on k mod L_p, L_p = ord_m(2) (1 if m = 1), and the L_p cycle residues are
distinct.  Writes "p a m L_p" for every odd prime p <= B with L_p <= LMAX.
Usage: gen_cycles_modp.py B LMAX outfile
"""
import sys
import cypari2

pari = cypari2.Pari()
pari.allocatemem(64 * 10**6, silent=True)
B, LMAX = int(sys.argv[1]), int(sys.argv[2])
out = open(sys.argv[3], "w")
out.write("# p a m L_p   (ord_p(2) = 2^a m, L_p = ord_m(2)); odd p <= %d, L_p <= %d\n" % (B, LMAX))
for p in pari.primes([3, B]):
    p = int(p)
    d = int(pari.znorder(pari.Mod(2, p)))
    a, m = 0, d
    while m % 2 == 0:
        m //= 2
        a += 1
    L = int(pari.znorder(pari.Mod(2, m))) if m > 1 else 1
    if L <= LMAX:
        out.write(f"{p} {a} {m} {L}\n")
out.close()
