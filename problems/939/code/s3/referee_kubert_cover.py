"""Referee: Kubert/Tate one-parameter families cover every (E, P) with P of exact order N (mod p).
Counts pairs (b, c) in F_p^2 with E(b,c) nonsingular and (0,0) of exact order N, against the set of
(b, c) produced by the family parameter t.  usage: referee_kubert_cover.py p"""
import sys
from referee_fp import tate_bc, ainv, disc, order
p = int(sys.argv[1])
for N in (4, 5, 6, 7, 8, 9):
    allbc = set()
    for b in range(p):
        for c in range(p):
            A = ainv(b, c, p)
            if disc(A, p) and order(A, (0, 0), p, cap=N + 1) == N:
                allbc.add((b, c))
    fam = set()
    for t in range(p):
        bc = tate_bc(N, t, p)
        if bc is None:
            continue
        A = ainv(*bc, p)
        if disc(A, p) and order(A, (0, 0), p, cap=N + 1) == N:
            fam.add(bc)
    print("p=%d N=%d: curves with exact order-N point at (0,0): %d, from family: %d, missed: %d" % (p, N, len(allbc), len(fam), len(allbc - fam)))
