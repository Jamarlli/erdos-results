"""Exhaustive F_alpha(N) for small N (bitmask enumeration), to validate ref_gN_sat.py.
Usage: python ref_gN_brute.py SET p q Nmax"""
import sys
from math import ceil
from ref_gN_sat import gen

name, p, q, Nmax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
A = gen(name, Nmax)
for N in range(1, Nmax + 1):
    full = (1 << N) - 1
    Amask = 0
    for a in A:
        if a <= N:
            Amask |= 1 << (a - 1)
    best = N + 1
    need = [ceil(p * m / q) for m in range(N + 1)]
    for mask in range(1 << N):
        ok = True
        c = 0
        for m in range(1, N + 1):
            c += (mask >> (m - 1)) & 1
            if c < need[m]:
                ok = False
                break
        if not ok:
            continue
        S = Amask | mask
        for a in A:
            if a < N:
                S |= (mask << a)
        v = bin(S & full).count("1")
        if v < best:
            best = v
    print(N, best, flush=True)
