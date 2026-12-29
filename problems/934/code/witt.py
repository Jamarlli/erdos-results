"""Truncated Witt graph W (octads of S(5,8,24) avoiding one point, adjacent iff disjoint).
Explore adding edges between non-adjacent octads keeping diam L <= 3 (degree budget 16).
Usage: python witt.py OUTDIR
"""
import sys, os, itertools
import numpy as np


def golay_octads():
    # extended binary Golay code from the quadratic-residue code of length 23
    qr = {(i * i) % 23 for i in range(1, 23)}
    g = [0] * 23
    # generator polynomial approach is fiddly; use the QR idempotent spanning set instead
    base = []
    for s in range(23):
        w = 0
        for j in range(23):
            if j == s or ((j - s) % 23) in qr:
                pass
        # rows: N_s = {s} U (s + nonresidues) has weight 12 -> generate code by cyclic shifts of characteristic of {0} U QR
    row = [1 if (j == 0 or j in qr) else 0 for j in range(23)]
    gens = []
    for s in range(23):
        v = 0
        for j in range(23):
            if row[(j - s) % 23]:
                v |= 1 << j
        # extend with parity bit 23
        if bin(v).count('1') % 2:
            v |= 1 << 23
        gens.append(v)
    gens.append((1 << 24) - 1)
    # row reduce over GF(2) to get a basis
    basis = []
    for v in gens:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    basis.sort(reverse=True)
    assert len(basis) == 12, len(basis)
    octads = []
    for mask in range(1 << 12):
        v = 0
        for i in range(12):
            if mask >> i & 1:
                v ^= basis[i]
        if bin(v).count('1') == 8:
            octads.append(v)
    return octads


def main():
    out = sys.argv[1]
    oct_ = golay_octads()
    assert len(oct_) == 759, len(oct_)
    inf = 23
    W = [o for o in oct_ if not (o >> inf & 1)]
    n = len(W)
    adj = [[j for j in range(n) if W[i] & W[j] == 0] for i in range(n)]
    print('vertices', n, 'degrees', set(len(a) for a in adj), 'edges', sum(len(a) for a in adj) // 2)
    with open(os.path.join(out, 'witt506.txt'), 'w') as f:
        E = [(i, j) for i in range(n) for j in adj[i] if i < j]
        f.write('%d %d\n' % (n, len(E)))
        for i, j in E:
            f.write('%d %d\n' % (i, j))
    np.save(os.path.join(out, 'witt_octads.npy'), np.array(W, dtype=np.int64))


if __name__ == '__main__':
    main()
