"""Independent checker for data/first_repeat_X*.txt (illustration only).

Recomputes tau by an additive divisor sieve (no factorisation), recomputes
r(m) = least H such that tau(m+1..m+H) are not pairwise distinct for every
m in [X, 2X), and compares the histogram with the certificate file.
Usage: python check_first_repeat.py data/first_repeat_X1000000.txt
"""
import sys
import numpy as np

RMAX = 40


def main(path):
    lines = open(path).read().split('\n')
    X = int(lines[0].split('X=')[1].split()[0])
    cert = {}
    for ln in lines[1:]:
        if ln.strip():
            r, c = map(int, ln.split())
            cert[r] = c
    N = 2 * X + RMAX + 2
    tau = np.zeros(N + 1, dtype=np.int32)
    for d in range(1, N + 1):
        tau[d::d] += 1
    m = np.arange(X, 2 * X, dtype=np.int64)
    r = np.full(m.size, RMAX, dtype=np.int64)
    open_ = np.ones(m.size, dtype=bool)
    for j in range(2, RMAX):
        tj = tau[m + j]
        hit = np.zeros(m.size, dtype=bool)
        for i in range(1, j):
            hit |= tau[m + i] == tj
        new = hit & open_
        r[new] = j
        open_ &= ~hit
    vals, counts = np.unique(r, return_counts=True)
    mine = {int(v): int(c) for v, c in zip(vals, counts)}
    ok = mine == cert
    print('X =', X, ' total =', sum(mine.values()))
    for k in sorted(set(mine) | set(cert)):
        print(k, mine.get(k, 0), cert.get(k, 0), '' if mine.get(k, 0) == cert.get(k, 0) else 'MISMATCH')
    print('CERTIFICATE OK' if ok else 'CERTIFICATE MISMATCH')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
