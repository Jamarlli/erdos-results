"""Independent MOLS check (reviewer B). Usage: brk_mols.py file.txt.gz ...
Reads header 'n k', then k squares of n rows (lines starting with '#' ignored).
Builds the OA(k+2, n) with columns (row, col, L1..Lk) and checks that every pair of
columns contains each of the n^2 ordered pairs exactly once. This is equivalent to:
entries in range, every square Latin, squares pairwise orthogonal."""
import gzip, sys
import numpy as np

for path in sys.argv[1:]:
    with gzip.open(path, 'rt') as f:
        toks = [t for line in f if not line.startswith('#') for t in line.split()]
    a = np.array(toks, dtype=np.int64)
    n, k = int(a[0]), int(a[1])
    body = a[2:]
    ok = body.size == k * n * n
    if ok:
        sq = body.reshape(k, n, n)
        ok = bool(sq.min() >= 0 and sq.max() < n)
    if ok:
        r, c = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
        cols = [r.ravel(), c.ravel()] + [sq[i].ravel() for i in range(k)]
        for i in range(len(cols)):
            for j in range(i + 1, len(cols)):
                if np.unique(cols[i] * n + cols[j]).size != n * n:
                    ok = False
                    break
            if not ok:
                break
    print(f"{path.split('/')[-1]}: n={n} k={k} entries={body.size} {'OK' if ok else 'FAIL'}")
