# Second reviewer: independent MOLS check (own code). Usage: r2_mols.py DIR
# Checks: header n m, exactly m*n rows of n entries, entries in 0..n-1, every row and column
# a permutation, and every pair orthogonal (n^2 distinct ordered pairs).
import gzip, sys, os, re
import numpy as np

d = sys.argv[1]
ok_all = True
for f in sorted(os.listdir(d)):
    if not f.endswith('.txt.gz'):
        continue
    toks = []
    with gzip.open(os.path.join(d, f), 'rt') as fh:
        for line in fh:
            if line.startswith('#'):
                continue
            toks.extend(line.split())
    a = np.array([int(t) for t in toks], dtype=np.int64)
    n, m = int(a[0]), int(a[1])
    body = a[2:]
    good = body.size == m * n * n
    if good:
        L = body.reshape(m, n, n)
        good = bool(L.min() >= 0 and L.max() < n)
        rng = np.arange(n)
        for s in range(m):
            if not (np.all(np.sort(L[s], axis=1) == rng) and np.all(np.sort(L[s], axis=0) == rng[:, None])):
                good = False
        for s in range(m):
            for t in range(s + 1, m):
                code = (L[s] * n + L[t]).ravel()
                if np.unique(code).size != n * n:
                    good = False
    fn = re.match(r'mols_(\d+)_(\d+)', f)
    good = good and int(fn.group(1)) == n and int(fn.group(2)) == m
    ok_all &= good
    print(f, n, m, 'OK' if good else 'FAIL')
print('r2_mols:', 'ALL OK' if ok_all else 'FAILURES')
