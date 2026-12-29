"""Third independent check of Rosin's MOLS files (written without reading the
other two checkers).  For each file: header 'n m', '#' comment lines, then m
squares of n rows of n integers.  Checks: exact count, entries in 0..n-1,
each row and column a permutation, every pair orthogonal (the n^2 ordered
pairs of symbols are all distinct)."""
import gzip, sys, os
import numpy as np

d = sys.argv[1]
for fn in sorted(os.listdir(d)):
    if not fn.endswith(".txt.gz"):
        continue
    with gzip.open(os.path.join(d, fn), "rt") as fh:
        lines = [l for l in fh if l.strip() and not l.startswith("#")]
    n, m = map(int, lines[0].split())
    nums = np.array(" ".join(lines[1:]).split(), dtype=np.int64)
    ok = nums.size == m * n * n
    S = nums.reshape(m, n, n) if ok else None
    if ok:
        ok &= bool((S >= 0).all() and (S < n).all())
        srt = np.sort(S, axis=2)
        ok &= bool((srt == np.arange(n)).all())
        srt = np.sort(S, axis=1)
        ok &= bool((srt == np.arange(n)[:, None]).all())
        for i in range(m):
            for j in range(i + 1, m):
                code = (S[i] * n + S[j]).ravel()
                if np.unique(code).size != n * n:
                    ok = False
    print("%s n=%d m=%d %s" % (fn, n, m, "OK" if ok else "FAIL"), flush=True)
