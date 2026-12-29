"""Independent check of the Rosin (arXiv:2611.16299) MOLS files that our certificate uses as inputs.

Files: https://github.com/Constructive-Codes/MOLS/tree/main/mols, saved (with SHA256SUMS) in
~/datos-descargables/math-mining/problemas/724/rosin_mols/. Format: first line "n m", then for each
square a line "# Square i" followed by n rows of n symbols in 0..n-1.

For each file checks: m squares of order n, symbols in range, every row and column a permutation,
and every pair of squares orthogonal (the n^2 ordered pairs of superimposed symbols are distinct).
Written from scratch; does not use the repository's checkmols.py.

usage: python -I verify_rosin_mols.py DIR
"""
import gzip
import sys
from pathlib import Path

import numpy as np


def load(path):
    lines = [ln for ln in gzip.open(path, "rt").read().splitlines() if ln.strip()]
    n, m = map(int, lines[0].split())
    rows = [ln for ln in lines[1:] if not ln.startswith("#")]
    assert len(rows) == n * m, (path, len(rows))
    a = np.array([[int(x) for x in r.split()] for r in rows], dtype=np.int64)
    assert a.shape == (n * m, n)
    return n, m, a.reshape(m, n, n)


def check(n, m, sq):
    assert sq.min() >= 0 and sq.max() < n
    target = np.arange(n)
    for L in sq:
        assert (np.sort(L, axis=1) == target).all(), "row not a permutation"
        assert (np.sort(L, axis=0) == target[:, None]).all(), "column not a permutation"
    for i in range(m):
        for j in range(i + 1, m):
            codes = (sq[i] * n + sq[j]).ravel()
            assert np.unique(codes).size == n * n, f"squares {i},{j} not orthogonal"


def main(d):
    for f in sorted(Path(d).glob("mols_*.txt.gz")):
        n, m, sq = load(f)
        check(n, m, sq)
        print(f"{f.name}: {m} MOLS of order {n} verified  => N({n}) >= {m}")


if __name__ == "__main__":
    main(sys.argv[1])
