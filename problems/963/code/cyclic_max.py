"""cyclic_max.py -- circle/cyclic version: for Q subset of Z_m \\ {0}, d(Q) = largest subset with
distinct subset sums mod m.  Computes C(m, j) = max |Q| with d(Q) <= j by branch and bound.
Conjecture being tested: C(m, j) <= 2^(j+1) - 2 for all m.
usage: cyclic_max.py mmax jmax
"""
import sys
from functools import lru_cache


def run(m, j):
    full = (1 << m) - 1

    def shift(S, x):  # cyclic shift of bitmask S by x (mod m)
        return ((S << x) | (S >> (m - x))) & full

    elems = list(range(1, m))
    # dissociated (j+1)-sets: check by DFS whenever we add an element
    best = [0, None]
    Q = []

    def has_diss(Qs, k):
        # is there a dissociated k-subset of Qs?
        n = len(Qs)

        def dfs(start, S, depth):
            if depth == k:
                return True
            for i in range(start, n - (k - depth) + 1):
                Sx = shift(S, Qs[i])
                if S & Sx == 0 and dfs(i + 1, S | Sx, depth + 1):
                    return True
            return False
        return dfs(0, 1, 0)

    def has_diss_with(Qs, x, k):
        # dissociated k-subset of Qs + [x] that contains x
        n = len(Qs)
        S0 = 1 | shift(1, x)

        def dfs(start, S, depth):
            if depth == k:
                return True
            for i in range(start, n - (k - depth) + 1):
                Sx = shift(S, Qs[i])
                if S & Sx == 0 and dfs(i + 1, S | Sx, depth + 1):
                    return True
            return False
        return dfs(0, S0, 1)

    # symmetry: Q and -Q; also multiplication by units. Keep simple: x -> canonical not used.
    def rec(start):
        if len(Q) > best[0]:
            best[0] = len(Q); best[1] = Q[:]
        if len(Q) + (m - 1 - start + 1) <= best[0]:
            return
        for x in range(start, m):
            if len(Q) + (m - x) <= best[0]:
                return
            if not has_diss_with(Q, x, j + 1):
                Q.append(x)
                rec(x + 1)
                Q.pop()
    rec(1)
    return best


if __name__ == "__main__":
    mmax, jmax = int(sys.argv[1]), int(sys.argv[2])
    for j in range(1, jmax + 1):
        for m in range(2, mmax + 1):
            b = run(m, j)
            flag = "  <-- exceeds 2^(j+1)-2" if b[0] > 2 ** (j + 1) - 2 else ""
            print(f"j={j} m={m} max|Q|={b[0]} example={b[1]}{flag}", flush=True)
