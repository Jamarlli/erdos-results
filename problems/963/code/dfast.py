"""dfast.py -- d(X) for a set of positive integers via DFS with subset-sum bitsets
(Python big ints).  Returns the size of a largest dissociated subset and one witness.
Cross-checked against dcheck.py (brute force) in the controls."""
import sys


def d_witness(X):
    X = sorted(set(X))
    n = len(X)
    best = [0, []]

    def dfs(start, sums, chosen):
        if len(chosen) > best[0]:
            best[0] = len(chosen); best[1] = chosen[:]
        # bound: even taking all remaining cannot beat best
        if len(chosen) + (n - start) <= best[0]:
            return
        for i in range(start, n):
            if len(chosen) + (n - i) <= best[0]:
                return
            x = X[i]
            sh = sums << x
            if sums & sh == 0:
                chosen.append(x)
                dfs(i + 1, sums | sh, chosen)
                chosen.pop()

    dfs(0, 1, [])
    return best[0], best[1]


def has_dissociated(X, k):
    """Is there a dissociated k-subset?"""
    X = sorted(set(X))
    n = len(X)

    def dfs(start, sums, depth):
        if depth == k:
            return True
        for i in range(start, n - (k - depth) + 1):
            sh = sums << X[i]
            if sums & sh == 0 and dfs(i + 1, sums | sh, depth + 1):
                return True
        return False

    return dfs(0, 1, 0)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        X = [int(t) for t in arg.split(",")]
        print(len(X), "elements, d =", d_witness(X))
