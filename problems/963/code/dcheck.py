"""Independent brute-force d(X): largest dissociated subset of a finite set of integers.
Dissociated = all 2^|S| subset sums distinct.  Plain itertools, no cleverness."""
import itertools, sys


def is_dissociated(S):
    sums = set()
    for r in range(len(S) + 1):
        for c in itertools.combinations(S, r):
            s = sum(c)
            if s in sums:
                return False
            sums.add(s)
    return True


def d(X):
    X = sorted(set(X))
    best = 0
    for k in range(1, len(X) + 1):
        if any(is_dissociated(c) for c in itertools.combinations(X, k)):
            best = k
        else:
            break  # heredity: no dissociated k-set => none larger
    return best


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        X = [int(t) for t in arg.split(",")]
        print(X, "d =", d(X))
