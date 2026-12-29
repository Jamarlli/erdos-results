"""split_test.py -- test the 'two-colouring' idea on extremal sets.

Question A (odd sets): can an odd set O with d(O) = d be split into two parts, each of
dimension <= d-1?  (Would give F(d) <= 2 F(d-1).)
Question B (positive sets): can P with d(P) = d, minus one element, be split into two parts
of dimension <= d-1?  (Would give M(d) <= 2 M(d-1) + 1.)
Uses dfast.has_dissociated (bitset DFS)."""
import itertools, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from dfast import has_dissociated, d_witness


def splits(X, d, drop=False):
    X = sorted(X)
    n = len(X)
    found = []
    cands = [None] if not drop else X
    for r in cands:
        Y = [x for x in X if x != r]
        m = len(Y)
        first = Y[0]
        # put Y[0] in class C (symmetry)
        rest = Y[1:]
        for k in range(0, m):
            for comb in itertools.combinations(rest, k):
                C = [first] + list(comb)
                Cs = set(C)
                Dd = [y for y in Y if y not in Cs]
                if len(C) > 0 and has_dissociated(C, d):
                    continue
                if len(Dd) > 0 and has_dissociated(Dd, d):
                    continue
                found.append((r, tuple(C), tuple(Dd)))
    return found


if __name__ == "__main__":
    tests = [
        ("odd14", [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29], False),
        ("odd7a", [1, 3, 5, 7, 9, 11, 13], False),
        ("odd7b", [1, 3, 5, 7, 9, 13, 15], False),
        ("Astar", [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15], True),
        ("int6", [1, 2, 3, 4, 5, 6], True),
    ]
    for name, X, drop in tests:
        d, w = d_witness(X)
        f = splits(X, d, drop)
        print(name, "n=%d d=%d" % (len(X), d), "splits:", len(f))
        for s in f[:5]:
            print("   drop", s[0], "C", s[1], "D", s[2])
