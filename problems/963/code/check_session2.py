"""check_session2.py -- from-scratch brute-force checks of the small explicit facts used in the
second session (no code shared with the searches).  d(X) = size of a largest subset whose 2^k
subset sums are pairwise distinct (in Z, or in Z_m when m is given).  Each positive check is paired
with a negative control (a set that must NOT have the property).

Run: python3 check_session2.py      (exit code 0 iff every check behaves as expected)
"""
from itertools import combinations, product
import sys


def is_diss(D, m=None):
    seen = set()
    for r in range(len(D) + 1):
        for S in combinations(D, r):
            s = sum(S) if m is None else sum(S) % m
            if s in seen:
                return False
            seen.add(s)
    return True


def d(X, m=None):
    X = list(X)
    best = 0
    for k in range(1, len(X) + 1):
        if any(is_diss(D, m) for D in combinations(X, k)):
            best = k
        else:
            break
    return best


fails = 0


def check(name, got, want):
    global fails
    ok = got == want
    if not ok:
        fails += 1
    print(f"{'OK ' if ok else 'BAD'} {name}: got {got}, expected {want}")


# F(5) >= 14 and M(5) >= 24 witnesses (d = 5), with negative controls (one more element -> 6)
O14 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]
check("d(odd 14-set)", d(O14), 5)
check("d(odd 14-set + 25)", d(O14 + [25]), 6)
P24 = list(range(1, 22)) + [24, 25, 27]
check("d(24-set)", d(P24), 5)
check("d(24-set + 22)", d(P24 + [22]), 6)
Astar = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
check("d(A*)", d(Astar), 4)
check("d(1..13)", d(range(1, 14)), 5)

# 13-term progression in one class mod 8: d <= 5 (affine dimension 5); 8 points of it already d = 5
AP13 = [1 + 8 * i for i in range(13)]
check("d(1+8*{0..12})", d(AP13), 5)
check("d(1+8*{0..6}) (7 points)", d(AP13[:7]), 4)
check("d(1+8*{0..13}) (14 points)", d([1 + 8 * i for i in range(14)]), 6)

# cyclic: Z_15 \ {0} has d = 3 with 14 elements; Z_16 \ {0, 8} has d = 3; Z_17: {+-1..+-6} d = 3
check("d(Z_15 minus 0)", d(range(1, 15), 15), 3)
check("d(Z_16 minus {0,8})", d([x for x in range(1, 16) if x != 8], 16), 3)
check("d(Z_16 minus 0) (negative control)", d(range(1, 16), 16), 4)
# pair lemma counterexample in Z_32 (mod 16 image {1,5,9})
check("d({1,5,9,17} mod 32)", d([1, 5, 9, 17], 32), 3)
check("d({1,5,9} mod 16)", d([1, 5, 9], 16), 3)

# Z_3^2 minus 0: 8 elements, d = 2 (vectors)
G = [v for v in product(range(3), repeat=2) if any(v)]


def is_diss_vec(D):
    seen = set()
    for r in range(len(D) + 1):
        for S in combinations(D, r):
            s = tuple(sum(c[i] for c in S) % 3 for i in range(2))
            if s in seen:
                return False
            seen.add(s)
    return True


dz = max(k for k in range(0, 5) if k == 0 or any(is_diss_vec(D) for D in combinations(G, k)))
check("d(Z_3^2 minus 0)", dz, 2)

print("failures:", fails)
sys.exit(1 if fails else 0)
