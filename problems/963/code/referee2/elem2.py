"""elem2.py -- second referee: elementary recomputations, own code (no imports from the project).

d-tests use a DFS over subsets with a big-integer bitset of subset sums (a set is dissociated
iff adding each new element y keeps sums & (sums << y) == 0).
"""
import itertools, sys


def find_dissociated(X, size):
    """a dissociated subset of X of the given size, or None"""
    X = sorted(X)
    n = len(X)
    out = []

    def rec(start, sums):
        if len(out) == size:
            return True
        for i in range(start, n - (size - len(out)) + 1):
            sh = sums << X[i]
            if sums & sh == 0:
                out.append(X[i])
                if rec(i + 1, sums | sh):
                    return True
                out.pop()
        return False

    return list(out) if rec(0, 1) else None


def dval(X):
    k = 0
    while find_dissociated(X, k + 1) is not None:
        k += 1
    return k


def is_dissociated(S):
    sums = set()
    for m in range(1 << len(S)):
        s = sum(S[i] for i in range(len(S)) if m >> i & 1)
        if s in sums:
            return False
        sums.add(s)
    return True


def signed_values(S, sizes):
    vals = set()
    for r in sizes:
        for sub in itertools.combinations(S, r):
            for sg in itertools.product((1, -1), repeat=r):
                v = abs(sum(a * b for a, b in zip(sg, sub)))
                if v:
                    vals.add(v)
    return vals


def ternary(S):
    return {sum(a * b for a, b in zip(e, S)) for e in itertools.product((-1, 0, 1), repeat=len(S))}


O14 = list(range(1, 24, 2)) + [27, 29]
P24 = list(range(1, 22)) + [24, 25, 27]
ASTAR = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]

print("d(O14) =", dval(O14), "| d(P24) =", dval(P24), "| d(A*) =", dval(ASTAR))
print("d(O14 u {2..16}) =", dval(O14 + list(range(2, 17, 2))), "size", len(set(O14 + list(range(2, 17, 2)))))
print("d({1,3,...,13}) =", dval(list(range(1, 14, 2))), "| d(odd part of A*) =", dval([1, 3, 5, 7, 9, 13, 15]))

# C(O14)
D5 = [S for S in itertools.combinations(O14, 5) if is_dissociated(S)]
C = None
for S in D5:
    v = signed_values(S, (2, 4))
    C = v if C is None else C & v
print("O14: dissociated 5-subsets", len(D5), "C(O14) =", sorted(C))

# T*0 for A*
D4 = [S for S in itertools.combinations(ASTAR, 4) if is_dissociated(S)]
T = None
for S in D4:
    t = ternary(S)
    T = t if T is None else T & t
print("A*: dissociated 4-subsets", len(D4), "T*0 =", sorted(T))
# largest integer set with all differences in T*0 (brute force over windows of width 16)
Tset = set(T)
best = 0
W = list(range(0, 16))
for r in range(len(W), 0, -1):
    ok = None
    for sub in itertools.combinations(W[1:], r - 1):
        D = (0,) + sub
        if all((b - a) in Tset for a, b in itertools.combinations(D, 2)):
            ok = D
            break
    if ok:
        best = r
        print("max |D| with differences in T*0:", r, ok)
        break

# 22-set and P24 witness
print("P24 has {1,2,4,8,16} dissociated:", is_dissociated([1, 2, 4, 8, 16]), "| 6-witness in P24:", find_dissociated(P24, 6))

# m6 lower bounds
X43 = list(range(1, 44))
print("d([1,43]) =", dval(X43), "| 7-witness in [1,43]u{47}:", find_dissociated(X43 + [47], 7))
EPAD45 = list(range(1, 40)) + [41, 42, 43, 44, 46, 47]
print("EPAD 45-set size", len(EPAD45), "7-witness:", find_dissociated(EPAD45, 7))
sys.stdout.flush()
