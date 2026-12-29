"""check_m5_o14.py -- from-scratch check (plain itertools, own dissociation test) of the step
"odd part = t*O14  =>  |P| <= 22" used for M(5) <= 26.

For t = 1 (everything scales by t): for every even e in [2, 100] outside C = {2,4,...,16} we
exhibit a dissociated 5-subset S of O14 such that S + {e} is still dissociated, so e cannot be
an element of P (d(P) <= 5).  Even e > 100 exceed every signed sum of 4 elements of O14, so
S + {e} is dissociated for every dissociated S (a relation would have to use e with coefficient
+-1 and the rest would be a signed sum of at most 5 elements of S of the wrong parity or too
small) -- we check this bound too.  Finally we compute the largest E inside C with
d(O14 + E) <= 5 by brute force.
"""
import itertools

O14 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]


def dissociated(S):
    seen = set()
    for mask in range(1 << len(S)):
        s = sum(S[i] for i in range(len(S)) if mask >> i & 1)
        if s in seen:
            return False
        seen.add(s)
    return True


def has_dissociated_subset(X, k):
    """DFS over increasing index sequences; subset sums kept as a Python-int bitset."""
    X = sorted(X)

    def rec(start, sums, depth):
        if depth == k:
            return True
        for i in range(start, len(X) - (k - depth) + 1):
            sh = sums << X[i]
            if sums & sh == 0 and rec(i + 1, sums | sh, depth + 1):
                return True
        return False

    return rec(0, 1, 0)


def has_dissociated_subset_slow(X, k):
    return any(dissociated(list(c)) for c in itertools.combinations(X, k))


def main():
    dis5 = [list(S) for S in itertools.combinations(O14, 5) if dissociated(list(S))]
    assert not has_dissociated_subset(O14, 6) and not has_dissociated_subset_slow(O14, 6)
    assert has_dissociated_subset(O14, 5) and has_dissociated_subset_slow(O14, 5)
    C = set(range(2, 17, 2))
    # even e > 100: a relation on S+{e} using e: e = |sum eps_x x| over x in S with an even number
    # (2 or 4) of terms (parity), so e <= sum of the 4 largest elements of O14 = 100.
    assert sum(sorted(O14)[-4:]) == 100
    for e in range(2, 101, 2):
        if e in C:
            continue
        wit = next((S for S in dis5 if dissociated(S + [e])), None)
        assert wit is not None, e
    print("every even e outside {2,...,16} has a witness S (dissociated 5-subset of O14 with S+{e} dissociated)")
    # largest E inside C with d(O14 + E) <= 5
    best = None
    for r in range(len(C), -1, -1):
        for E in itertools.combinations(sorted(C), r):
            X = O14 + list(E)
            if not has_dissociated_subset(X, 6):
                best = E
                break
        if best is not None:
            break
    print("largest E inside C with d(O14 + E) <= 5:", best, "size", len(best), "-> |P| <=", 14 + len(best))


if __name__ == "__main__":
    main()
