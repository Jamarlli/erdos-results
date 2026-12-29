"""m5_even_candidates.py -- the even elements that can sit next to the extremal odd 14-set.

If P is a primitive positive integer set with d(P) <= 5 whose odd part is O = t*O14
(O14 = {1,3,...,23,27,29}, t odd), then for every dissociated 5-subset S of O and every even
e in P, the 6-set S + {e} is dependent, the relation must use e, and by parity it uses an even
number (2 or 4) of elements of S:  e = |sum_{x in S'} eps_x x| with |S'| in {2,4}.
So E is contained in C = intersection over S of Sigma_even(S) (computed here for t = 1; for
general t everything scales by t).  Also: for every dissociated 5-subset S of O and every odd
y in O \\ S, y is a signed sum of 3 or 5 elements of S (sanity check of d(O14) = 5).
"""
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dcheck import is_dissociated

O14 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]


def signed_sums(S, sizes):
    out = set()
    for r in sizes:
        for sub in itertools.combinations(S, r):
            for signs in itertools.product((1, -1), repeat=r):
                v = sum(s * x for s, x in zip(signs, sub))
                if v > 0:
                    out.add(v)
    return out


def main():
    dis5 = [S for S in itertools.combinations(O14, 5) if is_dissociated(S)]
    print("dissociated 5-subsets of O14:", len(dis5), "of", len(list(itertools.combinations(O14, 5))))
    assert not any(is_dissociated(S) for S in itertools.combinations(O14, 6)), "d(O14) should be 5"
    C = None
    for S in dis5:
        T = signed_sums(S, (2, 4))
        C = T if C is None else (C & T)
    C = sorted(C)
    print("candidate even elements (t = 1):", len(C), C)
    # odd sanity: every y in O14 \ S is a signed sum of 3 or 5 elements of S
    for S in dis5:
        T = signed_sums(S, (3, 5))
        for y in O14:
            if y not in S:
                assert y in T, (S, y)
    print("odd sanity check passed")
    return C


if __name__ == "__main__":
    main()
