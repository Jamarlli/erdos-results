"""m5_o13.py -- even candidates next to each rigid 13-element odd set with d <= 5.

Input: the LEAF lines of indep2 (13,5,o) (data/indep/ind_13_5_odd.txt).  For every leaf of
depth 12 (a ray: the odd set is fixed up to dilation) take the primitive point O and compute
  C(O) = intersection over dissociated 5-subsets S of O of
         { |sum_{x in S'} eps_x x| : S' subset of S, |S'| in {2,4} }.
If P is primitive with odd part O and d(P) <= 5, every even element of P lies in C(O) (the 6-set
S + {e} is dependent; the relation must use e; parity forces 2 or 4 odd terms).  Then we compute
the largest E inside C(O) with d(O + E) <= 5 (branch and bound).
Depth-11 leaves (two-dimensional families) are only counted here; see m5_families.py.
"""
import itertools, re, sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dfast import has_dissociated


def dissociated(S):
    seen = set()
    for mask in range(1 << len(S)):
        s = 0
        for i in range(len(S)):
            if mask >> i & 1:
                s += S[i]
        if s in seen:
            return False
        seen.add(s)
    return True


def lam(S):
    out = set()
    for r in (2, 4):
        for sub in itertools.combinations(S, r):
            for signs in itertools.product((1, -1), repeat=r - 1):
                v = sub[0] + sum(s * x for s, x in zip(signs, sub[1:]))
                if v != 0:
                    out.add(abs(v))
    return out


def candidates(O):
    C = None
    nd = 0
    for S in itertools.combinations(O, 5):
        if dissociated(S):
            nd += 1
            T = lam(S)
            C = T if C is None else (C & T)
            if not C:
                break
    return sorted(C) if C is not None else None, nd


def max_E(O, C):
    """largest E subset of C with no dissociated 6-subset in O + E (simple branch and bound)"""
    best = [[]]
    C = list(C)

    def rec(i, E):
        if len(E) + (len(C) - i) <= len(best[0]):
            return
        if i == len(C):
            if len(E) > len(best[0]):
                best[0] = E[:]
            return
        X = sorted(O + E + [C[i]])
        if not has_dissociated(X, 6):
            E.append(C[i]); rec(i + 1, E); E.pop()
        rec(i + 1, E)

    rec(0, [])
    return best[0]


def main(path):
    worst = 0
    fam = 0
    for line in open(path):
        if not line.startswith("LEAF"):
            continue
        depth = int(line.split()[2])
        X = [int(t) for t in re.search(r"point ([0-9,]+)", line).group(1).split(",")]
        if depth != 12:
            fam += 1
            continue
        g = 0
        for x in X:
            g = math.gcd(g, x)
        O = [x // g for x in X]
        assert all(x % 2 for x in O)
        C, nd = candidates(O)
        E = max_E(O, C)
        worst = max(worst, len(E))
        print("O", O, "dissoc5", nd, "|C|", len(C), "maxE", len(E), E, flush=True)
    print("rigid leaves done; max |E| =", worst, "; two-dimensional families skipped:", fam)


if __name__ == "__main__":
    main(sys.argv[1])
