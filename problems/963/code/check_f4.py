"""check_f4.py -- independent checker (standard library only, shares no code with the
search) for the certificate data/cert_f4.json proving:

    THEOREM.  Every set of 8 positive odd integers contains a dissociated 5-subset.
    (Equivalently F(4) <= 7.)

Mathematical frame (proved in NOTES.md, elementary):
  Let 0 < x_0 < ... < x_7 be odd with d <= 4.  Then every 5-subset carries a nonzero
  {-1,0,1}-relation.  Its support is even (parity of a sum of odd numbers), is not 2
  (distinct positive numbers), hence is 4.  For a<b<c<d the only sign patterns that
  can vanish on positive increasing numbers are  d = a+b+c  and  a+d = b+c; every
  other pattern has a gap-coefficient vector of constant sign (checked below).
  So: some relation of one of these two types holds inside every 5-subset.

Certificate: a tree.  A node carries a list of relations (its 'path') assumed to hold.
  branch node: a 5-subset T; for every pattern on every 4-subset of T, either
     - it is impossible for increasing positive numbers (constant-sign gap vector), or
     - entry 'child': the child node's path is this path plus the relation, or
     - entry 'farkas' mu: gap(rel) - sum mu_i gap(path_i) is nonzero and of one sign,
       so rel cannot hold together with the path when all gaps are positive.
  leaf node: mu with w = sum mu_i path_i (x-coordinates) integral with odd
     coordinate sum: then w.x = 0 is impossible for all-odd x.
By induction from the leaves, no node's path is satisfiable by an odd increasing
positive 8-tuple in which every 5-subset carries a relation; the root's path is empty.
"""
import json, sys
from fractions import Fraction
from itertools import combinations, product


def xvec(n, U, eps):
    v = [0] * n
    for i, e in zip(U, eps):
        v[i] = e
    return v


def gap(x):
    n = len(x)
    out = [0] * n
    s = 0
    for m in range(n - 1, -1, -1):
        s += x[m]
        out[m] = s
    return out


def one_sign_nonzero(v):
    return any(t != 0 for t in v) and (all(t >= 0 for t in v) or all(t <= 0 for t in v))


def main(path):
    data = json.load(open(path))
    n, k = data["n"], data["k"]
    nodes = {nd["id"]: nd for nd in data["nodes"]}
    assert nodes[0]["path"] == [], "root must assume nothing"
    seen_child = set()
    counts = {"branch": 0, "leaf": 0, "farkas": 0, "child": 0, "trivial": 0}
    for nid, nd in nodes.items():
        P = [(tuple(U), tuple(e)) for U, e in nd["path"]]
        for U, e in P:
            assert len(U) == 4 and all(abs(t) == 1 for t in e)
        Px = [xvec(n, U, e) for U, e in P]
        Pg = [gap(x) for x in Px]
        if nd["type"] == "leaf":
            counts["leaf"] += 1
            mu = [Fraction(s) for s in nd["mu"]]
            assert len(mu) == len(Px)
            w = [sum(mu[i] * Px[i][m] for i in range(len(Px))) for m in range(n)]
            assert all(t.denominator == 1 for t in w), "w not integral"
            assert [int(t) for t in w] == nd["w"]
            assert sum(int(t) for t in w) % 2 == 1, "w has even coordinate sum"
            continue
        assert nd["type"] == "branch", nd["type"]
        counts["branch"] += 1
        T = tuple(nd["T"])
        assert len(T) == k + 1 and len(set(T)) == k + 1 and all(0 <= t < n for t in T)
        entries = {}
        for en in nd["entries"]:
            key = (tuple(en["rel"][0]), tuple(en["rel"][1]))
            assert key not in entries
            entries[key] = en
        # every sign pattern on every 4-subset of T (global sign fixed: last = +1)
        for U in combinations(sorted(T), 4):
            for s in product((1, -1), repeat=3):
                eps = s + (1,)
                g = gap(xvec(n, U, eps))
                key = (U, eps)
                if one_sign_nonzero(g):
                    counts["trivial"] += 1
                    assert key not in entries
                    continue
                assert key in entries, ("pattern not handled", nid, key)
                en = entries[key]
                if "child" in en:
                    c = nodes[en["child"]]
                    cp = [(tuple(U2), tuple(e2)) for U2, e2 in c["path"]]
                    assert cp == P + [key], "child path mismatch"
                    assert en["child"] not in seen_child
                    seen_child.add(en["child"])
                    counts["child"] += 1
                else:
                    mu = [Fraction(t) for t in en["farkas"]]
                    assert len(mu) == len(Pg)
                    lam = [g[m] - sum(mu[i] * Pg[i][m] for i in range(len(Pg))) for m in range(n)]
                    assert one_sign_nonzero(lam), ("bad Farkas certificate", nid, key)
                    counts["farkas"] += 1
        assert len(entries) == sum(1 for U in combinations(sorted(T), 4) for s in product((1, -1), repeat=3)
                                   if not one_sign_nonzero(gap(xvec(n, U, s + (1,)))))
    # every non-root node is somebody's child (tree is connected to the root)
    assert seen_child == set(nodes) - {0}, "dangling nodes"
    print("CERTIFICATE OK:", counts)


if __name__ == "__main__":
    main(sys.argv[1])
