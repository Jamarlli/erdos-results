"""verify_indep_leaves.py FILE K MODE -- check every 'LEAF ... point x1,...,xn' line printed by
indep.c: the point must be strictly increasing and positive, all odd in mode o, and must have
no dissociated (K+1)-subset (exact check with dfast.has_dissociated; for n <= 12 also the plain
brute force dcheck.d).  Prints the distinct points up to scaling (divided by their gcd)."""
import math, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dfast import has_dissociated
from dcheck import d as d_brute


def main(path, k, mode):
    bad = 0
    pts = set()
    tot = 0
    for line in open(path):
        if not line.startswith("LEAF"):
            continue
        tot += 1
        m = re.search(r"point ([0-9,\-]+)", line)
        X = [int(t) for t in m.group(1).split(",")]
        ok = all(X[i] > (X[i - 1] if i else 0) for i in range(len(X)))
        if mode == "o":
            ok = ok and all(x % 2 == 1 for x in X)
        if ok and has_dissociated(X, k + 1):
            ok = False
        if ok and len(X) <= 12 and d_brute(X) > k:
            ok = False
        if not ok:
            bad += 1
            print("BAD LEAF", X)
        g = 0
        for x in X:
            g = math.gcd(g, x)
        pts.add(tuple(x // g for x in X))
    print("leaves %d, bad %d, distinct primitive points %d" % (tot, bad, len(pts)))
    for p in sorted(pts)[:20]:
        print("  ", p)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), sys.argv[3])
