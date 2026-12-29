"""leafcheck.py -- read LEAF lines printed by ordsearch.c (equations in x-coordinates)
and decide exactly whether the leaf flat contains an all-odd integer point
(Z-kernel basis + F2 elimination, as in ordsearch.py).  Also prints a rational
generic point when the flat is one-dimensional."""
import sys, re, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ordsearch import int_kernel_basis, has_all_odd_vector


def main(path):
    tot = odd = 0
    for line in open(path):
        if not line.startswith("LEAF"):
            continue
        rows = [[int(t) for t in grp.split(",")] for grp in re.findall(r"\[([^\]]*)\]", line)]
        n = len(rows[0])
        kb = int_kernel_basis(rows, n)
        ok = has_all_odd_vector(kb, n)
        tot += 1
        odd += ok
        info = ""
        if len(kb) == 1:
            v = kb[0]
            if v[-1] < 0:
                v = [-x for x in v]
            info = "point " + str(v)
        print("leaf %d: dim %d %s %s" % (tot, len(kb), "ODD-REALISABLE" if ok else "not odd", info))
    print("leaves %d, odd-realisable %d" % (tot, odd))


if __name__ == "__main__":
    main(sys.argv[1])
