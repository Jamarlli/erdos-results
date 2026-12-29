"""m5_leaves_any.py -- the |O| = 13 step of M(5) <= 24 on the leaves of either search program.
Reads LEAF lines of indep2 ("[+8 -9 -10 +11]", 1-based) or ordsearch2 ("[0,..,1,-1,..]") for
(13,5,odd).  Rays: C(O) and the largest E inside C(O) with d(O u E) <= 5 (m5_o13).  Two-dimensional
flats: the parameter analysis of m5_families.  Prints the largest |E| found (a bound for every
odd part of size 13).   usage: m5_leaves_any.py leaves_file
"""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import m5_families as MF
import m5_o13 as MO


def rows_of(line, n=13):
    groups = re.findall(r"\[([^\]]*)\]", line)
    if groups and ',' in groups[0]:
        return [[int(t) for t in g.split(',')] for g in groups]
    return MF.parse_eqs(line, n)


def main(path):
    worst = 0
    counts = {}
    for line in open(path):
        if not line.startswith("LEAF"):
            continue
        rows = rows_of(line)
        basis = MF.kernel(rows, 13)
        dim = len(basis)
        counts[dim] = counts.get(dim, 0) + 1
        if dim == 1:
            v = basis[0]
            if v[0] < 0:
                v = [-x for x in v]
            O = MF.primitive(v)
            assert all(MF.gaps(O)[i] > 0 for i in range(13)), O
            if not all(x % 2 for x in O):
                print("ray without odd point", O)
                continue
            C, nd = MO.candidates(O)
            E = MO.max_E(O, C)
            worst = max(worst, len(E))
            print("ray", O, "|C|", len(C), "maxE", len(E), E, flush=True)
        elif dim == 2:
            r = MF.analyse_rows(rows, 3, 1)      # max E at every odd special t
            b = max(len(r['Fall']) // 2, r['worst'])
            worst = max(worst, b)
            print("family", r['R1'], r['R2'], "| non-special |C| <=", len(r['Fall']) // 2,
                  "| odd special t", r['nodd'], "max |E| there", r['worst'], r['worst_case'],
                  "| family bound", b, flush=True)
        else:
            print("flat of dimension", dim, "-- not handled", flush=True)
            worst = 99
    print("leaves by dimension", counts, "| bound on |E| for |O| = 13:", worst)


if __name__ == "__main__":
    main(sys.argv[1])
