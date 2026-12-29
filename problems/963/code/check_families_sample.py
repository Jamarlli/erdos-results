"""check_families_sample.py -- consistency check of m5_families.py by direct computation.
For each two-dimensional leaf of (13,5,odd), every odd point q*R1 + p*R2 with 1 <= p, q <= QMAX,
gcd(p, q) = 1: compute C(O) directly; at parameters outside the special set check
|C| <= |F_all|/2 and that every element of C is f(t) for some f in F_all; everywhere compute
the largest E inside C with d(O u E) <= 5 when |C| >= 9 and report the maximum.
usage: check_families_sample.py leaves_file [QMAX=30]
"""
import sys, os, math
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import m5_families as MF


def main(path, qmax):
    for line in open(path):
        if not line.startswith("LEAF") or int(line.split()[2]) != 11:
            continue
        r = MF.analyse(line, 3, 12)
        R1, R2, Fall, spec = r['R1'], r['R2'], r['Fall'], r['spec']
        npts = nspec = 0
        worstE = 0
        for p in range(1, qmax + 1):
            for q in range(1, qmax + 1):
                if math.gcd(p, q) != 1:
                    continue
                v = MF.primitive([q * a + p * b for a, b in zip(R1, R2)])
                if not all(x % 2 for x in v):
                    continue
                npts += 1
                t = Fraction(p, q)
                C = MF.C_direct(v)
                if t in spec:
                    nspec += 1
                else:
                    g = math.gcd(*v) if len(v) > 1 else 1
                    # value of form (a,b) at the primitive point: (q a + p b)/c, c = content of q R1 + p R2
                    c = math.gcd(*[q * a + p * b for a, b in zip(R1, R2)])
                    vals = set()
                    for (a, b) in Fall:
                        w = q * a + p * b
                        assert w % c == 0
                        if w > 0:
                            vals.add(w // c)
                    assert set(C) <= vals, (v, C, sorted(vals))
                    assert len(C) <= len(Fall) // 2
                if len(C) >= 9:
                    E = MF.max_E(v, C)
                    worstE = max(worstE, len(E))
                else:
                    worstE = max(worstE, 0)
        print("family", R1, R2, "| odd points sampled", npts, "(special", nspec, ")",
              "| max |E| where |C| >= 9:", worstE, flush=True)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 30)
