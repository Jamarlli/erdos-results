"""p24_unique.py -- for O = {1,3,...,21,25,27} (the only 13-element odd part with 11 admissible even elements) list all 11-subsets E of C(O) with d(O u E) <= 5."""
import sys, itertools
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import m5_o13 as MO
from dfast import has_dissociated, d_witness
O = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 27]
C, nd = MO.candidates(O)
print("C", C, len(C))
sols = [E for E in itertools.combinations(C, 11) if not has_dissociated(sorted(O + list(E)), 6)]
print("11-subsets E of C with d(O+E) <= 5:", sols)
for E in sols:
    print("d =", d_witness(O + list(E)))
