"""All numerical solutions of the F2222 degree-8 shape {l_p^3 L_p^5}: are they the V4 families?
Prints, for each LM hit, the j-invariant of the 4 special points, and the j-invariants of
the three V4 families (roots of the polynomials in a found by v4_2222_d8.py)."""
import sys
import numpy as np
import mpmath as mp
from orbi_search import Shape, run

def jinv(l):
    return 256 * (l * l - l + 1) ** 3 / (l * l * (l - 1) ** 2)

forms = [((0, 0, 0, 3), (5,)), ((0, 0, 3, 0), (5,)), ((0, 3, 0, 0), (5,)), ((3, 0, 0, 0), (5,))]
sh = Shape('2222', 8, forms)
starts = int(sys.argv[1]) if len(sys.argv) > 1 else 200
hits = run(sh, starts, np.random.default_rng(2026))
print(len(hits), 'hits of', starts)
js = []
for h in hits:
    lam = complex(h['w'][4])
    l = 1 / (1 - lam) if False else -lam      # CR(inf, 0; -1, lam) = -lam / -1 ... = lam/(-1)
    j = jinv(complex(lam / (-1)))
    js.append(j)
    print('  lam = %.10f%+.10fi   j = %.8g%+.8gi' % (lam.real, lam.imag, j.real, j.imag))
fam = {'(+1,-1)': [243, 0, 0, 0, -361, 0, 0, 0, 243],
       '(-1,+1)': [125, 0, 15052, 0, 31854, 0, 15052, 0, 125],
       '(-1,-1)': [125, 0, -15052, 0, 31854, 0, -15052, 0, 125]}
for name, c in fam.items():
    vals = set()
    for a in np.roots(c):
        l = ((a * a - 1) / (a * a + 1)) ** 2
        j = jinv(l)
        vals.add((round(j.real, 4), round(j.imag, 4)))
    print('family', name, 'j =', sorted(vals))
