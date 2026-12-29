"""Is there a set of k vertices of the truncated Witt graph pairwise not at distance 2? (SAT)
Usage: python witt_maxI.py DIR k"""
import sys, os
import numpy as np
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

D = np.load(os.path.join(sys.argv[1], 'D.npy')); k = int(sys.argv[2])
n = D.shape[0]
s = Cadical153()
for a in range(n):
    for b in range(a + 1, n):
        if D[a, b] == 2:
            s.add_clause([-(a + 1), -(b + 1)])
s.add_clause([1])  # vertex-transitive: wlog vertex 0 is in the set
for cl in CardEnc.atleast(lits=list(range(1, n + 1)), bound=k, vpool=IDPool(start_from=n + 1), encoding=EncType.seqcounter).clauses:
    s.add_clause(cl)
r = s.solve()
print('k =', k, 'satisfiable:', r)
if r:
    m = s.get_model(); print([v for v in range(n) if m[v] > 0])
