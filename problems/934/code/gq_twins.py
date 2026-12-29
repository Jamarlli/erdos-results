"""Twin construction on the symplectic generalized quadrangle W(q), q prime.
Builds W(q) (points of PG(3,q), totally isotropic lines for x0y1-x1y0+x2y3-x3y2),
finds a spread (SAT exact cover) and a large partial ovoid (pairwise non-collinear points, SAT),
then adds twins:  X_L for each spread line L (adjacent to the points of L), then
X_O for each partial-ovoid point O (adjacent to the lines through O and to X_{L(O)}, L(O) the spread line on O).
Result: max degree q+2, edges (q+2)((q+1)(q^2+1) + p).
Usage: python gq_twins.py q p_target seconds OUTFILE"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

q = int(sys.argv[1]); ptarget = int(sys.argv[2]); secs = float(sys.argv[3]); outf = sys.argv[4]


# finite field GF(q) as integers 0..q-1 with tables (q prime, or q = 9 via GF(3)[i], i^2 = -1)
if q == 9:
    els = [(a, b) for a in range(3) for b in range(3)]
    code = {e: k for k, e in enumerate(els)}
    ADD = [[code[((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)] for y in els] for x in els]
    MUL = [[code[((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)] for y in els] for x in els]
else:
    assert all(q % r for r in range(2, q)), 'q must be prime or 9'
    ADD = [[(x + y) % q for y in range(q)] for x in range(q)]
    MUL = [[(x * y) % q for y in range(q)] for x in range(q)]
NEG = [next(y for y in range(q) if ADD[x][y] == 0) for x in range(q)]
INV = [None] + [next(y for y in range(q) if MUL[x][y] == 1) for x in range(1, q)]


def norm(v):
    for x in v:
        if x:
            iv = INV[x]
            return tuple(MUL[y][iv] for y in v)
    return None


def B(x, y):
    a = ADD[MUL[x[0]][y[1]]][NEG[MUL[x[1]][y[0]]]]
    b = ADD[MUL[x[2]][y[3]]][NEG[MUL[x[3]][y[2]]]]
    return ADD[a][b]


pts = sorted({norm(v) for v in itertools.product(range(q), repeat=4) if any(v)})
pid = {p: i for i, p in enumerate(pts)}
lines = set()
for a in range(len(pts)):
    for b in range(a + 1, len(pts)):
        x, y = pts[a], pts[b]
        if B(x, y) == 0:
            L = frozenset(pid[norm(tuple(ADD[MUL[s_][x[i]]][MUL[t_][y[i]]] for i in range(4)))]
                          for s_ in range(q) for t_ in range(q) if (s_, t_) != (0, 0))
            lines.add(L)
lines = sorted(lines, key=lambda L: sorted(L))
NP, NL = len(pts), len(lines)
assert NP == NL == (q + 1) * (q * q + 1), (NP, NL)
assert all(len(L) == q + 1 for L in lines)
on = [[] for _ in range(NP)]
for j, L in enumerate(lines):
    for p in L:
        on[p].append(j)
assert all(len(o) == q + 1 for o in on)
print('W(%d): %d points, %d lines' % (q, NP, NL), flush=True)

# spread: exact cover of points by lines
pool = IDPool()
s = Cadical153()
for p in range(NP):
    lits = [j + 1 for j in on[p]]
    for cl in CardEnc.equals(lits=lits, bound=1, encoding=EncType.pairwise).clauses:
        s.add_clause(cl)
assert s.solve()
model = s.get_model()
spread = [j for j in range(NL) if model[j] > 0]
assert len(spread) == q * q + 1
s.delete()
print('spread found', len(spread), flush=True)

# partial ovoid: independent set in collinearity graph of size >= ptarget
if ptarget < 0:
    import random
    random.seed(-ptarget)
    coll = [set() for _ in range(NP)]
    for L in lines:
        for a in L:
            coll[a] |= L
    bestov = []
    for rep in range(200):
        order = list(range(NP)); random.shuffle(order)
        ov = []; blocked = set()
        for p_ in order:
            if p_ not in blocked:
                ov.append(p_); blocked |= coll[p_]
        if len(ov) > len(bestov):
            bestov = ov
    print('greedy partial ovoid size', len(bestov), flush=True)
s = Cadical153()
for L in lines:
    lits = [p + 1 for p in L]
    for cl in CardEnc.atmost(lits=lits, bound=1, encoding=EncType.pairwise).clauses:
        s.add_clause(cl)
cnf = CardEnc.atleast(lits=[p + 1 for p in range(NP)], bound=max(ptarget, 1), vpool=IDPool(start_from=NP + 1), encoding=EncType.seqcounter)
for cl in cnf.clauses:
    s.add_clause(cl)
if ptarget >= 0:
    ok = s.solve()
    print('partial ovoid of size >=', ptarget, ':', ok, flush=True)
    if not ok:
        sys.exit(0)
    model = s.get_model()
    ovoid = [p for p in range(NP) if model[p] > 0]
else:
    ovoid = sorted(bestov)
s.delete()
# checks
for a in ovoid:
    for b in ovoid:
        if a < b:
            assert not any(a in L and b in L for L in lines)
spread_of = {}
for j in spread:
    for p in lines[j]:
        spread_of[p] = j
assert len(spread_of) == NP
# vertices: points 0..NP-1, lines NP..NP+NL-1, spread twins, ovoid twins
edges = [(p, NP + j) for j in range(NL) for p in lines[j]]
V = NP + NL
tw_line = {}
for j in spread:
    tw_line[j] = V; V += 1
    for p in lines[j]:
        edges.append((p, tw_line[j]))
for O in ovoid:
    X = V; V += 1
    for j in on[O]:
        edges.append((X, NP + j))
    edges.append((X, tw_line[spread_of[O]]))
deg = [0] * V
for u, v in edges:
    deg[u] += 1; deg[v] += 1
print('V', V, 'E', len(edges), 'maxdeg', max(deg), 'p', len(ovoid), 'formula', (q + 2) * ((q + 1) * (q * q + 1) + len(ovoid)))
with open(outf, 'w') as f:
    f.write('%d %d\n' % (V, len(edges)))
    for u, v in edges:
        f.write('%d %d\n' % (u, v))
with open(outf + '.ovoid', 'w') as f:
    f.write(' '.join(map(str, ovoid)) + '\n')
