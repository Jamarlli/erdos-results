"""Add many apex vertices to the truncated Witt graph W (degree bound 16).
Candidate apex: an octad O containing oo, the 30 octads inside Q = Omega minus O (affine 3-flats of AG(4,2)),
a point z of Q; S = the 15 of those avoiding z ('avoid') or the 15 containing z ('contain').
Sufficient conditions checked with distances in W only (adding vertices/edges only shortens distances):
 (1) every edge CD of W has an endpoint in N[S] u B2(A) for each A in S   (edge XA vs old edges)
 (2) for two apexes X,Y with sets S,T (disjoint): for all A in S, B in T:
     d_W(A,B) <= 2 or B in N[S] or A in N[T]                              (edge XA vs edge YB)
Greedy random packing; writes the best edge list found.
Usage: python witt_multi.py DIR restarts seed OUTFILE"""
import sys, os, random
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from witt import golay_octads

d = sys.argv[1]; restarts = int(sys.argv[2]); random.seed(int(sys.argv[3])); outf = sys.argv[4]
D = np.load(os.path.join(d, 'D.npy'))
octs = golay_octads()
INF = 23
W = [o for o in octs if not (o >> INF & 1)]
idx = {o: i for i, o in enumerate(W)}
n = len(W)
toks = open(os.path.join(d, 'witt506.txt')).read().split()
E = np.array(list(map(int, toks[2:])), dtype=np.int64).reshape(-1, 2)
A1 = D == 1
B2 = D <= 2
FULL = (1 << 24) - 1


def single_ok(S):
    cov = A1[S].any(axis=0); cov[S] = True
    for a in S:
        c = cov | B2[a]
        if (~c[E[:, 0]] & ~c[E[:, 1]]).any():
            return False
    return True


cands = []
for O in octs:
    if not (O >> INF & 1):
        continue
    Q = FULL & ~O
    inside = [idx[o] for o in W if o & O == 0]
    assert len(inside) == 30
    for z in range(24):
        if not (Q >> z & 1):
            continue
        av = [i for i in inside if not (W[i] >> z & 1)]
        co = [i for i in inside if (W[i] >> z & 1)]
        cands.append(('avoid', O, z, av))
        cands.append(('contain', O, z, co))
print('candidates', len(cands), flush=True)
# validate one of each type (all of a type are equivalent under M23 for 'avoid'; check a sample of both)
ok_avoid = all(single_ok(c[3]) for c in cands[:64] if c[0] == 'avoid')
ok_contain = [single_ok(c[3]) for c in cands[:64] if c[0] == 'contain']
print('avoid ok (sample):', ok_avoid, ' contain ok (sample):', sum(ok_contain), '/', len(ok_contain), flush=True)
pool = [c for c in cands if c[0] == 'avoid'] + ([c for c in cands if c[0] == 'contain'] if all(ok_contain) else [])
covs = {}


def cov_of(c):
    key = (c[0], c[1], c[2])
    if key not in covs:
        cv = A1[c[3]].any(axis=0); cv[c[3]] = True
        covs[key] = cv
    return covs[key]


def compat(c1, c2):
    S, T = c1[3], c2[3]
    if set(S) & set(T):
        return False
    cs, ct = cov_of(c1), cov_of(c2)
    M = B2[np.ix_(S, T)] | cs[T][None, :] | ct[S][:, None]
    return bool(M.all())


best = []
for r in range(restarts):
    order = pool[:]
    random.shuffle(order)
    chosen = []
    used = set()
    for c in order:
        if used & set(c[3]):
            continue
        if all(compat(c, x) for x in chosen):
            if single_ok(c[3]):
                chosen.append(c); used |= set(c[3])
    print('restart', r, 'apexes', len(chosen), 'new edges', sum(len(c[3]) for c in chosen), flush=True)
    if len(chosen) > len(best):
        best = chosen
# write graph
edges = [tuple(map(int, e)) for e in E]
for j, c in enumerate(best):
    X = n + j
    for a in c[3]:
        edges.append((a, X))
N = n + len(best)
with open(outf, 'w') as f:
    f.write('%d %d\n' % (N, len(edges)))
    for u, v in edges:
        f.write('%d %d\n' % (u, v))
print('wrote', outf, 'N', N, 'E', len(edges))
