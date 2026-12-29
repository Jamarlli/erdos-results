"""Add apex vertices to a bipartite graph G whose every point-type/line-type pair is at distance <= 3
(so diam L(G) <= 4). An apex X joined to a set A of unsaturated vertices of one colour class keeps
diam L <= 4 against all old edges; two apexes with sets A, B are compatible if
A is within distance 2 of B or B is within distance 2 of A (distances in G; elementwise: every a in A has
some b in B with d(a,b) <= 2, or vice versa). Local search for a partition of the unsaturated
vertices of the chosen colour into groups of size <= d.
Usage: python apex_pack.py EDGEFILE d colour_of_vertex0(0|1: which class gets apexes; 1 = class NOT containing vertex 0)
       ngroups iters seed OUTFILE"""
import sys, random
from collections import deque
import numpy as np

path, d, side, ng, iters, seed, outf = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
random.seed(seed)
toks = open(path).read().split()
N, M = int(toks[0]), int(toks[1])
E = [(int(toks[2 + 2 * i]), int(toks[3 + 2 * i])) for i in range(M)]
adj = [[] for _ in range(N)]
for u, v in E:
    adj[u].append(v); adj[v].append(u)
col = [-1] * N; col[0] = 0
dq = deque([0])
while dq:
    x = dq.popleft()
    for y in adj[x]:
        if col[y] < 0:
            col[y] = 1 - col[x]; dq.append(y)
        else:
            assert col[y] != col[x], 'not bipartite'
U = [v for v in range(N) if col[v] == side and len(adj[v]) < d]
spare = {v: d - len(adj[v]) for v in U}
print('unsaturated in chosen class:', len(U), 'spare total', sum(spare.values()))
assert all(s == 1 for s in spare.values())
# distance <= 2 relation among U
idx = {v: i for i, v in enumerate(U)}
n = len(U)
near = np.zeros((n, n), dtype=bool)
for v in U:
    seen = {v}
    for y in adj[v]:
        for z in adj[y]:
            seen.add(z)
    for z in seen:
        if z in idx:
            near[idx[v], idx[z]] = True


def compat(A, B):
    if not A or not B:
        return True
    a = np.array(A); b = np.array(B)
    sub = near[np.ix_(a, b)]
    return sub.any(axis=0).all() or sub.any(axis=1).all()


order = list(range(n)); random.shuffle(order)
groups = [order[i::ng] for i in range(ng)]
assert all(len(g) <= d for g in groups)
inc = np.zeros((ng, ng), dtype=bool)
for i in range(ng):
    for j in range(i):
        inc[i, j] = inc[j, i] = not compat(groups[i], groups[j])
pen = int(inc.sum()) // 2
print('initial penalty', pen, flush=True)


def row(i):
    r = np.zeros(ng, dtype=bool)
    for j in range(ng):
        if j != i:
            r[j] = not compat(groups[i], groups[j])
    return r


for it in range(iters):
    if pen == 0:
        break
    # pick a group involved in a conflict
    bad = np.nonzero(inc.any(axis=1))[0]
    i = int(random.choice(bad)); j = random.randrange(ng)
    if i == j or not groups[i] or not groups[j]:
        continue
    a = random.randrange(len(groups[i])); b = random.randrange(len(groups[j]))
    groups[i][a], groups[j][b] = groups[j][b], groups[i][a]
    ri, rj = row(i), row(j)
    old = inc.copy()
    inc[i, :] = ri; inc[:, i] = ri; inc[j, :] = rj; inc[:, j] = rj
    p2 = int(inc.sum()) // 2
    if p2 <= pen or random.random() < 0.01:
        pen = p2
    else:
        groups[i][a], groups[j][b] = groups[j][b], groups[i][a]
        inc = old
    if it % 2000 == 0:
        print(it, 'penalty', pen, flush=True)
print('penalty', pen)
if pen == 0:
    edges = E[:]
    V = N
    for g in groups:
        X = V; V += 1
        for i in g:
            edges.append((U[i], X))
    with open(outf, 'w') as f:
        f.write('%d %d\n' % (V, len(edges)))
        for u, v in edges:
            f.write('%d %d\n' % (u, v))
    print('wrote', outf, 'N', V, 'E', len(edges))
