"""Greedily add partial twins to a graph G with diam L(G) <= t and degree bound d.
For a vertex O, the new vertex X is joined to S = {A in N(O) : deg(A) < d} (needs |S| >= kmin).
The new edges XA are checked exactly against every edge of the current graph
(BFS from {X, A} in the graph with X added, depth t-1); edges among old vertices only get closer.
Usage: python partial_twins.py EDGEFILE d t kmin seed OUTFILE"""
import sys, random
from collections import deque

path, d, t, kmin, seed, outf = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
random.seed(seed)
toks = open(path).read().split()
N, M = int(toks[0]), int(toks[1])
edges = [(int(toks[2 + 2 * i]), int(toks[3 + 2 * i])) for i in range(M)]
adj = [set() for _ in range(N)]
for u, v in edges:
    adj[u].add(v); adj[v].add(u)


def ok_new(X, S):
    # add X temporarily
    adj.append(set(S))
    for a in S:
        adj[a].add(X)
    good = True
    R = t - 1
    for a in S:
        dist = {X: 0, a: 0}
        dq = deque([X, a])
        while dq:
            x = dq.popleft()
            if dist[x] == R:
                continue
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1; dq.append(y)
        for (u, v) in edges:
            if u not in dist and v not in dist:
                good = False; break
        if not good:
            break
    if not good:
        for a in S:
            adj[a].discard(X)
        adj.pop()
    return good


order = list(range(N)); random.shuffle(order)
added = 0
for O in order:
    S = [a for a in adj[O] if len(adj[a]) < d]
    if len(S) < kmin:
        continue
    X = len(adj)
    if ok_new(X, S):
        for a in S:
            edges.append((a, X))
        added += 1
        print('added partial twin of', O, 'size', len(S), 'total edges', len(edges), flush=True)
with open(outf, 'w') as f:
    f.write('%d %d\n' % (len(adj), len(edges)))
    for u, v in edges:
        f.write('%d %d\n' % (u, v))
print('wrote', outf, 'N', len(adj), 'E', len(edges))
