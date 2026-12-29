"""For the truncated Witt graph W, find non-adjacent pairs (A,B) such that the new edge AB
is within distance 2 (endpoint distance, distances in W) of every edge of W.
Usage: python witt_pairs.py DIR   (reads DIR/witt506.txt, writes DIR/goodpairs.npy)"""
import sys, os
import numpy as np
from collections import deque

d = sys.argv[1]
toks = open(os.path.join(d, 'witt506.txt')).read().split()
n, m = int(toks[0]), int(toks[1])
E = np.array(list(map(int, toks[2:])), dtype=np.int64).reshape(m, 2)
adj = [[] for _ in range(n)]
for u, v in E:
    adj[u].append(v); adj[v].append(u)
D = np.full((n, n), 99, dtype=np.int8)
for s in range(n):
    D[s, s] = 0
    dq = deque([s])
    while dq:
        x = dq.popleft()
        for y in adj[x]:
            if D[s, y] == 99:
                D[s, y] = D[s, x] + 1
                dq.append(y)
print('distance distribution from 0:', np.bincount(D[0]))
U = D > 2  # uncovered by a single vertex
good = []
hist = {}
for a in range(n):
    unc = U[a][None, :] & U  # row b: vertices uncovered by both a and b
    bad = (unc[:, E[:, 0]] & unc[:, E[:, 1]]).sum(axis=1)
    for b in range(a + 1, n):
        if D[a, b] >= 2:
            hist[(int(D[a, b]), int(bad[b]))] = hist.get((int(D[a, b]), int(bad[b])), 0) + 1
            if bad[b] == 0:
                good.append((a, b))
print('pairs by (dist, #bad old edges), first entries:', sorted(hist.items())[:20])
print('good pairs', len(good))
np.save(os.path.join(d, 'goodpairs.npy'), np.array(good, dtype=np.int64))
np.save(os.path.join(d, 'D.npy'), D)
