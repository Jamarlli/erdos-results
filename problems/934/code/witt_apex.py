"""Try to add one apex X joined to a set S of s vertices of the truncated Witt graph W
(each vertex of W has one spare degree when the degree bound is 16).
Edge XA (A in S) is fine iff every edge of W has an endpoint in S u N(S) u B2(A)
(other paths through X: d(X,C) <= 2 iff C in S u N(S)). Edges at X meet each other at X.
Local search over S minimizing total bad (edge XA, old edge) pairs.
Usage: python witt_apex.py DIR s iters seed"""
import sys, os
import numpy as np

d = sys.argv[1]; s = int(sys.argv[2]); iters = int(sys.argv[3]); rng = np.random.default_rng(int(sys.argv[4]))
D = np.load(os.path.join(d, 'D.npy'))
n = D.shape[0]
toks = open(os.path.join(d, 'witt506.txt')).read().split()
E = np.array(list(map(int, toks[2:])), dtype=np.int64).reshape(-1, 2)
A1 = (D == 1)
B2 = (D <= 2)


def score(S):
    cov = A1[S].any(axis=0)
    cov[S] = True
    tot = 0
    for a in S:
        c = cov | B2[a]
        tot += int((~c[E[:, 0]] & ~c[E[:, 1]]).sum())
    return tot


S = list(rng.choice(n, s, replace=False))
sc = score(S)
best = sc
for it in range(iters):
    i = rng.integers(s)
    v = int(rng.integers(n))
    if v in S:
        continue
    T = S.copy(); T[i] = v
    t = score(T)
    if t <= sc:
        S, sc = T, t
        if sc < best:
            best = sc
            print(it, 'score', sc, flush=True)
        if sc == 0:
            print('FOUND S', sorted(int(x) for x in S)); break
print('final', sc, sorted(int(x) for x in S))
