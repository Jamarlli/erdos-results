"""Twins on the truncated Witt graph W (15-regular, diam L(W) = 3), degree bound 16.
Pick I = set of vertices of W with pairwise disjoint neighbourhoods (no two at distance 2 in W;
W is triangle-free so adjacent vertices have no common neighbour). Add a twin X_O for each O in I
(X_O adjacent to N(O)), and the edge X_O X_P for a matching of pairs O ~ P inside I.
Search for large I (max independent set in the distance-2 graph) by randomized greedy + swaps.
Usage: python witt_twins.py DIR iters seed OUTFILE"""
import sys, os, random
import numpy as np

d = sys.argv[1]; iters = int(sys.argv[2]); random.seed(int(sys.argv[3])); outf = sys.argv[4]
D = np.load(os.path.join(d, 'D.npy'))
n = D.shape[0]
conf = [set(np.nonzero(D[v] == 2)[0].tolist()) for v in range(n)]


def greedy(order):
    I = []
    blocked = np.zeros(n, dtype=bool)
    for v in order:
        if not blocked[v]:
            I.append(v); blocked[v] = True
            for w in conf[v]:
                blocked[w] = True
    return I


best = []
order = list(range(n))
for it in range(iters):
    random.shuffle(order)
    I = greedy(order)
    # (1,2)-swap improvement: try removing one vertex and adding two
    improved = True
    while improved:
        improved = False
        Iset = set(I)
        # count conflicts of each outside vertex with I
        cnt = {}
        for v in range(n):
            if v in Iset:
                continue
            c = conf[v] & Iset
            if len(c) == 1:
                cnt.setdefault(next(iter(c)), []).append(v)
        for u, cands in cnt.items():
            # find two non-conflicting candidates
            found = None
            for i in range(len(cands)):
                for j in range(i + 1, len(cands)):
                    if cands[j] not in conf[cands[i]]:
                        found = (cands[i], cands[j]); break
                if found:
                    break
            if found:
                I.remove(u); I += list(found); improved = True
                # greedily extend
                Iset = set(I)
                for v in range(n):
                    if v not in Iset and not (conf[v] & Iset):
                        I.append(v); Iset.add(v)
                break
    if len(I) > len(best):
        best = I[:]
        print(it, 'size', len(best), flush=True)
I = sorted(best)
# sanity: pairwise not at distance 2
assert all(D[a, b] != 2 for a in I for b in I if a != b)
# matching among adjacent pairs in I (greedy)
adjI = [(a, b) for a in I for b in I if a < b and D[a, b] == 1]
matched = set(); M = []
for a, b in adjI:
    if a not in matched and b not in matched:
        M.append((a, b)); matched |= {a, b}
print('I size', len(I), 'adjacent pairs in I', len(adjI), 'matching', len(M))
toks = open(os.path.join(d, 'witt506.txt')).read().split()
E = [(int(toks[2 + 2 * i]), int(toks[3 + 2 * i])) for i in range(int(toks[1]))]
nbr = [[] for _ in range(n)]
for u, v in E:
    nbr[u].append(v); nbr[v].append(u)
twin = {O: n + k for k, O in enumerate(I)}
edges = E[:]
for O in I:
    for a in nbr[O]:
        edges.append((a, twin[O]))
for a, b in M:
    edges.append((twin[a], twin[b]))
N = n + len(I)
with open(outf, 'w') as f:
    f.write('%d %d\n' % (N, len(edges)))
    for u, v in edges:
        f.write('%d %d\n' % (u, v))
print('wrote', outf, 'N', N, 'E', len(edges), 'I', I, 'M', M)
