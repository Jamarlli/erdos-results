"""Greedy apex surgery on a certificate graph (keeps Delta <= d and diam L <= t).
One apex step: delete a matching a1b1, ..., akbk (k = floor(d/2)) and add a new vertex X
joined to all 2k ends: +k edges, degrees of old vertices unchanged, deg X = 2k.
After the apexes, try to join pairs of vertices of degree < d (e.g. two apexes) by an edge.
Every accepted step is checked by a full edge-distance test.
Usage: python t5_apex.py IN OUT d t tries seed
"""
import sys, random
from collections import deque


def far_ok(N, edges, t):
    adj = [[] for _ in range(N)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    E = list(edges)
    for a, b in E:
        dist = [-1] * N
        dist[a] = dist[b] = 0
        dq = deque([a, b])
        while dq:
            x = dq.popleft()
            if dist[x] >= t - 1:
                continue
            for y in adj[x]:
                if dist[y] < 0:
                    dist[y] = dist[x] + 1
                    dq.append(y)
        for u, v in E:
            if dist[u] < 0 and dist[v] < 0:
                return False
    return True


def main():
    fin, fout, d, t, tries, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    rnd = random.Random(seed)
    tok = open(fin).read().split()
    N, E = int(tok[0]), int(tok[1])
    edges = set()
    for i in range(E):
        u, v = int(tok[2 + 2 * i]), int(tok[3 + 2 * i])
        edges.add((min(u, v), max(u, v)))
    k = d // 2
    fails = 0
    while fails < tries:
        el = sorted(edges)
        pick = rnd.sample(el, k)
        ends = [x for e in pick for x in e]
        if len(set(ends)) != 2 * k:
            continue
        X = N
        new = set(edges) - set(pick)
        for x in ends:
            new.add((x, X))
        if far_ok(N + 1, new, t):
            edges, N = new, N + 1
            print('apex accepted, N =', N, 'E =', len(edges), flush=True)
            fails = 0
        else:
            fails += 1
    deg = [0] * N
    for u, v in edges:
        deg[u] += 1; deg[v] += 1
    low = [x for x in range(N) if deg[x] < d]
    rnd.shuffle(low)
    for i in range(len(low)):
        for j in range(i + 1, len(low)):
            a, b = low[i], low[j]
            if deg[a] < d and deg[b] < d and (min(a, b), max(a, b)) not in edges:
                # old pairs only get closer, but the new edge itself must be near every edge
                if far_ok(N, edges | {(min(a, b), max(a, b))}, t):
                    edges.add((min(a, b), max(a, b)))
                    deg[a] += 1; deg[b] += 1
                    print('joined', a, b, 'E =', len(edges), flush=True)
    assert far_ok(N, edges, t) and max(deg) <= d
    with open(fout, 'w') as f:
        f.write('%d %d\n' % (N, len(edges)))
        for u, v in sorted(edges):
            f.write('%d %d\n' % (u, v))
    print('final N =', N, 'E =', len(edges))


if __name__ == '__main__':
    main()
