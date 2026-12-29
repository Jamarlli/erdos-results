#!/usr/bin/env python3
"""Independent checker (Python standard library only).

Usage: python3 check_edges.py EDGEFILE d t
EDGEFILE: first line "N E", then E lines "u v" with 0 <= u, v < N.
Checks: no loops, no repeated edges, every degree <= d, the stated edge count,
and that any two edges have endpoints at graph distance <= t-1
(equivalently diam L(G) <= t, i.e. G has no two edges at distance >= t in the
sense of Erdos #934 / Formal Conjectures HasFarEdges).
Method: for every vertex x, a truncated BFS gives the set B(x) of vertices at
distance <= t-1 from x (as a Python integer bitmask). For each edge uv, let
C = V minus (B(u) u B(v)), the vertices at distance >= t from both u and v.
An edge f is at distance >= t from uv iff both ends of f lie in C, so we check
that C spans no edge: adj(x) & C == 0 for every x in C.
Also reports the largest endpoint distance over all pairs of edges.
Exit code 0 iff PASS.
"""
import sys
from collections import deque


def main():
    path, d, t = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with open(path) as fh:
        toks = fh.read().split()
    N, E = int(toks[0]), int(toks[1])
    nums = list(map(int, toks[2:]))
    if len(nums) != 2 * E:
        print('FAIL: edge count in header does not match file'); sys.exit(1)
    edges = [(nums[2 * i], nums[2 * i + 1]) for i in range(E)]
    adj = [[] for _ in range(N)]
    seen = set()
    for u, v in edges:
        if not (0 <= u < N and 0 <= v < N):
            print('FAIL: vertex out of range', u, v); sys.exit(1)
        if u == v:
            print('FAIL: loop at', u); sys.exit(1)
        key = (min(u, v), max(u, v))
        if key in seen:
            print('FAIL: repeated edge', key); sys.exit(1)
        seen.add(key)
        adj[u].append(v); adj[v].append(u)
    maxdeg = max(len(a) for a in adj)
    if maxdeg > d:
        print('FAIL: max degree', maxdeg, '>', d); sys.exit(1)
    adjmask = [0] * N
    for x in range(N):
        m = 0
        for y in adj[x]:
            m |= 1 << y
        adjmask[x] = m
    # balls of radius r = 0..t-1 for each vertex, by truncated BFS
    R = t - 1
    ball = [None] * N        # radius R
    ball_prev = [None] * N   # radius R-1 (to measure the worst distance exactly)
    for s in range(N):
        dist = {s: 0}
        dq = deque([s])
        while dq:
            x = dq.popleft()
            if dist[x] == R:
                continue
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1
                    dq.append(y)
        m = 0; mp = 0
        for y, dy in dist.items():
            m |= 1 << y
            if dy <= R - 1:
                mp |= 1 << y
        ball[s] = m; ball_prev[s] = mp
    full = (1 << N) - 1
    tight = 0  # number of edge pairs (ordered) at endpoint distance exactly t-1
    for (u, v) in edges:
        C = full & ~(ball[u] | ball[v])
        x_iter = C
        while x_iter:
            low = x_iter & -x_iter
            x = low.bit_length() - 1
            if adjmask[x] & C:
                y = (adjmask[x] & C).bit_length() - 1
                print('FAIL: edges', (u, v), (x, y), 'are at distance >=', t); sys.exit(1)
            x_iter ^= low
    # exact maximum of endpoint distances: is there a pair at distance exactly t-1?
    worst = R
    found_tight = False
    for (u, v) in edges:
        C = full & ~(ball_prev[u] | ball_prev[v])
        x_iter = C
        while x_iter and not found_tight:
            low = x_iter & -x_iter
            x = low.bit_length() - 1
            if adjmask[x] & C:
                found_tight = True
            x_iter ^= low
        if found_tight:
            break
    if not found_tight:
        worst = R - 1
    rel = '=' if found_tight else '<='
    print('PASS: N=%d E=%d maxdeg=%d; max endpoint distance over pairs of edges %s %d '
          '(so diam L(G) %s %d); certifies h_%d(%d) >= %d' % (N, E, maxdeg, rel, worst, rel, worst + 1, t, d, E + 1))


if __name__ == '__main__':
    main()
