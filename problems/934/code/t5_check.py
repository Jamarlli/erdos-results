#!/usr/bin/env python3
"""Independent checker for #934 certificates (Python standard library only).

Usage: python3 t5_check.py EDGEFILE d t
EDGEFILE: first line "N E", then E lines "u v" (0 <= u, v < N).

Checks, from the edge list alone:
  1. no loops and no repeated edges, and exactly E edges;
  2. every vertex has degree <= d;
  3. for every edge e, a multi-source BFS from both ends of e gives dist(x, e)
     for every vertex x; every other edge f must have an end x with
     dist(x, e) <= t-1.  This is exactly "no two edges at distance >= t"
     (Formal Conjectures Erdos934.HasFarEdges G t fails), i.e. diam L(G) <= t.
Prints the edge-distance histogram (the edge distance of e, f is
min over ends of dist), and PASS / FAIL.  Exit code 0 iff PASS.
"""
import sys
from collections import deque


def main():
    path, d, t = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    data = open(path).read().split()
    N, E = int(data[0]), int(data[1])
    vals = [int(x) for x in data[2:]]
    if len(vals) != 2 * E:
        print("FAIL: header says", E, "edges, file has", len(vals) / 2)
        return 1
    edges = []
    seen = set()
    adj = [[] for _ in range(N)]
    for i in range(E):
        u, v = vals[2 * i], vals[2 * i + 1]
        if not (0 <= u < N and 0 <= v < N):
            print("FAIL: vertex out of range", u, v)
            return 1
        if u == v:
            print("FAIL: loop at", u)
            return 1
        key = (min(u, v), max(u, v))
        if key in seen:
            print("FAIL: repeated edge", key)
            return 1
        seen.add(key)
        edges.append(key)
        adj[u].append(v)
        adj[v].append(u)
    maxdeg = max(len(a) for a in adj)
    if maxdeg > d:
        print("FAIL: max degree", maxdeg, "> d =", d)
        return 1
    hist = {}
    worst = 0
    for (a, b) in edges:
        dist = [-1] * N
        dist[a] = dist[b] = 0
        q = deque([a, b])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if dist[y] < 0:
                    dist[y] = dist[x] + 1
                    q.append(y)
        for (u, v) in edges:
            du, dv = dist[u], dist[v]
            if du < 0:
                du = 10 ** 9
            if dv < 0:
                dv = 10 ** 9
            m = min(du, dv)
            hist[m] = hist.get(m, 0) + 1
            if m > worst:
                worst = m
    degs = {}
    for a in adj:
        degs[len(a)] = degs.get(len(a), 0) + 1
    print("N =", N, "E =", E, "degree counts", dict(sorted(degs.items())))
    print("ordered edge-pair distance histogram", dict(sorted(hist.items())))
    print("max edge distance =", worst, "(need <= t-1 =", t - 1, ")")
    if worst <= t - 1:
        print("PASS: max degree <=", d, "and no two edges at distance >=", t,
              "so h_%d(%d) >= %d" % (t, d, E + 1))
        return 0
    print("FAIL: two edges at distance", worst, ">= t =", t)
    return 1


if __name__ == "__main__":
    sys.exit(main())
