"""Referee's own check of Case B (min O <= 99) of the |E| = 13 step, using ONLY the pairwise
necessary condition: for o < p in O and every dissociated 4-subset S of E = 2A*,
  p - o in T(S) or p + o in T(S)      (T = ternary sums).
Max clique (networkx) of the compatibility graph on odd numbers in [o, o+100] with o = min O.
Also Case A / far Case B: largest D inside an interval with all differences in T*0 (brute force).
"""
import itertools
import networkx as nx

A = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
E = [2 * a for a in A]

def ok(S):
    s = {0}
    for x in S:
        n = {v + x for v in s}
        if n & s:
            return False
        s |= n
    return True

def tern(S):
    t = {0}
    for x in S:
        t = {v + e * x for v in t for e in (-1, 0, 1)}
    return t

Ts = [tern(S) for S in itertools.combinations(E, 4) if ok(S)]
print("dissociated 4-subsets of 2A*:", len(Ts), "max T:", max(max(T) for T in Ts))

def compat(a, b):
    return all((b - a) in T or (b + a) in T for T in Ts)

best = 0
for o in range(1, 100, 2):
    V = [v for v in range(o, o + 101, 2)]
    V = [v for v in V if v == o or compat(o, v)]
    G = nx.Graph()
    G.add_nodes_from(V)
    for a, b in itertools.combinations(V, 2):
        if compat(a, b):
            G.add_edge(a, b)
    c, w = nx.max_weight_clique(G, weight=None)
    # clique must contain o (o is adjacent to every other vertex of V by construction)
    best = max(best, w)
    if w >= 10:
        print("o", o, "max clique", w, sorted(c))
print("Case B (o <= 99), pairwise condition only: max |O| =", best)

Tstar = set.intersection(*[tern(S) for S in itertools.combinations(A, 4) if ok(S)])
mx = 0
for D in range(1, 1 << 16):
    pts = [i for i in range(16) if D >> i & 1]
    if len(pts) <= mx or pts[0] != 0:
        continue
    if all((b - a) in Tstar for a, b in itertools.combinations(pts, 2)):
        mx = len(pts)
print("largest D in [0,15] with all differences in T*0:", mx)
