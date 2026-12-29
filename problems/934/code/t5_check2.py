"""Independent checker for Erdos #934 certificates (plain Python, standard library only).

Certificate: first line "N E", then E lines "u v" with 0 <= u, v < N.
Claim checked: G is simple, max degree <= d, and every two edges e, f have an end of f
within distance t-1 of an end of e (so HasFarEdges G t fails and h_t(d) >= E + 1).

Method (different from t5_check.py and check_edges.py): for every vertex v, BFS to radius
t-1 gives the ball B(v); M(v) is the bitmask of edges having an end in B(v). The claim
holds iff for every edge uv the mask M(u) | M(v) contains all E edges.
Usage: python3 t5_check2.py FILE d t     (exit 0 and "PASS" if the claim holds)
"""
import sys


def main():
    path, d, t = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    tok = open(path).read().split()
    N, E = int(tok[0]), int(tok[1])
    if len(tok) != 2 + 2 * E:
        print('FAIL: file has', (len(tok) - 2) / 2, 'edge lines, header says', E)
        return 1
    adj = [set() for _ in range(N)]
    inc = [0] * N  # bitmask of incident edges
    seen = set()
    for i in range(E):
        u, v = int(tok[2 + 2 * i]), int(tok[3 + 2 * i])
        if not (0 <= u < N and 0 <= v < N):
            print('FAIL: vertex out of range', u, v)
            return 1
        if u == v:
            print('FAIL: loop at', u)
            return 1
        key = (min(u, v), max(u, v))
        if key in seen:
            print('FAIL: repeated edge', key)
            return 1
        seen.add(key)
        adj[u].add(v)
        adj[v].add(u)
        inc[u] |= 1 << i
        inc[v] |= 1 << i
    maxdeg = max(len(a) for a in adj)
    if maxdeg > d:
        print('FAIL: max degree', maxdeg, '>', d)
        return 1
    R = t - 1
    M = [0] * N
    for v in range(N):
        level = {v}
        ball = {v}
        for _ in range(R):
            nxt = set()
            for x in level:
                nxt |= adj[x]
            nxt -= ball
            ball |= nxt
            level = nxt
        m = 0
        for x in ball:
            m |= inc[x]
        M[v] = m
    full = (1 << E) - 1
    bad = 0
    for key in seen:
        u, v = key
        if (M[u] | M[v]) != full:
            bad += 1
    degs = {}
    for a in adj:
        degs[len(a)] = degs.get(len(a), 0) + 1
    print('N =', N, 'E =', E, 'degree histogram', dict(sorted(degs.items())), 'd =', d, 't =', t)
    if bad:
        print('FAIL:', bad, 'edges have some edge at distance >= t')
        return 1
    print('PASS: simple, max degree <= %d, no two edges at distance >= %d; so h_%d(%d) >= %d'
          % (d, t, t, d, E + 1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
