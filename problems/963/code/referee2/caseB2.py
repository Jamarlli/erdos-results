"""caseB2.py -- second referee: case |E| = 13 (E = 2A*), Case B with o = min O <= 99.
Largest set O of odd integers, min O = o <= 99, O inside [o, o+100], with d(2A* u O) <= 5.
Own code: pair condition as a necessary filter (derived independently), exact d-test
(no dissociated 6-subset containing the new element) at every extension, branch and bound.
Also reports the maximum under the pair condition alone (to show the exact test matters)."""
import itertools, sys

ASTAR = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
E = [2 * a for a in ASTAR]


def is_dissociated(S):
    sums = set()
    for m in range(1 << len(S)):
        s = sum(S[i] for i in range(len(S)) if m >> i & 1)
        if s in sums:
            return False
        sums.add(s)
    return True


TS = []
for S in itertools.combinations(ASTAR, 4):
    if is_dissociated(S):
        TS.append({sum(a * b for a, b in zip(e, S)) for e in itertools.product((-1, 0, 1), repeat=4)})


def pair_ok(o, p):
    a, b = (p - o) // 2, (p + o) // 2
    return all((a in T) or (-a in T) or (b in T) for T in TS)


def creates6(cur, y):
    """is there a dissociated 6-subset of cur u {y} containing y?"""
    X = sorted(cur)
    n = len(X)

    def rec(start, sums, cnt):
        if cnt == 6:
            return True
        for i in range(start, n - (6 - cnt) + 1):
            sh = sums << X[i]
            if sums & sh == 0 and rec(i + 1, sums | sh, cnt + 1):
                return True
        return False

    return rec(0, 1 | (1 << y), 1)


best_all = (0, None)
best_pair = (0, None)
per_o = {}
for o in range(1, 100, 2):
    cand = [p for p in range(o + 2, o + 101, 2) if pair_ok(o, p)]
    cand = [p for p in cand if not creates6(E + [o], p)]
    adj = {p: {q for q in cand if q != p and pair_ok(min(p, q), max(p, q))} for p in cand}
    # pair-only maximum clique (greedy bound search)
    bestp = [1, [o]]

    def clique(cur, rest):
        if len(cur) > bestp[0]:
            bestp[0], bestp[1] = len(cur), cur[:]
        if len(cur) + len(rest) <= bestp[0]:
            return
        for i, p in enumerate(rest):
            clique(cur + [p], [q for q in rest[i + 1:] if q in adj[p]])

    clique([o], cand)
    bestx = [1, [o]]

    def ext(cur, rest):
        if len(cur) > bestx[0]:
            bestx[0], bestx[1] = len(cur), cur[:]
        if len(cur) + len(rest) <= bestx[0]:
            return
        for i, p in enumerate(rest):
            if creates6(E + cur, p):
                continue
            ext(cur + [p], [q for q in rest[i + 1:] if q in adj[p]])

    ext([o], cand)
    per_o[o] = (bestx[0], bestp[0])
    if bestx[0] > best_all[0]:
        best_all = (bestx[0], bestx[1])
    if bestp[0] > best_pair[0]:
        best_pair = (bestp[0], bestp[1])
print("exact: max |O| =", best_all[0], best_all[1])
print("pair condition only: max |O| =", best_pair[0], best_pair[1])
print("per o (exact, pair-only):", " ".join(f"{o}:{a},{b}" for o, (a, b) in per_o.items()))
X = E + best_all[1]
print("check: |2A* u O| =", len(set(X)))
