"""elem_checks.py -- referee recomputation (own code) of the elementary finite facts used in the
M(5) case analysis:  C(O14), T*0 (ternary sums common to all dissociated 4-subsets of A*), the
difference-set bound used in Case A / Case B(o > 100), and Case B with min O <= 99 (max clique
in the exact pair-compatibility graph, which is a NECESSARY condition, so it gives an upper bound).
Dissociation is tested with subset-sum bitsets (positive integers only)."""
import itertools, sys

def dissociated(S):
    bits = 1
    for x in S:
        if bits & (bits << x):
            return False
        bits |= bits << x
    return True

def signed_values(S, sizes):
    out = set()
    for k in sizes:
        for sub in itertools.combinations(S, k):
            for eps in itertools.product((1, -1), repeat=k):
                v = sum(e * x for e, x in zip(eps, sub))
                if v > 0:
                    out.add(v)
    return out

def ternary(S):
    out = set()
    for eps in itertools.product((1, 0, -1), repeat=len(S)):
        out.add(sum(e * x for e, x in zip(eps, S)))
    return out

O14 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]
Astar = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]

# 1. C(O14)
diss5 = [S for S in itertools.combinations(O14, 5) if dissociated(S)]
C = None
for S in diss5:
    V = signed_values(S, (2, 4))
    C = V if C is None else C & V
print("O14: dissociated 5-subsets", len(diss5), "C(O14) =", sorted(C))

# 2. T*0
diss4 = [S for S in itertools.combinations(Astar, 4) if dissociated(S)]
T = None
for S in diss4:
    V = ternary(S)
    T = V if T is None else T & V
print("A*: dissociated 4-subsets", len(diss4), "T*0 =", sorted(T))
Tpos = sorted(t for t in T if t > 0)

# 3. largest D subset of Z with all differences in T*0 (WLOG min D = 0, so D in [0, 15])
best = []
def grow(D, cand):
    global best
    if len(D) > len(best):
        best = list(D)
    for i, c in enumerate(cand):
        if len(D) + len(cand) - i <= len(best):
            return
        grow(D + [c], [d for d in cand[i + 1:] if (d - c) in T])
grow([0], [c for c in range(1, 16) if c in T])
print("max |D| with differences in T*0:", len(best), best)

# 4. Case B, E = 2A*, min O = o <= 99, O odd in [o, o+100]; pair condition for every dissociated
#    4-subset S of E:  p-q in T(S) or p+q in T(S).
TS = [ternary([2 * x for x in S]) for S in diss4]
def compat(p, q):
    return all(((p - q) in t) or ((p + q) in t) for t in TS)
overall = 0; arg = None
for o in range(1, 100, 2):
    cand = [p for p in range(o + 2, o + 101, 2) if compat(o, p)]
    adj = {p: set(q for q in cand if q != p and compat(p, q)) for p in cand}
    # simple B&B max clique
    bestset = [[]]
    def bb(Cl, P):
        if len(Cl) > len(bestset[0]):
            bestset[0] = list(Cl)
        P = sorted(P)
        for i, v in enumerate(P):
            if len(Cl) + len(P) - i <= len(bestset[0]):
                return
            bb(Cl + [v], [w for w in P[i + 1:] if w in adj[v]])
    bb([], cand)
    size = 1 + len(bestset[0])
    if size > overall:
        overall = size; arg = [o] + bestset[0]
print("Case B (o <= 99): max |O| under the pair condition =", overall, "e.g.", arg)
# exact d check of that example together with 2A*
ex = sorted(set(arg) | set(2 * x for x in Astar))
print("  example with 2A*:", ex)
