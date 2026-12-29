"""caseB_exact.py -- referee, own code.  Case B of the |E| = 13 case: E = 2A*, O odd, min O = o <= 99,
O inside [o, o+100].  Exact maximum of |O| subject to d(E u O) <= 5.
Incremental exact test with subset-sum bitsets: Q has d <= 5; Q u {c} has d <= 5 iff for every
dissociated 5-subset D of Q, Sigma(D) meets Sigma(D) + c.  Dissociated 4-subsets are kept to
create the new 5-subsets.  Candidates are pre-filtered by the (necessary) pair condition."""
import itertools

A = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
E = [2 * a for a in A]

def sig(S):
    b = 1
    for x in S:
        if b & (b << x):
            return None
        b |= b << x
    return b

def subsets_upto(Q, kmax):
    """dict size -> list of sumset bitsets of dissociated subsets of Q (sizes 0..kmax)"""
    out = {k: [] for k in range(kmax + 1)}
    for k in range(kmax + 1):
        for S in itertools.combinations(Q, k):
            b = sig(S)
            if b is not None:
                out[k].append(b)
    return out

def ternary(S):
    s = {0}
    for x in S:
        s = {v + e * x for v in s for e in (-1, 0, 1)}
    return s
d4E = [S for S in itertools.combinations(E, 4) if sig(S) is not None]
TS = [ternary(S) for S in d4E]
def pair_ok(p, q):
    return all((p - q) in t or (p + q) in t for t in TS)

nodes = 0
def run(o):
    global nodes
    Q = E + [o]
    lev = subsets_upto(Q, 5)
    if any(True for b in lev[5] if False):
        pass
    cand = [p for p in range(o + 2, o + 101, 2) if pair_ok(o, p)]
    best = [[o]]
    def rec(O, lev, cand):
        global nodes
        nodes += 1
        if len(O) > len(best[0]):
            best[0] = list(O)
        for i, c in enumerate(cand):
            if len(O) + len(cand) - i <= len(best[0]):
                return
            # exact test of adding c
            if any((b & (b << c)) == 0 for b in lev[5]):
                continue
            new = {k: list(lev[k]) for k in lev}
            for k in range(4, -1, -1):
                for b in lev[k]:
                    if (b & (b << c)) == 0:
                        new[k + 1].append(b | (b << c))
            rest = [x for x in cand[i + 1:] if pair_ok(c, x)]
            rec(O + [c], new, rest)
    rec([o], lev, cand)
    return best[0]

overall = []
for o in range(1, 100, 2):
    b = run(o)
    overall.append((len(b), o, b))
mx = max(overall)
print("exact Case B: max |O| =", mx[0], "attained e.g. at o =", mx[1], mx[2], "| nodes", nodes)
print("per o (o: max):", " ".join("%d:%d" % (o, l) for l, o, _ in overall))
