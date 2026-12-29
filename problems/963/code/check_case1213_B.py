"""check_case1213_B.py -- second implementation of Case B of m5_case1213.py (no shared code, no
bitset DFS).  E = 2A*, O odd with min O = o <= 99, every element <= o + 100.
Q = E u O has no dissociated 6-subset iff every new element c lies in
    Cand(Q) = intersection over dissociated 5-subsets D of Q of T(D)
(T = ternary sums; if D is dissociated, D u {c} is dependent iff c in T(D)).  Cand is updated
with the dissociated 4-subsets D' of Q: D' u {c} dissociated iff c not in T(D'), and then
x in T(D' u {c}) iff x, x - c or x + c lies in T(D').
Branch and bound for the largest O; prints the maximum size and all maximum sets.
"""
import itertools, sys

A = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
E = [2 * a for a in A]


def T(D):
    s = {0}
    for x in D:
        s = {v + e * x for v in s for e in (-1, 0, 1)}
    return s


def is_dissoc(D):
    sums = {0}
    for x in D:
        new = {v + x for v in sums}
        if new & sums:
            return False
        sums |= new
    return True


best = [0, []]
nodes = [0]


def rec(O, Q, d4, cand):
    """Q = E + O; d4 = list of (D', T(D')) for dissociated 4-subsets of Q; cand = sorted odd
    candidates > max(O) that keep d <= 5 when added."""
    nodes[0] += 1
    if len(O) > best[0]:
        best[0], best[1] = len(O), [O[:]]
    elif len(O) == best[0]:
        best[1].append(O[:])
    for i, c in enumerate(cand):
        if len(O) + 1 + (len(cand) - i - 1) < best[0]:
            return
        rest = cand[i + 1:]
        # dissociated 5-subsets containing c: D' u {c}
        newT = [(Dp, Tp) for (Dp, Tp) in d4 if c not in Tp]
        rest2 = [x for x in rest if all((x in Tp) or (x - c in Tp) or (x + c in Tp) for (Dp, Tp) in newT)]
        # new dissociated 4-subsets: 3-subsets of Q with c
        add = []
        for D3 in itertools.combinations(Q, 3):
            D = D3 + (c,)
            if is_dissoc(D):
                add.append((D, T(D)))
        rec(O + [c], Q + [c], d4 + add, rest2)


def main(maxo=99):
    tot = []
    for o in range(1, maxo + 1, 2):
        Q = E + [o]
        d4 = [(D, T(D)) for D in itertools.combinations(Q, 4) if is_dissoc(D)]
        d5 = [D for D in itertools.combinations(Q, 5) if is_dissoc(D)]
        cand = [x for x in range(o + 2, o + 101, 2) if all(x in T(D) for D in d5)]
        best[0], best[1] = 0, []
        rec([o], Q, d4, cand)
        tot.append((best[0], o))
        print("o", o, "max |O|", best[0], "number of maximum sets", len(best[1]), best[1][:3], flush=True)
    print("overall max |O| =", max(tot), "| nodes", nodes[0])


def tstar():
    """T*0 = intersection of T(S0) over the dissociated 4-subsets S0 of A* (own routines)"""
    d4 = [S for S in itertools.combinations(A, 4) if is_dissoc(S)]
    Ts = set.intersection(*[T(S) for S in d4])
    print("dissociated 4-subsets of A*:", len(d4), "| T*0 =", sorted(Ts))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "tstar":
        tstar()
    else:
        main(int(sys.argv[1]) if len(sys.argv) > 1 else 99)
