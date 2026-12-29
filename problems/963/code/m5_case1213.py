"""m5_case1213.py -- the last case of M(5) <= 24: P = O u E primitive with d(P) <= 5,
|O| = 12 odd, |E| = 13 even.  Then d(E) <= 4, so E = 2s*A* (A* = {1..10,12,13,15}, unique
13-set with d <= 4 up to dilation; 1 in A* and E even force 2s integer even).

For a dissociated 4-subset S of E and o != p in O, S u {o} and S u {p} are dissociated
(parity), so the 6-set S u {o,p} has a relation using o and p:  p - o in T(S) or p + o in T(S),
T(S) = { sum eps_x x : eps in {-1,0,1}^S }.   Put U = O/(2s), u0 = min U.

Case A (2 u0 not an integer).  For u in U exactly one of u - u0, u + u0 is an integer, so
U = (u0 + Ap) u (-u0 + B) with Ap, B integer sets, 0 in Ap, and
  Ap - Ap, B - B, Ap + B, Ap, B  inside  Tst = intersection of T(S0), S0 dissociated 4-subsets of A*,
  B > 2 u0 > 0,  |Ap| + |B| = 12.
For each such (Ap, B) the relations of A* u (u0 + Ap) u (-u0 + B) are affine in u0: check a
generic u0 (denominator a prime > 6) and, if that has a dissociated 6-subset Y, every root u0 of
a relation of Y.
Case B (2 u0 integer).  Then every element of O is divisible by s; dividing by s (odd):
s = 1, E = 2A*, O odd integers.  If o = min O > 100 then p + o > 100 >= max T(S), so
O <= o + 2*W, W = {0..10,12,13,15}, and for o >= 91 no relation with non-zero o-coefficient
fits in a 6-set, so o = 101 represents all.  If o <= 100 then O <= [o, o+100]: backtracking
over odd integers with the pairwise condition and d(O u E) <= 5 at every step.
Prints every 25-element set with d <= 5 that it finds (none means M(5) <= 24).
"""
import itertools, math, sys, os, time
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dfast import has_dissociated

ASTAR = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]


def dissociated(S):
    seen = set()
    for mask in range(1 << len(S)):
        s = sum(S[i] for i in range(len(S)) if mask >> i & 1)
        if s in seen:
            return False
        seen.add(s)
    return True


def tern(S):
    out = set()
    for e in itertools.product((-1, 0, 1), repeat=len(S)):
        out.add(sum(a * b for a, b in zip(e, S)))
    return out


def witness6(X):
    """a dissociated 6-subset of X (list of distinct positive ints), or None"""
    X = sorted(X)
    n = len(X)
    ch = []

    def dfs(start, sums):
        if len(ch) == 6:
            return True
        for i in range(start, n - (6 - len(ch)) + 1):
            sh = sums << X[i]
            if sums & sh == 0:
                ch.append(X[i])
                if dfs(i + 1, sums | sh):
                    return True
                ch.pop()
        return False

    return ch[:] if dfs(0, 1) else None


def case_A(Tst, W):
    found = []
    Wpos = [w for w in W if w > 0]
    validA = []
    for r in range(0, 12):
        for rest in itertools.combinations(Wpos, r):
            A = (0,) + rest
            if all(abs(x - y) in Tst for x, y in itertools.combinations(A, 2)):
                validA.append(A)
    npairs = nroots = 0
    for A in validA:
        allowedB = [b for b in Wpos if all(a + b in Tst for a in A)]
        need = 12 - len(A)
        for B in itertools.combinations(allowedB, need):
            if not all(abs(x - y) in Tst for x, y in itertools.combinations(B, 2)):
                continue
            npairs += 1
            hi = Fraction(min(B), 2) if B else None     # u0 in (0, hi)
            q = 1009
            r = (q * min(B)) // 4 if B else 500
            if r % q == 0:
                r += 1
            sym = [(a, 0) for a in ASTAR] + [(a, 1) for a in A] + [(b, -1) for b in B]

            def realise(u):
                den, num = u.denominator, u.numerator
                return [den * al + be * num for (al, be) in sym]

            X = realise(Fraction(r, q))
            assert len(set(X)) == 25 and min(X) > 0
            Y = witness6(X)
            if Y is None:
                found.append(("A generic", A, B, Fraction(r, q)))
                continue
            # roots of relations of Y (symbolic elements)
            idx = [X.index(y) for y in Y]
            roots = set()
            for e in itertools.product((-1, 0, 1), repeat=6):
                c = sum(ei * sym[i][1] for ei, i in zip(e, idx))
                if c == 0:
                    continue
                al = sum(ei * sym[i][0] for ei, i in zip(e, idx))
                u = Fraction(-al, c)
                if u > 0 and (hi is None or u < hi) and (2 * u).denominator != 1:
                    roots.add(u)
            for u in roots:
                nroots += 1
                Xu = realise(u)
                assert len(set(Xu)) == 25 and min(Xu) > 0
                if not has_dissociated(Xu, 6):
                    found.append(("A special", A, B, u))
    print("case A: valid Ap", len(validA), "| (Ap,B) pairs", npairs, "| special u0 checked", nroots,
          "| 25-sets with d<=5:", len(found), found[:5], flush=True)
    return found


def case_B_far(W):
    found = []
    E = [2 * a for a in ASTAR]
    for rest in itertools.combinations([w for w in W if w > 0], 11):
        Bp = (0,) + rest
        for o in (91, 101, 103, 151, 1001):
            X = E + [o + 2 * b for b in Bp]
            assert len(set(X)) == 25
            if not has_dissociated(X, 6):
                found.append((o, Bp))
    print("case B, o >= 91: 25-sets with d<=5:", len(found), found[:5], flush=True)
    return found


def case_B_near(maxo=100):
    E = [2 * a for a in ASTAR]
    Ts = [tern(S) for S in itertools.combinations(E, 4) if dissociated(S)]
    assert len(Ts) == 301
    odd = list(range(1, maxo + 101, 2))

    def compat(v, w):
        return all((w - v) in T or (w + v) in T for T in Ts)

    C = {v: set(w for w in odd if w != v and compat(v, w)) for v in odd}
    found = []
    nodes = [0]

    def rec(O, cand):
        nodes[0] += 1
        if len(O) == 12:
            found.append(O[:])
            return
        cand = [c for c in cand if c > O[-1]]
        if len(O) + len(cand) < 12:
            return
        for i, c in enumerate(cand):
            if len(O) + len(cand) - i < 12:
                return
            if has_dissociated(E + O + [c], 6):
                continue
            O.append(c)
            rec(O, [x for x in cand[i + 1:] if x in C[c]])
            O.pop()

    t0 = time.time()
    for o in range(1, maxo + 1, 2):
        cand = sorted(w for w in C[o] if o < w <= o + 100)
        if has_dissociated(E + [o], 6):
            continue
        rec([o], cand)
    print("case B, o <= %d: search nodes" % maxo, nodes[0], "| 25-sets with d<=5:", len(found), found[:5],
          "| %.0f s" % (time.time() - t0), flush=True)
    return found


def main():
    assert not has_dissociated(ASTAR, 5) and has_dissociated(ASTAR, 4)
    dis4 = [S for S in itertools.combinations(ASTAR, 4) if dissociated(S)]
    Tst = set.intersection(*[tern(S) for S in dis4])
    W = sorted(t for t in Tst if t >= 0)
    print("dissociated 4-subsets of A*:", len(dis4), "| Tst >= 0:", W, flush=True)
    assert Tst == set(W) | set(-w for w in W)
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    if what in ("A", "all"):
        case_A(Tst, W)
    if what in ("Bfar", "all"):
        case_B_far(W)
    if what in ("Bnear", "all"):
        case_B_near(int(sys.argv[2]) if len(sys.argv) > 2 else 100)


if __name__ == "__main__":
    main()
