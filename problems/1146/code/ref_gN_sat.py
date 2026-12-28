"""Referee check of F_alpha(N) = min |((C u {0}) + (A u {0})) n [1,N]| over C subset [1,N]
with |C n [1,m]| >= ceil(alpha m) for all m <= N, A = {2^m 3^n} (or pow2 / pow2or3).

Independent of the author's CP-SAT model: plain SAT (CaDiCaL) with a hand-written
sequential counter for the prefix constraints and a "missing set" formulation:
  F <= N - K   <=>   exists admissible C and K points j <= N not in (C u {0}) + (A u {0}).
A point j is missing iff j not in A, j not in C, and j - a not in C for all a in A, a < j.
For each N we find the largest K that is SAT (witness recounted by direct set arithmetic)
and check that K+1 is UNSAT.  Then F = N - K.

Usage: python ref_gN_sat.py SET p q Nmin Nmax
"""
import sys
from fractions import Fraction
from math import ceil
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def gen(name, N):
    out = set()
    if name == "smooth23":
        a = 1
        while a <= N:
            b = a
            while b <= N:
                out.add(b)
                b *= 3
            a *= 2
    else:
        a = 1
        while a <= N:
            out.add(a); a *= 2
        if name == "pow2or3":
            a = 1
            while a <= N:
                out.add(a); a *= 3
    return out


def sumset_count(C, A, N):
    S = set(x for x in A if x <= N) | set(C)
    for c in C:
        for a in A:
            if c + a <= N:
                S.add(c + a)
    return len(S)


def build(N, alpha, A, K):
    pool = IDPool()
    x = {i: pool.id(("x", i)) for i in range(1, N + 1)}
    cnf = CNF()
    # sequential counter s[i][k] <-> at least k of x_1..x_i (we only need ->direction
    # "s true implies count >= k" to be sound for lower bounds; encode both for safety)
    s = {}
    for i in range(1, N + 1):
        for k in range(1, i + 1):
            s[(i, k)] = pool.id(("s", i, k))
    for i in range(1, N + 1):
        for k in range(1, i + 1):
            v = s[(i, k)]
            # v -> (s[i-1][k] or (x_i and s[i-1][k-1]))
            prev_k = s.get((i - 1, k))
            prev_km1 = s.get((i - 1, k - 1)) if k > 1 else None
            # v -> prev_k or x_i
            cl = [-v, x[i]]
            if prev_k:
                cl.append(prev_k)
            cnf.append(cl)
            # v -> prev_k or prev_km1 (when k>1); if k==1 that branch is just x_i
            if k > 1:
                cl = [-v, prev_km1] + ([prev_k] if prev_k else [])
                cnf.append(cl)
            # converse (not needed for soundness): prev_k -> v ; x_i & prev_km1 -> v
            if prev_k:
                cnf.append([-prev_k, v])
            if k == 1:
                cnf.append([-x[i], v])
            elif prev_km1:
                cnf.append([-x[i], -prev_km1, v])
    for m in range(1, N + 1):
        need = ceil(alpha * m)
        if need > m:
            return None, None, None
        if need >= 1:
            cnf.append([s[(m, need)]])
    # missing indicators
    Al = sorted(a for a in A if a <= N)
    miss = []
    for j in range(1, N + 1):
        if j in A:
            continue
        mj = pool.id(("m", j))
        miss.append(mj)
        cnf.append([-mj, -x[j]])
        for a in Al:
            if a < j:
                cnf.append([-mj, -x[j - a]])
    if K > len(miss):
        return None, None, None
    if K > 0:
        card = CardEnc.atleast(lits=miss, bound=K, vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(card.clauses)
    return cnf, x, pool


def solve(N, alpha, A, K):
    cnf, x, pool = build(N, alpha, A, K)
    if cnf is None:
        return False, None
    with Solver(name="cadical195", bootstrap_with=cnf.clauses) as S:
        ok = S.solve()
        if not ok:
            return False, None
        model = set(l for l in S.get_model() if l > 0)
        C = [i for i in range(1, N + 1) if x[i] in model]
        return True, C


def main():
    name = sys.argv[1]
    alpha = Fraction(int(sys.argv[2]), int(sys.argv[3]))
    N0, N1 = int(sys.argv[4]), int(sys.argv[5])
    A = gen(name, N1)
    K = 0
    for N in range(N0, N1 + 1):
        # K is nondecreasing in N? not necessarily; restart from max(K-2,0)
        K = max(K - 2, 0)
        ok, C = solve(N, alpha, A, K)
        while not ok:
            K -= 1
            assert K >= 0
            ok, C = solve(N, alpha, A, K)
        bestC = C
        while True:
            ok2, C2 = solve(N, alpha, A, K + 1)
            if not ok2:
                break
            K += 1
            bestC = C2
        # if starting K was too high relative to truth, verify downwards is unnecessary:
        # SAT at K means F <= N-K; UNSAT at K+1 means F >= N-K.
        # recount witness
        for m in range(1, N + 1):
            assert sum(1 for c in bestC if c <= m) >= ceil(alpha * m)
        F = sumset_count(bestC, A, N)
        assert F <= N - K, (N, F, K)
        print(N, N - K, F, bestC, flush=True)


if __name__ == "__main__":
    main()
