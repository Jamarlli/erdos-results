"""pair_lemma.py -- test of the 'pair lemma' in Z_{2^N}:
   O subset of 1+4Z (mod 2^N), containing u and u + 2^(N-1)  ==>  d(O) >= d(O mod 2^(N-1)) + 1 ?
Exhaustive over all subsets of 1+4Z_{2^N} for small N (or random subsets for larger N).
usage: pair_lemma.py N [random_trials]"""
import sys, random
from itertools import combinations


def dmod(X, m):
    X = sorted(set(x % m for x in X))
    full = (1 << m) - 1
    def sh(S, x):
        x %= m
        return ((S << x) | (S >> (m - x))) & full if x else S
    best = 0
    n = len(X)
    def dfs(start, S, depth):
        nonlocal best
        if depth > best:
            best = depth
        if depth + (n - start) <= best:
            return
        for i in range(start, n):
            Sx = sh(S, X[i])
            if S & Sx == 0:
                dfs(i + 1, S | Sx, depth + 1)
    dfs(0, 1, 0)
    return best


def main():
    N = int(sys.argv[1]); trials = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    m = 1 << N; h = m >> 1
    cand = list(range(1, m, 4))
    bad = 0; tested = 0
    if trials == 0:
        it = (S for r in range(2, len(cand) + 1) for S in combinations(cand, r))
    else:
        rng = random.Random(1)
        it = (tuple(sorted(rng.sample(cand, rng.randint(2, len(cand))))) for _ in range(trials))
    for S in it:
        Sset = set(S)
        if not any((x + h) % m in Sset for x in S):
            continue
        tested += 1
        dO = dmod(S, m); dP = dmod(S, h)
        if dO < dP + 1:
            bad += 1
            if bad <= 10:
                print("FAIL", S, "d(O)=", dO, "d(pi O)=", dP)
    print(f"N={N} tested={tested} failures={bad}")


main()
