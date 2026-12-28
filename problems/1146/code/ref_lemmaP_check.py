"""Referee sanity test of Lemma P step (i) and the final inequality on random admissible C (N<=400)."""
import random, sys
sys.path.insert(0, '.')
from ref_gN_sat import gen
from math import ceil
rng = random.Random(7)
worst_i = 0; worst_fin = 1e9
for trial in range(300):
    N = rng.randint(20, 400); beta = rng.choice([0.25, 1/3, 0.5, 0.7])
    A = sorted(gen('smooth23', N))
    L = [0] * (N + 1)
    for t in range(1, N + 1):
        L[t] = 1 + min(L[t - a] for a in A if a <= t)
    h = max(L[1:])
    # random admissible C: greedy random with prefix constraint, density knob
    p = rng.random(); C = set(); cnt = 0
    for m in range(1, N + 1):
        if cnt < ceil(beta * m) or rng.random() < p:
            C.add(m); cnt += 1
    S = set(a for a in A) | C | {c + a for c in C for a in A}
    S = {x for x in S if x <= N}
    E = S - C
    g = len(S) / N
    for t in range(1, N + 1):
        esc = sum(1 for x in C if x + t <= N and x + t not in C)
        worst_i = max(worst_i, esc - L[t] * len(E))
    pairs = sum(1 for y in range(1, N + 1) if y not in C for x in C if x < y)
    assert pairs >= beta * sum(y - 1 for y in range(1, N + 1) if y not in C) - 1e-9
    worst_fin = min(worst_fin, N * h * len(E) - (beta * (1 - g) ** 2 * N * N / 2 - N))
print("max over t of (escapes - l(t)|E|) =", worst_i, "(must be <= 0)")
print("min of N h |E| - (beta(1-g)^2 N^2/2 - N) =", round(worst_fin, 3), "(must be >= 0)")
