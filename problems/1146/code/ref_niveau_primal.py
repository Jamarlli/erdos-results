"""Referee: V_N = min_mu max_{a in A, 1<=a<N} sum_r mu_r |sin(pi a r / N)|, mu a probability on r=1..floor(N/2).
Solved as the PRIMAL LP (the author solved the dual), with dual simplex, and the value
re-evaluated from the returned mu in exact rational reduction of a*r mod N.
Usage: python ref_niveau_primal.py SET N1 N2 ..."""
import sys
import numpy as np
from scipy.optimize import linprog


def A_of(name, N):
    S = set()
    for m in range(0, 64):
        for n in range(0, 41):
            v = 2 ** m * 3 ** n
            if v >= N:
                break
            if name == "smooth23" or (name == "pow2" and n == 0) or (name == "pow2or3" and (m == 0 or n == 0)):
                S.add(v)
        if 2 ** m >= N:
            break
    return sorted(S)


for N in map(int, sys.argv[2:]):
    A = A_of(sys.argv[1], N)
    R = list(range(1, N // 2 + 1))
    W = np.array([[abs(np.sin(np.pi * ((a * r) % N) / N)) for r in R] for a in A])
    nR = len(R)
    c = np.zeros(nR + 1); c[-1] = 1.0
    A_ub = np.hstack([W, -np.ones((len(A), 1))])
    A_eq = np.zeros((1, nR + 1)); A_eq[0, :nR] = 1
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(len(A)), A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0, None)] * nR + [(None, None)], method="highs-ds")
    mu = np.maximum(res.x[:nR], 0); mu /= mu.sum()
    print(sys.argv[1], N, len(A), f"{res.fun:.5f}", f"recheck={(W @ mu).max():.5f}", flush=True)
