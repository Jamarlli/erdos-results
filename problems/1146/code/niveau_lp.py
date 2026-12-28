"""Niveau-set (Ruzsa-type) obstruction value V_N for a set A.

A niveau set in Z/N is C = {x : sum_j cos(2 pi (r_j x / N + phi_j)) >= lam}.
Shifting by a changes the score by at most 2 * sum_j |sin(pi a r_j / N)|, so the
construction needs frequencies with  max_{a in A, a < N} (1/k) sum_j w(a r_j/N)
small (o(1/sqrt k) for the deterministic bound).  Taking the best probability
measure mu on the frequencies r = 1..N/2 gives the game value

    V_N = min_mu max_{a in A_N} E_{r~mu} w(a r / N)
        = max_nu min_r E_{a~nu} w(a r / N)        (LP duality),

with w(x) = |sin(pi x)| (default) or sin^2(pi x).  If V_N stays bounded below,
no niveau set built from frequencies r/N can have small boundary.

Usage: python niveau_lp.py SET W N1 N2 ...   SET in smooth23|pow2|pow2or3,
W in abs|sq.  Prints N, |A_N|, V_N, and the largest weights of nu and mu.
"""
import sys
import numpy as np
from scipy.optimize import linprog


def elements(name, N):
    out = set()
    if name == "pow2":
        a = 1
        while a < N:
            out.add(a)
            a *= 2
    elif name == "pow2or3":
        for b in (2, 3):
            a = 1
            while a < N:
                out.add(a)
                a *= b
    elif name == "smooth23":
        p = 1
        while p < N:
            q = p
            while q < N:
                out.add(q)
                q *= 3
            p *= 2
    else:
        raise ValueError(name)
    return sorted(out)


def value(name, wname, N):
    A = elements(name, N)
    r = np.arange(1, N // 2 + 1)
    # exact reduction a*r mod N in integers, then the weight
    X = (np.outer(r, A) % N) / N
    W = np.abs(np.sin(np.pi * X)) if wname == "abs" else np.sin(np.pi * X) ** 2
    K = len(A)
    # variables: nu_1..nu_K, t ; maximise t
    c = np.zeros(K + 1)
    c[-1] = -1.0
    A_ub = np.hstack([-W, np.ones((len(r), 1))])
    b_ub = np.zeros(len(r))
    A_eq = np.zeros((1, K + 1))
    A_eq[0, :K] = 1.0
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0, None)] * K + [(None, None)], method="highs")
    assert res.status == 0, res.message
    nu = res.x[:K]
    t = res.x[-1]
    mu = -res.ineqlin.marginals  # dual of the r-constraints = optimal mu
    # independent checks of both certificates
    lower = (W @ nu).min()           # nu certifies V_N >= lower
    mu = np.maximum(mu, 0)
    mu = mu / mu.sum()
    upper = (mu @ W).max()           # mu certifies V_N <= upper
    return A, t, lower, upper, nu, r, mu


def main():
    name, wname = sys.argv[1], sys.argv[2]
    for N in map(int, sys.argv[3:]):
        A, t, lo, up, nu, r, mu = value(name, wname, N)
        top_nu = sorted(zip(nu, A), reverse=True)[:6]
        top_mu = sorted(zip(mu, r), reverse=True)[:6]
        print(f"N={N} K={len(A)} V={t:.5f} cert=[{lo:.5f},{up:.5f}]")
        print("   nu:", " ".join(f"{a}:{w:.3f}" for w, a in top_nu if w > 1e-4))
        print("   mu:", " ".join(f"{x}:{w:.3f}" for w, x in top_mu if w > 1e-4))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
