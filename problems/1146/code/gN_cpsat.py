"""Exact g_N(alpha) = min |(A (+) C) ∩ [1,N]| / N over C ⊆ [1,N] with C(m) >= ceil(alpha*m) for all m <= N.

A (+) C := (A ∪ {0}) + (C ∪ {0}).   Default A = 3-smooth numbers {2^m 3^n}.
Usage: python gN_cpsat.py SET alpha_num alpha_den Nmin Nmax [time_limit] [workers]
SET in {smooth23, pow2}
Prints one line per N:  N  optimum  status  witness(C as list)
"""
import sys, math, time
from fractions import Fraction
from ortools.sat.python import cp_model


def smooth23(N):
    out = set()
    p2 = 1
    while p2 <= N:
        p = p2
        while p <= N:
            out.add(p)
            p *= 3
        p2 *= 2
    return sorted(out)


def pow2(N):
    out, p = [], 1
    while p <= N:
        out.append(p)
        p *= 2
    return out


def solve(N, alpha, Aset, tl, workers):
    m = cp_model.CpModel()
    x = [None] + [m.NewBoolVar(f"x{i}") for i in range(1, N + 1)]
    y = [None] + [m.NewBoolVar(f"y{j}") for j in range(1, N + 1)]
    A = [a for a in Aset if a <= N]
    for a in A:
        m.Add(y[a] == 1)
    for j in range(1, N + 1):
        m.AddImplication(x[j], y[j])
        for a in A:
            if j - a >= 1:
                m.AddImplication(x[j - a], y[j])
    s = 0
    for k in range(1, N + 1):
        s = s + x[k]
        need = math.ceil(alpha * k)  # alpha is a Fraction -> exact
        m.Add(s >= need)
    m.Minimize(sum(y[1:]))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = tl
    solver.parameters.num_search_workers = workers
    st = solver.Solve(m)
    C = [i for i in range(1, N + 1) if solver.Value(x[i])]
    return int(solver.ObjectiveValue()), int(solver.BestObjectiveBound()), solver.StatusName(st), C


if __name__ == "__main__":
    which = sys.argv[1]
    alpha = Fraction(int(sys.argv[2]), int(sys.argv[3]))
    N0, N1 = int(sys.argv[4]), int(sys.argv[5])
    tl = float(sys.argv[6]) if len(sys.argv) > 6 else 60.0
    workers = int(sys.argv[7]) if len(sys.argv) > 7 else 2
    gen = smooth23 if which == "smooth23" else pow2
    Aset = gen(N1)
    for N in range(N0, N1 + 1):
        t = time.time()
        val, bd, st, C = solve(N, alpha, Aset, tl, workers)
        print(N, val, bd, st, f"{time.time()-t:.1f}s", C, flush=True)
