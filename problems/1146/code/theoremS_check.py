"""Exact check of Theorem S on small 3-smooth moduli.

For q and S = A_q^0 = {0} u {2^m 3^n mod q}, compute for every s = 1..q-1
    m(s) = min { |R + S| : R subset Z/q, |R| = s }
by CP-SAT, and compare the gain (m(s) - s)/q with
    c(r) = (-9r + sqrt(81 r^2 + 32 r (1-r))) / 16,   r = s/q.
Theorem S says (m(s) - s)/q >= c(r) for q = 2^a 3^b.
Negative control: SET=one uses S = {0,1}; then m(s) = s+1 and the bound fails.

Usage: python theoremS_check.py SET q1 q2 ...   (SET in smooth23|one)
"""
import sys
from math import sqrt
from ortools.sat.python import cp_model


def shifts(name, q):
    if name == "one":
        return {0, 1 % q}
    S = {0}
    for m in range(0, 4 * q):          # residues repeat with period < 4q
        for n in range(0, 4 * q):
            S.add(pow(2, m, q) * pow(3, n, q) % q)
    return S


def c_bound(r):
    return (-9 * r + sqrt(81 * r * r + 32 * r * (1 - r))) / 16


def min_sumset(q, S, s):
    md = cp_model.CpModel()
    x = [md.NewBoolVar(f"x{i}") for i in range(q)]
    y = [md.NewBoolVar(f"y{j}") for j in range(q)]
    for i in range(q):
        for a in S:
            md.AddImplication(x[i], y[(i + a) % q])
    md.Add(sum(x) == s)
    md.AddHint(x[0], 1)
    md.Minimize(sum(y))
    sol = cp_model.CpSolver()
    sol.parameters.num_workers = 1
    sol.parameters.max_time_in_seconds = 60
    st = sol.Solve(md)
    assert st == cp_model.OPTIMAL, (q, s, sol.StatusName(st))
    R = [i for i in range(q) if sol.Value(x[i])]
    # independent recount of the witness
    RS = {(i + a) % q for i in R for a in S}
    assert len(RS) == round(sol.ObjectiveValue())
    return len(RS), R


def main():
    name = sys.argv[1]
    for q in map(int, sys.argv[2:]):
        S = shifts(name, q)
        worst = None
        row = []
        for s in range(1, q):
            m, R = min_sumset(q, S, s)
            gain = (m - s) / q
            slack = gain - c_bound(s / q)
            row.append(f"{s}:{m}")
            if worst is None or slack < worst[0]:
                worst = (slack, s, m, R)
        sl, s, m, R = worst
        print(f"q={q} |S|={len(S)} min_slack={sl:+.4f} at s={s} m={m} "
              f"gain={(m - s) / q:.4f} c={c_bound(s / q):.4f} R={R}")
        print("   m(s):", " ".join(row))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
