"""Referee check, independent of ordsearch*/indep*: lazy SMT (z3) search.

Question (n, k, mode): are there 0 < x_1 < ... < x_n (positive odd integers in mode 'o',
reals in mode 'a') such that every (k+1)-subset carries a nonzero {-1,0,1}-relation?

Method: z3 over integers (mode o: x_i = 2 y_i + 1) or rationals (mode a, normalised to gaps >= 1,
legitimate since the condition is invariant under positive scaling).  Start with no subset
constraints; take a model, find (k+1)-subsets of it that are dissociated (brute-force subset sums),
add for each such subset T the clause OR_{relations eps on T} sum eps_i x_i = 0, repeat.
UNSAT => no such set.  SAT with no dissociated (k+1)-subset => a genuine example.

Relations used: every eps in {-1,0,1}^T, first nonzero entry +1, support >= 3 (support <= 2
is impossible for distinct positive numbers); in mode o only even support (odd x, odd support
=> odd sum).  No other pruning.

Extra option: EXCLUDE=v1,...,vn adds the constraint "x is not a positive multiple of v"
(disjunction of x_i * v_1 != x_1 * v_i), to test uniqueness claims.

Usage: python z3cegar.py n k o|a [maxclauses_per_round]
"""
import sys, itertools, time, os
from fractions import Fraction
import z3

n, k, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
per_round = int(sys.argv[4]) if len(sys.argv) > 4 else 40
m = k + 1

if mode == 'o':
    ys = [z3.Int('y%d' % i) for i in range(n)]
    xs = [2 * y + 1 for y in ys]
    base = [ys[0] >= 0] + [ys[i + 1] >= ys[i] + 1 for i in range(n - 1)]
else:
    xs = [z3.Real('x%d' % i) for i in range(n)]
    base = [xs[0] >= 1] + [xs[i + 1] >= xs[i] + 1 for i in range(n - 1)]

s = z3.SolverFor('QF_LIA') if mode == 'o' else z3.SolverFor('QF_LRA')
s.add(*base)
if os.environ.get('EXCLUDE'):
    v = [int(t) for t in os.environ['EXCLUDE'].split(',')]
    assert len(v) == n
    s.add(z3.Or([xs[i] * v[0] != xs[0] * v[i] for i in range(1, n)]))

# sign patterns for an m-set
pats = []
for e in itertools.product((-1, 0, 1), repeat=m):
    nz = [c for c in e if c]
    if not nz or nz[0] != 1:
        continue
    sup = len(nz)
    if sup < 3:
        continue
    if mode == 'o' and sup % 2:
        continue
    pats.append(e)

atoms = {}
def atom(T, e):
    key = tuple((T[i], e[i]) for i in range(m) if e[i])
    a = atoms.get(key)
    if a is None:
        a = z3.Sum([c * xs[i] for i, c in key]) == 0
        atoms[key] = a
    return a

def clause(T):
    return z3.Or([atom(T, e) for e in pats])

def dissociated(vals):
    sums = set()
    for mask in range(1 << len(vals)):
        t = 0
        for i in range(len(vals)):
            if mask >> i & 1:
                t += vals[i]
        if t in sums:
            return False
        sums.add(t)
    return True

added = set()
rounds = 0
t0 = time.time()
while True:
    rounds += 1
    r = s.check()
    if r == z3.unsat:
        print("UNSAT n=%d k=%d mode=%s rounds=%d clauses=%d atoms=%d time=%.1fs" %
              (n, k, mode, rounds, len(added), len(atoms), time.time() - t0))
        break
    if r != z3.sat:
        print("UNKNOWN", r); break
    mod = s.model()
    vals = []
    for x in xs:
        v = mod.eval(x, model_completion=True)
        if mode == 'o':
            vals.append(v.as_long())
        else:
            vals.append(Fraction(v.numerator_as_long(), v.denominator_as_long()))
    if mode == 'a':  # scale to integers
        from math import lcm
        L = 1
        for v in vals:
            L = lcm(L, v.denominator)
        vals = [int(v * L) for v in vals]
    bad = []
    for T in itertools.combinations(range(n), m):
        if T in added:
            continue
        if dissociated([vals[i] for i in T]):
            bad.append(T)
            if len(bad) >= per_round:
                break
    if not bad:
        print("SAT example (no dissociated %d-subset):" % m, vals)
        print("rounds=%d clauses=%d time=%.1fs" % (rounds, len(added), time.time() - t0))
        break
    for T in bad:
        added.add(T)
        s.add(clause(T))
    if rounds % 20 == 0:
        print("round", rounds, "clauses", len(added), "atoms", len(atoms), "t=%.1f" % (time.time() - t0),
              "max", max(vals), flush=True)
