"""light_checks.py -- referee, own code.  Small facts behind claims 4, 6, 7, 12, 13:
 (a) d(O14 u {2,...,16}) = 5 (the 22-element set);
 (b) for O = {1,3,...,21,25,27}: all 11-subsets E of C(O) with d(O u E) <= 5 (uniqueness of P24);
 (c) which of the 156 indep2 rays lie in one of the 13 family cones (claim: 8 -> 148 isolated);
 (d) splits of O14 into two 7-sets of d = 4; short relations of O14 (support <= 6): count,
     rank over Q and over F2, and how many meet each split oddly;
 (e) pivot halving on O14 and d({1} u (2A*+1))."""
import itertools, sys, os
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from o13_ref import sig, C_of, parse, prim, cone_rays_2d
import sympy

def has_diss(X, t):
    X = sorted(X)
    def rec(i, b, s):
        if s >= t:
            return True
        for j in range(i, len(X)):
            if len(X) - j < t - s:
                return False
            x = X[j]
            if b & (b << x) == 0 and rec(j + 1, b | (b << x), s + 1):
                return True
        return False
    return rec(0, 1, 0)
def dval(X):
    t = 0
    while has_diss(X, t + 1):
        t += 1
    return t

O14 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]
A = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
# (a)
print("(a) d(O14 u {2..16}) =", dval(O14 + list(range(2, 17, 2))), "size", len(O14) + 8)
# (b)
O = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 27]
C = C_of(O)
sols = [E for E in itertools.combinations(C, 11) if not has_diss(O + list(E), 6)]
print("(b) C(O) =", C, "| admissible 11-subsets:", sols)
# (c)
base = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data")
leaves = parse("indep", os.path.join(base, "indep", "ind_13_5_odd.txt"))
rays, fams = [], []
for eqs in leaves:
    ns = sympy.Matrix(eqs).nullspace()
    if len(ns) == 1:
        v = prim(list(ns[0]))
        if v[-1] < 0:
            v = [-x for x in v]
        rays.append(v)
    else:
        fams.append(cone_rays_2d(prim(list(ns[0])), prim(list(ns[1]))))
def in_cone(v, R1, R2):
    # solve v = a R1 + b R2 exactly
    M = sympy.Matrix([[R1[i], R2[i]] for i in range(13)])
    sol = M.solve_least_squares(sympy.Matrix(v))
    a, b = sol[0], sol[1]
    if any(a * R1[i] + b * R2[i] != v[i] for i in range(13)):
        return False
    return a > 0 and b > 0
inside = [v for v in rays if any(in_cone(v, R1, R2) for R1, R2 in fams)]
print("(c) rays:", len(rays), "families:", len(fams), "rays inside a family cone:", len(inside), "-> isolated:", len(rays) - len(inside))
# (d)
first = O14[0]
splits = []
for comb in itertools.combinations(O14[1:], 6):
    C1 = [first] + list(comb); C2 = [x for x in O14 if x not in C1]
    if not has_diss(C1, 5) and not has_diss(C2, 5):
        splits.append((C1, C2))
print("(d) 7+7 splits with both halves d <= 4:", splits)
rels = []
n = len(O14)
for s in range(2, 7):
    for idx in itertools.combinations(range(n), s):
        for eps in itertools.product((1, -1), repeat=s - 1):
            e = (1,) + eps
            if sum(c * O14[i] for c, i in zip(e, idx)) == 0:
                rels.append(dict(zip(idx, e)))
Mq = sympy.Matrix([[r.get(i, 0) for i in range(n)] for r in rels])
rq = Mq.rank()
piv = {}; r2 = 0
for r in rels:
    v = 0
    for i in r:
        v ^= 1 << i
    while v:
        h = v.bit_length() - 1
        if h in piv:
            v ^= piv[h]
        else:
            piv[h] = v; r2 += 1; break
odd_meet = [sum(1 for r in rels if sum(1 for i in r if O14[i] in C1) % 2) for C1, _ in splits]
print("    short relations:", len(rels), "rank Q:", rq, "rank F2:", r2, "relations meeting C1 oddly per split:", odd_meet)
# (e)
res = []
for p in O14:
    P = sorted(set(abs(x - p) // 2 for x in O14 if x != p))
    res.append((p, len(P), dval(P)))
print("(e) pivot halving (pivot, size, d):", res)
print("    d({1} u (2A*+1)) =", dval([1] + [2 * a + 1 for a in A]))
