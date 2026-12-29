"""ordsearch.py -- exact exhaustive search over ORDERED relation patterns.

Question decided: is there a set x_1 < ... < x_n of positive reals (or, in odd mode,
of positive ODD integers) in which every (k+1)-subset carries a nonzero
{-1,0,1}-relation?  Equivalently: is there such a set with d(X) <= k?

Coordinates: gaps g_1 = x_1, g_m = x_m - x_{m-1}; the open cone is g > 0.
A relation sum_{i in U} eps_i x_i = 0 becomes sum_m c_m g_m = 0 with
c_m = sum_{i in U, i >= m} eps_i.

Search: keep a set of relation equations (exact rational RREF).  Pick an uncovered
(k+1)-subset T (no candidate relation inside T lies in the span), branch on the
candidate relations inside T that keep {g > 0, E g = 0} feasible (exact rational
simplex).  Rank grows by one per level, so depth <= n-1.  Leaves = flats on which
every (k+1)-subset is covered.  In odd mode each leaf flat is tested for an integer
point with all x_i odd (Z-kernel basis + F2 elimination); if one exists, the
odd coset of the flat's lattice meets the open cone, so a genuine odd example exists.

Completeness: if a valid set exists, following at each node a candidate relation
that holds at that set keeps the set inside the current flat, so the search reaches a
leaf containing it (and the odd test passes, the set itself being an odd point).

In odd mode only even supports >= 4 are used (odd elements: a relation has even
support; support 2 is impossible for distinct positives).  In 'all' mode supports
>= 3 are used (support 2 impossible for distinct positives).
"""
from fractions import Fraction
from itertools import combinations, product
import sys, time


# ---------------------------------------------------------------- relations
def candidate_relations(T, n, odd):
    """All individually feasible sign patterns on subsets U of T (sorted tuple of
    0-based indices).  Returns list of (U, eps, gapvector)."""
    out = []
    sizes = [s for s in range(3, len(T) + 1) if (s % 2 == 0 or not odd)]
    for s in sizes:
        for U in combinations(T, s):
            # global sign fixed: last (largest) element gets +1
            for signs in product((1, -1), repeat=s - 1):
                eps = signs + (1,)
                c = [0] * n
                for m in range(n):
                    c[m] = sum(e for i, e in zip(U, eps) if i >= m)
                if any(v > 0 for v in c) and any(v < 0 for v in c):
                    out.append((U, eps, tuple(c)))
    return out


# ---------------------------------------------------------------- exact linear algebra
class RREF:
    def __init__(self, n):
        self.n = n
        self.rows = []    # list of (pivot, row as list of Fraction)

    def copy(self):
        r = RREF(self.n)
        r.rows = [(p, row[:]) for p, row in self.rows]
        return r

    def reduce(self, v):
        v = [Fraction(x) for x in v]
        for p, row in self.rows:
            if v[p] != 0:
                f = v[p]
                v = [a - f * b for a, b in zip(v, row)]
        return v

    def contains(self, v):
        return all(x == 0 for x in self.reduce(v))

    def add(self, v):
        v = self.reduce(v)
        piv = next((i for i, x in enumerate(v) if x != 0), None)
        if piv is None:
            return False
        f = v[piv]
        v = [x / f for x in v]
        newrows = []
        for p, row in self.rows:
            if row[piv] != 0:
                g = row[piv]
                row = [a - g * b for a, b in zip(row, v)]
            newrows.append((p, row))
        newrows.append((piv, v))
        newrows.sort()
        self.rows = newrows
        return True

    def key(self):
        return tuple((p, tuple(row)) for p, row in self.rows)


def lp_feasible(rref, n):
    """Exact: is there g in R^n with g_m >= 1 for all m and E g = 0 (E = rows)?
    Phase-I simplex with Bland's rule in Fractions.  h = g - 1 >= 0, E h = -E 1."""
    rows = [row for _, row in rref.rows]
    r = len(rows)
    if r == 0:
        return True
    b = [-sum(row) for row in rows]
    # make b >= 0
    A = []
    for i in range(r):
        if b[i] < 0:
            A.append([-x for x in rows[i]]); b[i] = -b[i]
        else:
            A.append(rows[i][:])
    # tableau: variables h_0..h_{n-1}, artificials a_0..a_{r-1}
    nv = n + r
    T = [A[i] + [Fraction(1) if j == i else Fraction(0) for j in range(r)] + [b[i]] for i in range(r)]
    basis = [n + i for i in range(r)]
    # objective: minimize sum of artificials -> reduced costs
    def obj_row():
        z = [Fraction(0)] * (nv + 1)
        for i in range(r):
            for j in range(nv + 1):
                z[j] += T[i][j]
        for i in range(r):
            z[n + i] -= 1  # artificial columns have cost 1: reduced cost 0 after subtract
        return z
    z = obj_row()  # z[j] = (sum of rows)[j] - c_j ; entering if z[j] > 0 for j non-basic
    while True:
        enter = None
        for j in range(nv):
            if j not in basis and z[j] > 0:
                enter = j; break
        if enter is None:
            break
        # ratio test, Bland: smallest basis index among ties
        best = None
        for i in range(r):
            if T[i][enter] > 0:
                ratio = T[i][nv] / T[i][enter]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        if best is None:
            return True  # unbounded in phase I cannot happen; be safe
        i = best[1]
        piv = T[i][enter]
        T[i] = [x / piv for x in T[i]]
        for k in range(r):
            if k != i and T[k][enter] != 0:
                f = T[k][enter]
                T[k] = [a - f * c for a, c in zip(T[k], T[i])]
        f = z[enter]
        z = [a - f * c for a, c in zip(z, T[i])]
        basis[i] = enter
    return z[nv] == 0  # phase-I optimum zero <=> feasible


# ---------------------------------------------------------------- integer kernel + parity
def int_kernel_basis(A, n):
    """Z-basis of {x in Z^n : A x = 0} for integer matrix A (list of rows)."""
    A = [list(r) for r in A]
    m = len(A)
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]  # columns ops on U
    p = 0
    for i in range(m):
        if p >= n:
            break
        while True:
            nz = [j for j in range(p, n) if A[i][j] != 0]
            if not nz:
                break
            j0 = min(nz, key=lambda j: abs(A[i][j]))
            # swap j0 to p
            for R in A: R[p], R[j0] = R[j0], R[p]
            for R in U: R[p], R[j0] = R[j0], R[p]
            done = True
            for j in range(p + 1, n):
                if A[i][j] != 0:
                    q = A[i][j] // A[i][p]
                    for R in A: R[j] -= q * R[p]
                    for R in U: R[j] -= q * R[p]
                    if A[i][j] != 0:
                        done = False
            if done:
                break
        if any(A[i][j] != 0 for j in range(p, n)):
            p += 1
    return [[U[r][j] for r in range(n)] for j in range(p, n)]


def has_all_odd_vector(basis, n):
    vecs = [[x & 1 for x in v] for v in basis]
    target = [1] * n
    # F2 elimination
    rows = []
    for v in vecs:
        v = v[:]
        for pr, pv in rows:
            if v[pr]:
                v = [a ^ b for a, b in zip(v, pv)]
        piv = next((i for i, x in enumerate(v) if x), None)
        if piv is not None:
            rows.append((piv, v))
    t = target[:]
    for pr, pv in rows:
        if t[pr]:
            t = [a ^ b for a, b in zip(t, pv)]
    return not any(t)


def gap_to_x_rows(rref, n):
    """Convert gap-coordinate equations to x-coordinate integer rows.
    g_1 = x_1, g_m = x_m - x_{m-1}: sum c_m g_m = sum_m (c_m - c_{m+1}) x_m."""
    out = []
    for _, row in rref.rows:
        den = 1
        for f in row:
            den = den * f.denominator // __import__('math').gcd(den, f.denominator)
        c = [int(f * den) for f in row] + [0]
        out.append([c[m] - c[m + 1] for m in range(n)])
    return out


# ---------------------------------------------------------------- search
def search(n, k, odd, verbose=True, limit_leaves=None):
    subsets = list(combinations(range(n), k + 1))
    cand = {T: candidate_relations(T, n, odd) for T in subsets}
    allrels = {}
    for T in subsets:
        for (U, eps, c) in cand[T]:
            allrels[c] = (U, eps)
    rel_list = list(allrels.keys())
    seen = set()
    stats = {"nodes": 0, "lp": 0, "leaves": 0, "odd_leaves": 0}
    leaves = []

    def covered_set(rref):
        return {c for c in rel_list if rref.contains(c)}

    def rec(rref, depth):
        key = rref.key()
        if key in seen:
            return
        seen.add(key)
        stats["nodes"] += 1
        inspan = covered_set(rref)
        viable = {}
        def opts_for(T):
            res = []
            for (_, _, c) in cand[T]:
                if c not in viable:
                    r2 = rref.copy()
                    r2.add(c)
                    stats["lp"] += 1
                    viable[c] = r2 if lp_feasible(r2, n) else None
                if viable[c] is not None:
                    res.append(viable[c])
            return res
        best = None
        for T in subsets:
            if any(c in inspan for (_, _, c) in cand[T]):
                continue
            opts = opts_for(T)
            if best is None or len(opts) < len(best[1]):
                best = (T, opts)
                if len(opts) == 0:
                    break
        if best is None:
            stats["leaves"] += 1
            xrows = gap_to_x_rows(rref, n)
            okodd = True
            if odd:
                kb = int_kernel_basis(xrows, n)
                okodd = has_all_odd_vector(kb, n)
            if okodd:
                stats["odd_leaves"] += 1
            leaves.append((rref.copy(), okodd))
            if verbose:
                print("LEAF depth", depth, "rank", len(rref.rows), "odd-realizable" if okodd else "not odd-realizable")
                for row in xrows:
                    print("   ", row)
            return
        for r2 in best[1]:
            rec(r2, depth + 1)

    rec(RREF(n), 0)
    return stats, leaves


if __name__ == "__main__":
    n = int(sys.argv[1]); k = int(sys.argv[2]); mode = sys.argv[3]
    t0 = time.time()
    stats, leaves = search(n, k, mode == "odd")
    print("n=%d k=%d mode=%s" % (n, k, mode), stats, "time %.1fs" % (time.time() - t0))
