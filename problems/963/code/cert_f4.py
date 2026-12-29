"""cert_f4.py -- produce a checkable certificate that no 8 positive odd integers have
d <= 4  (i.e. F(4) <= 7).  Output: data/cert_f4.json, checked by check_f4.py.

Search (exact): ordered odd configuration 0 < x_0 < ... < x_7, gap coordinates.
Node = list of path relations (each a 4-subset U with signs eps, S- or B-type).
Flat kept by extreme rays of F cap R^8_{>=0} (double description, integers).
At a node choose an uncovered 5-subset T with fewest viable S/B relations.
For each S/B relation of T: viable -> child node; not viable -> Farkas certificate
mu (rational) with  gap(c) - sum mu_i gap(c_i)  nonzero and of one sign.
Leaf (all 5-subsets covered): parity certificate mu with w = sum mu_i c_i (x-coords)
integral and of odd coordinate sum (so no all-odd point satisfies the path).
"""
import json, sys, os
from fractions import Fraction
from itertools import combinations
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ordsearch import int_kernel_basis, has_all_odd_vector

N = int(os.environ.get("CERT_N", "8"))
K = 4


def xvec(U, eps):
    v = [0] * N
    for i, e in zip(U, eps):
        v[i] = e
    return v


def gapvec(x):
    # c_m = sum_{i >= m} x_i   (x-coordinate coefficient vector -> gap coefficients)
    out = [0] * N
    s = 0
    for m in range(N - 1, -1, -1):
        s += x[m]
        out[m] = s
    return out


def sb_relations(T):
    rels = []
    for U in combinations(T, 4):
        a, b, c, d = U
        rels.append((U, (-1, -1, -1, 1)))   # d = a + b + c
        rels.append((U, (1, -1, -1, 1)))    # a + d = b + c
    return rels


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def prim(v):
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    return tuple(x // g for x in v) if g > 1 else tuple(v)


def dd(rays, c):
    s = [dot(c, r) for r in rays]
    z = [frozenset(i for i in range(N) if r[i] == 0) for r in rays]
    out = [rays[j] for j in range(len(rays)) if s[j] == 0]
    P = [j for j in range(len(rays)) if s[j] > 0]
    Q = [j for j in range(len(rays)) if s[j] < 0]
    for p in P:
        for q in Q:
            zz = z[p] & z[q]
            if any(r != p and r != q and zz <= z[r] for r in range(len(rays))):
                continue
            w = [s[p] * rays[q][i] - s[q] * rays[p][i] for i in range(N)]
            out.append(prim(w))
    return out


def open_nonempty(rays):
    return all(any(r[i] > 0 for r in rays) for i in range(N))


def status(rays, c):
    pos = any(dot(c, r) > 0 for r in rays)
    neg = any(dot(c, r) < 0 for r in rays)
    if pos and neg:
        return 1
    if not pos and not neg:
        return 0
    return 2


def exact_phase1(A, b):
    """find y >= 0 with A y = b (A: list of rows of Fractions). Return y or None."""
    m = len(A); nv = len(A[0])
    T = []
    for i in range(m):
        row = A[i][:]; rhs = b[i]
        if rhs < 0:
            row = [-x for x in row]; rhs = -rhs
        T.append(row + [Fraction(1) if j == i else Fraction(0) for j in range(m)] + [rhs])
    basis = [nv + i for i in range(m)]
    tot = nv + m
    z = [sum(T[i][j] for i in range(m)) for j in range(tot + 1)]
    for i in range(m):
        z[nv + i] -= 1
    while True:
        enter = next((j for j in range(tot) if j not in basis and z[j] > 0), None)
        if enter is None:
            break
        best = None
        for i in range(m):
            if T[i][enter] > 0:
                ratio = T[i][tot] / T[i][enter]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        i = best[1]
        pv = T[i][enter]
        T[i] = [x / pv for x in T[i]]
        for k in range(m):
            if k != i and T[k][enter] != 0:
                f = T[k][enter]
                T[k] = [a - f * cc for a, cc in zip(T[k], T[i])]
        f = z[enter]
        z = [a - f * cc for a, cc in zip(z, T[i])]
        basis[i] = enter
    if z[tot] != 0:
        return None
    y = [Fraction(0)] * tot
    for i in range(m):
        y[basis[i]] = T[i][tot]
    return y[:nv]


def farkas(path_gaps, cgap):
    """mu with cgap - sum mu_i path_gaps[i] = lambda >= 0 (or <= 0), lambda != 0."""
    r = len(path_gaps)
    for sign in (1, -1):
        # unknowns: lambda (N), mu+ (r), mu- (r); equations: lambda + sum (mu+ - mu-) g_i = sign*c
        A = []
        for m in range(N):
            row = [Fraction(1) if j == m else Fraction(0) for j in range(N)]
            row += [Fraction(path_gaps[i][m]) for i in range(r)]
            row += [Fraction(-path_gaps[i][m]) for i in range(r)]
            A.append(row)
        b = [Fraction(sign * cgap[m]) for m in range(N)]
        y = exact_phase1(A, b)
        if y is not None:
            lam = y[:N]
            if any(l != 0 for l in lam):
                mu = [sign * (y[N + i] - y[N + r + i]) for i in range(r)]
                return mu
    return None


def parity_cert(path_x):
    kb = int_kernel_basis(path_x, N)
    if has_all_odd_vector(kb, N):
        return None
    # Z-basis of the saturated relation lattice = integer kernel of kb (as rows)
    W = int_kernel_basis(kb, N) if kb else [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    w = next(v for v in W if sum(v) % 2 != 0)
    # express w as rational combination of path relations (solve exactly)
    r = len(path_x)
    A = [[Fraction(path_x[i][m]) for i in range(r)] for m in range(N)]
    # least: Gaussian elimination on A mu = w
    M = [A[m] + [Fraction(w[m])] for m in range(N)]
    piv = []
    row = 0
    for col in range(r):
        pr = next((i for i in range(row, N) if M[i][col] != 0), None)
        if pr is None:
            continue
        M[row], M[pr] = M[pr], M[row]
        f = M[row][col]
        M[row] = [x / f for x in M[row]]
        for i in range(N):
            if i != row and M[i][col] != 0:
                g = M[i][col]
                M[i] = [a - g * bb for a, bb in zip(M[i], M[row])]
        piv.append(col); row += 1
    assert all(M[i][r] == 0 for i in range(row, N)), "w not in span"
    mu = [Fraction(0)] * r
    for i, col in enumerate(piv):
        mu[col] = M[i][r]
    return w, mu


def main():
    subsets = list(combinations(range(N), K + 1))
    nodes = []
    root_rays = [tuple(1 if i == j else 0 for j in range(N)) for i in range(N)]

    def rec(path, rays):
        nid = len(nodes)
        node = {"id": nid, "path": [[list(U), list(e)] for U, e in path]}
        nodes.append(node)
        best = None
        for T in subsets:
            sts = [(rel, status(rays, gapvec(xvec(*rel)))) for rel in sb_relations(T)]
            if any(s == 0 for _, s in sts):
                continue
            nv = sum(1 for _, s in sts if s == 1)
            if best is None or nv < best[1]:
                best = (T, nv, sts)
        path_x = [xvec(U, e) for U, e in path]
        if best is None:
            pc = parity_cert(path_x)
            if pc is None:
                node["type"] = "COUNTEREXAMPLE"
                print("COUNTEREXAMPLE path", path)
                return
            w, mu = pc
            node["type"] = "leaf"
            node["w"] = w
            node["mu"] = [str(x) for x in mu]
            return
        T, nv, sts = best
        node["type"] = "branch"
        node["T"] = list(T)
        entries = []
        path_gaps = [gapvec(x) for x in path_x]
        for rel, s in sts:
            U, e = rel
            if s == 1:
                r2 = dd(rays, gapvec(xvec(U, e)))
                assert open_nonempty(r2)
                cid = len(nodes)
                entries.append({"rel": [list(U), list(e)], "child": cid})
                rec(path + [rel], r2)
            else:
                mu = farkas(path_gaps, gapvec(xvec(U, e)))
                assert mu is not None
                entries.append({"rel": [list(U), list(e)], "farkas": [str(x) for x in mu]})
        node["entries"] = entries

    rec([], root_rays)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "cert_f4.json")
    json.dump({"n": N, "k": K, "nodes": nodes}, open(out, "w"))
    types = {}
    for nd in nodes:
        types[nd["type"]] = types.get(nd["type"], 0) + 1
    print("nodes", len(nodes), types, "written", out)


if __name__ == "__main__":
    main()
