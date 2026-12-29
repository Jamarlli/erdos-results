"""Referee check of the d <= 9 genus-1 classification (NOTES section K), written from scratch.

Method (different from torsgen.gp / verify_all.gp, which work exactly over Q(t)):
for many primes p and EVERY parameter value t in F_p, build the Tate curve over F_p, the torsion
group G = <P> (+ E[2](F_p) when it splits and N is even), and for every Q in G with dQ = O the
function with divisor d(Q) - d(O), obtained by LOCAL POWER-SERIES EXPANSION at Q (Newton on the
curve equation) and linear algebra in L(dO).  Then test every 4-subset containing O for rank < 4.
The set of t in F_p with a dependent subset is compared with the roots mod p of the special
polynomials claimed in data/s3/torsgen_all_d_le_9.txt.  A missed rational (or any) factor would
show up as extra t for every p; a spurious one as missing t.
usage: referee_fp.py [pmin pmax [N]]
"""
import sys
from itertools import combinations

def inv(a, p):
    return pow(a % p, p - 2, p)

def tate_bc(N, t, p):
    """(b, c) of Kubert's Tate normal form; None if a denominator vanishes."""
    if N == 4:
        return t % p, 0
    if N == 5:
        return t % p, t % p
    if N == 6:
        return (t + t * t) % p, t % p
    if N == 7:
        return (t ** 3 - t ** 2) % p, (t * t - t) % p
    if N == 8:
        if t % p == 0:
            return None
        b = (2 * t - 1) * (t - 1) % p
        return b, b * inv(t, p) % p
    if N == 9:
        c = t * t * (t - 1) % p
        return c * (t * t - t + 1) % p, c
    raise ValueError

def ainv(b, c, p):
    return [(1 - c) % p, (-b) % p, (-b) % p, 0, 0]

def disc(A, p):
    a1, a2, a3, a4, a6 = A
    b2 = a1 * a1 + 4 * a2; b4 = 2 * a4 + a1 * a3; b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return (-b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6) % p

def add(A, P1, P2, p):
    a1, a2, a3, a4, a6 = A
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1; x2, y2 = P2
    if x1 == x2:
        if (y1 + y2 + a1 * x2 + a3) % p == 0:
            return None
        l = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) * inv(2 * y1 + a1 * x1 + a3, p) % p
    else:
        l = (y2 - y1) * inv(x2 - x1, p) % p
    nu = (y1 - l * x1) % p
    x3 = (l * l + a1 * l - a2 - x1 - x2) % p
    y3 = (-(l + a1) * x3 - nu - a3) % p
    return (x3, y3)

def order(A, P, p, cap=40):
    R, k = P, 1
    while R is not None:
        R = add(A, R, P, p); k += 1
        if k > cap:
            return None
    return k

# ---- truncated power series mod p (lists of length n)
def smul(a, b, n, p):
    r = [0] * n
    for i, ai in enumerate(a):
        if ai:
            for j in range(n - i):
                r[i + j] = (r[i + j] + ai * b[j]) % p
    return r

def sinv(a, n, p):
    r = [0] * n
    r[0] = inv(a[0], p)
    for k in range(1, n):
        s = 0
        for j in range(1, k + 1):
            s += a[j] * r[k - j]
        r[k] = (-s * r[0]) % p
    return r

def local_xy(A, Q, n, p):
    """x, y as power series (n terms) in a uniformizer at the affine point Q."""
    a1, a2, a3, a4, a6 = A
    x0, y0 = Q
    Fy = (2 * y0 + a1 * x0 + a3) % p
    if Fy:
        X = [x0, 1] + [0] * (n - 2)
        Y = [y0] + [0] * (n - 1)
        for _ in range(n + 1):  # Newton / fixed point, plenty of iterations
            X2 = smul(X, X, n, p); X3 = smul(X2, X, n, p); Y2 = smul(Y, Y, n, p)
            XY = smul(X, Y, n, p)
            F = [(Y2[i] + a1 * XY[i] + a3 * Y[i] - X3[i] - a2 * X2[i] - a4 * X[i] - (a6 if i == 0 else 0)) % p for i in range(n)]
            D = [(2 * Y[i] + a1 * X[i] + (a3 if i == 0 else 0)) % p for i in range(n)]
            corr = smul(F, sinv(D, n, p), n, p)
            Y = [(Y[i] - corr[i]) % p for i in range(n)]
        return X, Y
    # vertical tangent: uniformizer y - y0
    Y = [y0, 1] + [0] * (n - 2)
    X = [x0] + [0] * (n - 1)
    for _ in range(n + 1):
        X2 = smul(X, X, n, p); X3 = smul(X2, X, n, p); Y2 = smul(Y, Y, n, p)
        XY = smul(X, Y, n, p)
        F = [(Y2[i] + a1 * XY[i] + a3 * Y[i] - X3[i] - a2 * X2[i] - a4 * X[i] - (a6 if i == 0 else 0)) % p for i in range(n)]
        Dx = [(a1 * Y[i] - 3 * X2[i] - 2 * a2 * X[i] - (a4 if i == 0 else 0)) % p for i in range(n)]
        corr = smul(F, sinv(Dx, n, p), n, p)
        X = [(X[i] - corr[i]) % p for i in range(n)]
    return X, Y

def kernel(M, ncols, p):
    """basis of right kernel of M (list of rows) mod p."""
    M = [r[:] for r in M]
    piv = []
    r = 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        iv = inv(M[r][c], p)
        M[r] = [v * iv % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(vi - f * vr) % p for vi, vr in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * ncols; v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-M[i][fc]) % p
        basis.append(v)
    return basis

def rank(vecs, p):
    n = len(vecs[0])
    return n - len(kernel([list(col) for col in zip(*vecs)], len(vecs), p)) if False else _rank(vecs, p)

def _rank(vecs, p):
    M = [v[:] for v in vecs]
    r = 0
    ncol = len(M[0])
    for c in range(ncol):
        pr = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        iv = inv(M[r][c], p)
        M[r] = [v * iv % p for v in M[r]]
        for i in range(r + 1, len(M)):
            if M[i][c] % p:
                f = M[i][c]
                M[i] = [(vi - f * vr) % p for vi, vr in zip(M[i], M[r])]
        r += 1
    return r

def section(A, Q, d, p):
    """coefficients in basis x^0..x^{d//2}, y x^0..y x^{(d-3)//2} of f with div f = d(Q) - d(O)."""
    nb = d // 2 + 1 + (d - 3) // 2 + 1
    assert nb == d
    if Q is None:
        return [1] + [0] * (d - 1)
    X, Yv = local_xy(A, Q, d, p)
    pw = [[1] + [0] * (d - 1)]
    for i in range(1, d // 2 + 1):
        pw.append(smul(pw[-1], X, d, p))
    cols = pw[:d // 2 + 1] + [smul(pw[i], Yv, d, p) for i in range((d - 3) // 2 + 1)]
    M = [[cols[j][k] for j in range(d)] for k in range(d)]  # rows = series coefficients 0..d-1
    K = kernel(M, d, p)
    if len(K) != 1:
        raise RuntimeError("kernel dim %d at Q=%s" % (len(K), Q))
    return K[0]

def two_torsion(A, p):
    a1, a2, a3, a4, a6 = A
    pts = []
    for x in range(p):
        # 2-torsion: y = -(a1 x + a3)/2 on the curve
        y = (-(a1 * x + a3)) * inv(2, p) % p
        if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % p == 0:
            pts.append((x, y))
    return pts

def dependent_subsets(A, P, N, d, p, use2):
    G = [None]
    R = P
    while R is not None:
        G.append(R); R = add(A, R, P, p)
    if use2:
        tt = two_torsion(A, p)
        if len(tt) == 3:
            extra = [T for T in tt if T not in G]
            if extra:
                Q2 = extra[0]
                G = G + [add(A, Q2, g, p) for g in G]
    # keep Q with dQ = O
    sel = []
    for Q in G:
        R, k = None, 0
        for _ in range(d):
            R = add(A, R, Q, p)
        if R is None:
            sel.append(Q)
    secs = {Q: section(A, Q, d, p) for Q in sel}
    others = [Q for Q in sel if Q is not None]
    dep = []
    for S in combinations(others, 3):
        vecs = [secs[None]] + [secs[Q] for Q in S]
        if _rank(vecs, p) < 4:
            dep.append(S)
    return dep, len(sel)

def polyroots(coeffs, p):
    """roots in F_p of integer polynomial given high->low."""
    out = set()
    for z in range(p):
        v = 0
        for c in coeffs:
            v = (v * z + c) % p
        if v == 0:
            out.add(z)
    return out

def ratfun(num, den, p):
    """map z -> num(z)/den(z), num/den as callables; returns dict on F_p (skip poles)."""
    m = {}
    for z in range(p):
        dn = den(z) % p
        if dn:
            m[z] = num(z) * inv(dn, p) % p
    return m

# claimed special polynomials (from data/s3/torsgen_all_d_le_9.txt), high -> low coefficients
CLAIM = {
    (5, 5): [[1, -1, -1]],
    (6, 6): [[4, 1]],
    (7, 7): [],
    (4, 8): [[2, 1]],
    (8, 8): [[14, -28, 22, -8, 1]],
    (9, 9): [],
}
CLAIM2 = {  # 2 x N families, polynomials in tau
    (6, 6): [[1, -8, 31], [1, -4, 19], [3, -18, 47]],
    (4, 8): [[16, 0, 7], [112, 0, 1]],
    (8, 8): [[1, 16, 120, 544, 1760, 4352, 7680, 8192, 4096],
             [1, 16, 72, -32, -736, -256, 4608, 8192, 4096]],
}

def tau_map(N, p):
    """Kubert's 2xN parametrisation tau -> Z/N parameter t (as in torsgen.gp)."""
    if N == 4:   # b = tau^2 - 1/16
        return ratfun(lambda z: 16 * z * z - 1, lambda z: 16, p)
    if N == 6:   # c = (10 - 2 tau)/(tau^2 - 9)
        return ratfun(lambda z: 10 - 2 * z, lambda z: z * z - 9, p)
    if N == 8:   # u = 2(tau + 4)/(8 - tau^2)
        return ratfun(lambda z: 2 * (z + 4), lambda z: 8 - z * z, p)

def primes(a, b):
    return [q for q in range(a, b) if q > 1 and all(q % r for r in range(2, int(q ** .5) + 1))]

def main():
    pmin, pmax = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (53, 140)
    fams = [(5, 5), (6, 6), (7, 7), (4, 8), (8, 8), (9, 9)]
    if len(sys.argv) > 3:
        fams = [f for f in fams if f[0] == int(sys.argv[3])]
    for (N, d) in fams:
        use2 = (N % 2 == 0)
        mism = 0
        tot_found = 0
        cover_bad = 0
        for p in primes(pmin, pmax):
            found = set(); split_t = set()
            for t in range(p):
                bc = tate_bc(N, t, p)
                if bc is None:
                    continue
                A = ainv(*bc, p)
                if disc(A, p) == 0:
                    continue
                if order(A, (0, 0), p) != N:
                    continue
                if use2 and len(two_torsion(A, p)) == 3:
                    split_t.add(t)
                dep, ns = dependent_subsets(A, (0, 0), N, d, p, use2)
                if dep:
                    found.add(t)
            claimed = set()
            for f in CLAIM[(N, d)]:
                claimed |= polyroots(f, p)
            if use2:
                tm = tau_map(N, p)
                for f in CLAIM2[(N, d)]:
                    for z in polyroots(f, p):
                        if z in tm:
                            claimed.add(tm[z])
                # coverage of Kubert's 2xN parametrisation mod p
                img = set(tm.values())
                cover_bad += len(split_t - img)
            # restrict claimed to good t (nonsingular, exact order N)
            good = set()
            for t in claimed:
                bc = tate_bc(N, t, p)
                if bc is None:
                    continue
                A = ainv(*bc, p)
                if disc(A, p) and order(A, (0, 0), p) == N:
                    good.add(t)
            tot_found += len(found)
            if found != good:
                mism += 1
                print("  N=%d d=%d p=%d MISMATCH found-claimed=%s claimed-found=%s" % (N, d, p, sorted(found - good), sorted(good - found)))
        print("N=%d d=%d (2-torsion ext=%s): primes %d..%d, total special t found %d, primes with mismatch %d, split t not covered by tau-map %d" % (N, d, use2, pmin, pmax, tot_found, mism, cover_bad))
        sys.stdout.flush()

if __name__ == "__main__":
    main()
