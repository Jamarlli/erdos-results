"""Referee check of the degree-10 [-1]-symmetric eliminations (NOTES section L(c)), from scratch.

For each prime p and every b in F_p (E_b: y^2 + (1-b)xy - by = x^3 - bx^2, T = (0,0)):
  * sigma_k (divisor 5(kT) - 5(O)) by local power-series expansion at kT (referee_fp.section);
  * g_k = (y - y(-kT))/(x - x(kT));
  * s_j = sigma_k g_k^j (j = 0..5) as elements of L(10 O), found by INTERPOLATION from their values at
    the F_p-points of E_b (overdetermined, consistency is checked);
  * f(c) = sum_j C(5,j)(-c)^(5-j) s_j, split into even part (poly in x, deg <= 5) and odd part.
Conditions (necessary, over F_p-bar in the c's), tested by univariate gcds and by resultants in
c2 with formal degrees, interpolated in c1:
  ii_k : catalecticant(even f_k(c)) has rank <= 2                       (type (0,0,k,-k))
  kk_k : odd f_k(c1) || odd f_k(c2), c1 != c2  (2x2 minors / (c1 - c2)) (type (k,-k,k,-k) anti)
  12   : odd f_1(c1) || odd f_2(c2)                                     (type (1,4,2,3) anti)
  sym12, sym11, sym22 : even parts parallel (c1 != c2 when same pencil) (invariant relations)
Output: the b in F_p satisfying each condition; compare with the roots mod p of the claimed G(b)
(data/s3/referee_d10_claimed.txt).  Bivariate conditions use the method of 2x2 minors directly,
not the kernel-pencil reformulation of d10exact.gp.
usage: referee_d10.py p [types...]
"""
import sys
from referee_fp import inv, add, section, smul, kernel

def poly_trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a

def poly_divmod(a, b, p):
    a = poly_trim(a, p); b = poly_trim(b, p)
    q = [0] * max(len(a) - len(b) + 1, 0)
    ib = inv(b[-1], p)
    while len(a) >= len(b) and a:
        f = a[-1] * ib % p
        sh = len(a) - len(b)
        q[sh] = f
        for i, bi in enumerate(b):
            a[sh + i] = (a[sh + i] - f * bi) % p
        a = poly_trim(a, p)
    return q, a

def poly_gcd(a, b, p):
    a = poly_trim(a, p); b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    return a

def peval(a, z, p):
    v = 0
    for c in reversed(a):
        v = (v * z + c) % p
    return v

def pmul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return r

def psub(a, b, p):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]

def det(M, p):
    M = [r[:] for r in M]
    n = len(M); d = 1
    for c in range(n):
        pr = next((i for i in range(c, n) if M[i][c] % p), None)
        if pr is None:
            return 0
        if pr != c:
            M[c], M[pr] = M[pr], M[c]; d = -d
        d = d * M[c][c] % p
        iv = inv(M[c][c], p)
        for i in range(c + 1, n):
            if M[i][c] % p:
                f = M[i][c] * iv % p
                M[i] = [(vi - f * vc) % p for vi, vc in zip(M[i], M[c])]
    return d % p

def sylvester_res(f, g, df, dg, p):
    """resultant with formal degrees df, dg (f, g coefficient lists low->high, padded)."""
    f = (f + [0] * (df + 1))[:df + 1]; g = (g + [0] * (dg + 1))[:dg + 1]
    n = df + dg
    if n == 0:
        return 1
    M = []
    for i in range(dg):
        row = [0] * n
        for j in range(df + 1):
            row[i + j] = f[df - j]
        M.append(row)
    for i in range(df):
        row = [0] * n
        for j in range(dg + 1):
            row[i + j] = g[dg - j]
        M.append(row)
    return det(M, p)

def interpolate(xs, ys, p):
    """Lagrange interpolation, returns coefficient list low->high."""
    n = len(xs)
    res = [0] * n
    for i in range(n):
        num = [1]; den = 1
        for j in range(n):
            if j != i:
                num = pmul(num, [(-xs[j]) % p, 1], p)
                den = den * (xs[i] - xs[j]) % p
        f = ys[i] * inv(den, p) % p
        for k in range(len(num)):
            res[k] = (res[k] + f * num[k]) % p
    return res

def curve(b, p):
    return [(1 - b) % p, (-b) % p, (-b) % p, 0, 0]

def disc_ok(b, p):
    return b % p != 0 and (b * b - 11 * b - 1) % p != 0

def points(A, p):
    a1, a2, a3, a4, a6 = A
    pts = []
    for x in range(p):
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % p == 0:
                pts.append((x, y))
    return pts

def eval_basis(v, d, P, p):
    """value at affine P of element with coords v in basis x^0..x^{d//2}, y x^0..y x^{(d-3)//2}."""
    x, y = P
    na = d // 2 + 1
    s = 0
    for i in range(na):
        s += v[i] * pow(x, i, p)
    for i in range((d - 3) // 2 + 1):
        s += v[na + i] * pow(x, i, p) * y
    return s % p

def pencil_vectors(A, b, k, pts, p):
    """for f(c) = sigma_k (g_k - c)^5: returns (Ev, Bv): lists of 6 and 4 polynomials in c (low->high)."""
    T = (0, 0)
    kT = None
    for _ in range(k):
        kT = add(A, kT, T, p)
    mkT = None
    for _ in range(5 - k):
        mkT = add(A, mkT, T, p)
    sig = section(A, kT, 5, p)
    xk = kT[0]; ym = mkT[1]
    use = [P for P in pts if P[0] != xk]
    # s_j values
    rows = []
    for P in use:
        rows.append([pow(P[0], i, p) for i in range(6)] + [pow(P[0], i, p) * P[1] % p for i in range(4)])
    svec = []
    for j in range(6):
        vals = []
        for P in use:
            g = (P[1] - ym) * inv(P[0] - xk, p) % p
            vals.append(eval_basis(sig, 5, P, p) * pow(g, j, p) % p)
        # solve rows * coef = vals (overdetermined)
        M = [r + [v] for r, v in zip(rows, vals)]
        K = kernel(M, 11, p)
        sol = [v for v in K if v[10] % p]
        if len(K) != 1 or not sol:
            raise RuntimeError("interpolation failed b=%d k=%d j=%d (kernel %d)" % (b, k, j, len(K)))
        v = sol[0]; f = (-inv(v[10], p)) % p
        svec.append([vi * f % p for vi in v[:10]])
    a1 = (1 - b) % p; a3 = (-b) % p
    # f(c) = sum_j C(5,j) (-c)^(5-j) s_j ; coefficient of c^e: C(5,j) (-1)^(5-j) with e = 5-j
    from math import comb
    coeffs_c = []  # coeffs_c[e] = 10-vector
    for e in range(6):
        j = 5 - e
        f = comb(5, j) * (-1) ** e % p
        coeffs_c.append([f * t % p for t in svec[j]])
    Ev = []
    Bv = []
    for i in range(6):  # even part coefficient of x^i: A_i - (a1 B_{i-1} + a3 B_i)/2
        Ev.append([0] * 6)
    for i in range(4):
        Bv.append([0] * 6)
    h = inv(2, p)
    for e in range(6):
        v = coeffs_c[e]
        Acf = v[:6]; Bcf = v[6:]
        for i in range(6):
            val = Acf[i]
            if i - 1 >= 0 and i - 1 < 4:
                val -= a1 * Bcf[i - 1] * h
            if i < 4:
                val -= a3 * Bcf[i] * h
            Ev[i][e] = val % p
        for i in range(4):
            Bv[i][e] = Bcf[i]
    return Ev, Bv

def cat_minors(Ev, p):
    """3x3 minors of the 3x4 catalecticant of sum_j a_j x^j, a_j polys in c; returns polys in c."""
    from math import comb
    from itertools import combinations
    Ac = [[t * inv(comb(5, j), p) % p for t in Ev[j]] for j in range(6)]
    C = [[Ac[i + j] for j in range(4)] for i in range(3)]
    out = []
    for S in combinations(range(4), 3):
        m = [[C[i][S[j]] for j in range(3)] for i in range(3)]
        # det of 3x3 with polynomial entries
        t = []
        for (i0, i1, i2), sg in [((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((1, 0, 2), -1), ((2, 1, 0), -1)]:
            pr = pmul(pmul(m[0][i0], m[1][i1], p), m[2][i2], p)
            if sg < 0:
                pr = [(-x) % p for x in pr]
            t = psub(t, [(-x) % p for x in pr], p)
        out.append(poly_trim(t, p))
    return out

def univ_common(polys, p):
    g = []
    for f in polys:
        g = poly_gcd(g, f, p) if g else poly_trim(f, p)
        if g and len(g) == 1:
            return False
    return bool(g) and len(g) > 1

def biv_minors(V1, V2, same, p):
    """polynomial families for V1(c1) || V2(c2): all 2x2 minors (divided by c2 - c1 if same)."""
    from itertools import combinations
    fams = []
    for (i, j) in combinations(range(len(V1)), 2):
        def f(c1, i=i, j=j):
            u_i = peval(V1[i], c1, p); u_j = peval(V1[j], c1, p)
            return psub([u_i * t % p for t in V2[j]], [u_j * t % p for t in V2[i]], p)
        fams.append(f)
    return fams

def biv_diffs(V1, V2, p):
    """polynomial families for V1(c1) = V2(c2) componentwise."""
    fams = []
    for i in range(len(V1)):
        def f(c1, i=i):
            u = peval(V1[i], c1, p)
            return psub([u], V2[i], p)
        fams.append(f)
    return fams

def biv_common(fams, same, p, maxpairs=4):
    """exists (c1, c2) over F_p-bar (c1 != c2 if same) with all fams(c1)(c2) = 0?  Necessary test:
    gcd over pairs of Res_{c2} (formal degree) of two families, interpolated in c1."""
    from itertools import combinations
    dc = 5
    dq = dc - 1 if same else dc
    D = 2 * dc * dq + 2
    xs = list(range(D + 1))
    def at(c1, f):
        m = (f(c1) + [0] * 6)[:6]
        if same:
            if poly_trim(m, p):
                q, r = poly_divmod(m, [(-c1) % p, 1], p)
                if r:
                    raise RuntimeError("not divisible by c2 - c1")
            else:
                q = []
            m = (q + [0] * 5)[:5]
        return m
    g = None
    cnt = 0
    for (fa, fb) in combinations(fams, 2):
        ys = [sylvester_res(at(c1, fa), at(c1, fb), dq, dq, p) for c1 in xs]
        R = poly_trim(interpolate(xs, ys, p), p)
        if not R:
            continue
        g = R if g is None else poly_gcd(g, R, p)
        cnt += 1
        if len(g) <= 1:
            return False
        if cnt >= maxpairs:
            break
    return g is not None and len(g) > 1

def main():
    p = int(sys.argv[1])
    types = sys.argv[2:] or ["ii1", "ii2", "kk1", "kk2", "sym11", "sym22", "12", "sym12"]
    res = {t: [] for t in types}
    for b in range(p):
        if not disc_ok(b, p):
            continue
        A = curve(b, p)
        pts = points(A, p)
        E1, B1 = pencil_vectors(A, b, 1, pts, p)
        E2, B2 = pencil_vectors(A, b, 2, pts, p)
        # sanity: x^5 coefficient of even part is the constant 1 (as claimed in d10exact.gp)
        for Ev in (E1, E2):
            if poly_trim(Ev[5], p) != [1]:
                raise RuntimeError("x^5 coefficient of even part is %s at b=%d" % (Ev[5], b))
        for t in types:
            if t == "ii1":
                ok = univ_common(cat_minors(E1, p), p)
            elif t == "ii2":
                ok = univ_common(cat_minors(E2, p), p)
            elif t == "kk1":
                ok = biv_common(biv_minors(B1, B1, True, p), True, p)
            elif t == "kk2":
                ok = biv_common(biv_minors(B2, B2, True, p), True, p)
            elif t == "12":
                ok = biv_common(biv_minors(B1, B2, False, p), False, p)
            elif t == "sym12":
                ok = biv_common(biv_diffs(E1[:5], E2[:5], p), False, p)
            elif t == "sym11":
                ok = biv_common(biv_diffs(E1[:5], E1[:5], p), True, p)
            elif t == "sym22":
                ok = biv_common(biv_diffs(E2[:5], E2[:5], p), True, p)
            if ok:
                res[t].append(b)
    for t in types:
        print("MINE", t, p, res[t])
        sys.stdout.flush()

if __name__ == "__main__":
    main()
