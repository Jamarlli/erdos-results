"""Build multiplication tables of small groups for the Cayley-graph search.

Usage: python groups.py OUTDIR NMIN NMAX
Writes OUTDIR/<name>.grp : int32 n, then n*n int32 table (row g, col h -> g*h).
Families: split metacyclic Z_m x|_r Z_k, Z_m^2 x| Z_k (matrix action),
SL(2,p), PSL(2,p), PGL(2,p), and direct products of these with Z_2, Z_3, Z_2^2.
"""
import sys, os, itertools
import numpy as np
from math import gcd


def closure(gens, mul, ident):
    elems = [ident]
    index = {ident: 0}
    frontier = [ident]
    while frontier:
        nf = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in index:
                    index[y] = len(elems)
                    elems.append(y)
                    nf.append(y)
        frontier = nf
    return elems, index


def table(elems, index, mul):
    n = len(elems)
    T = np.empty((n, n), dtype=np.int32)
    for i, x in enumerate(elems):
        T[i] = [index[mul(x, y)] for y in elems]
    return T


def metacyclic(m, k, r):
    def mul(x, y):
        a, b = x
        c, d = y
        return ((a + pow(r, b, m) * c) % m, (b + d) % k)
    elems = [(a, b) for a in range(m) for b in range(k)]
    return elems, {e: i for i, e in enumerate(elems)}, mul


def matpow2(A, e, m):
    R = ((1, 0), (0, 1))
    while e:
        if e & 1:
            R = mm(R, A, m)
        A = mm(A, A, m)
        e >>= 1
    return R


def mm(A, B, m):
    return (((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % m, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % m),
            ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % m, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % m))


def sq_semidirect(m, k, A):
    pw = [matpow2(A, b, m) for b in range(k)]
    def mul(x, y):
        a1, a2, b = x
        c1, c2, d = y
        P = pw[b]
        return ((a1 + P[0][0] * c1 + P[0][1] * c2) % m, (a2 + P[1][0] * c1 + P[1][1] * c2) % m, (b + d) % k)
    elems = [(a1, a2, b) for a1 in range(m) for a2 in range(m) for b in range(k)]
    return elems, {e: i for i, e in enumerate(elems)}, mul


def linear2(p, kind):
    def norm(A):
        if kind == 'SL':
            return A
        # projective: scale so first nonzero entry is 1 (PGL) / is in canonical rep of +-1 (PSL)
        flat = [A[0][0], A[0][1], A[1][0], A[1][1]]
        f = next(v for v in flat if v)
        if kind == 'PGL':
            inv = pow(f, p - 2, p)
            return tuple(tuple((v * inv) % p for v in row) for row in A)
        # PSL: choose between A and -A
        if f > p - f:
            return tuple(tuple((-v) % p for v in row) for row in A)
        return A
    def mul(x, y):
        return norm(mm(x, y, p))
    elems = []
    for a, b, c, d in itertools.product(range(p), repeat=4):
        det = (a * d - b * c) % p
        if kind in ('SL', 'PSL') and det != 1:
            continue
        if kind == 'PGL' and det == 0:
            continue
        A = norm(((a, b), (c, d)))
        elems.append(A)
    elems = sorted(set(elems))
    return elems, {e: i for i, e in enumerate(elems)}, mul


def direct(T1, T2):
    n1, n2 = len(T1), len(T2)
    T = (T1[:, None, :, None] * n2 + T2[None, :, None, :]).reshape(n1 * n2, n1 * n2)
    return T.astype(np.int32)


def cyc(n):
    a = np.arange(n)
    return ((a[:, None] + a[None, :]) % n).astype(np.int32)


def is_prime(p):
    return p > 1 and all(p % q for q in range(2, int(p ** 0.5) + 1))


def gen_all(nmin, nmax):
    out = []
    # base groups up to nmax, keyed by order, as (name, builder)
    base = []
    for n in range(2, nmax + 1):
        for k in range(2, n + 1):
            if n % k:
                continue
            m = n // k
            seen = set()
            for r in range(1, m if m > 1 else 2):
                if m > 1 and gcd(r, m) != 1:
                    continue
                if pow(r, k, m) != 1 % m:
                    continue
                # identify r up to powers generating the same subgroup
                sub = frozenset(pow(r, j, m) for j in range(k)) if m > 1 else frozenset([0])
                key = (sub, r if False else None)
                if sub in seen:
                    continue
                seen.add(sub)
                base.append((n, f"meta_{m}_{k}_{r}", ('meta', m, k, r)))
    for p in [3, 5, 7, 11, 13]:
        for kind, order in (('PSL', p * (p * p - 1) // 2), ('SL', p * (p * p - 1)), ('PGL', p * (p * p - 1))):
            base.append((order, f"{kind}2_{p}", ('lin', p, kind)))
    for m in range(3, 40):
        for k in range(2, 13):
            n = m * m * k
            if n > nmax or n < 8:
                continue
            # a few matrices of order dividing k
            cnt = 0
            for a, b, c, d in itertools.product(range(m), repeat=4):
                if cnt >= 4:
                    break
                if gcd((a * d - b * c) % m, m) != 1:
                    continue
                A = ((a, b), (c, d))
                if matpow2(A, k, m) != ((1, 0), (0, 1)):
                    continue
                if any(matpow2(A, j, m) == ((1, 0), (0, 1)) for j in range(1, k)):
                    continue
                if b == 0 and c == 0:
                    continue
                base.append((n, f"sq_{m}_{k}_{a}{b}{c}{d}", ('sq', m, k, A)))
                cnt += 1
    return base


def build(spec):
    if spec[0] == 'meta':
        _, m, k, r = spec
        e, i, mul = metacyclic(m, k, r)
    elif spec[0] == 'lin':
        _, p, kind = spec
        e, i, mul = linear2(p, kind)
    else:
        _, m, k, A = spec
        e, i, mul = sq_semidirect(m, k, A)
    return table(e, i, mul)


if __name__ == '__main__':
    outdir, nmin, nmax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    only = sys.argv[4] if len(sys.argv) > 4 else None
    os.makedirs(outdir, exist_ok=True)
    base = gen_all(nmin, nmax)
    smalls = {'Z2': cyc(2), 'Z3': cyc(3), 'Z4': cyc(4), 'Z2Z2': direct(cyc(2), cyc(2))}
    cnt = 0
    for n, name, spec in base:
        targets = []
        if nmin <= n <= nmax:
            targets.append((name, None))
        for sname, S in smalls.items():
            if nmin <= n * len(S) <= nmax and spec[0] != 'meta':
                targets.append((name + 'x' + sname, S))
            elif nmin <= n * len(S) <= nmax and spec[0] == 'meta' and sname in ('Z2', 'Z2Z2', 'Z3'):
                targets.append((name + 'x' + sname, S))
        if not targets:
            continue
        if only and only not in name:
            continue
        T = build(spec)
        for tname, S in targets:
            TT = T if S is None else direct(T, S)
            nn = len(TT)
            if nn % 2:
                continue  # need an involution for odd degree; skip odd orders
            with open(os.path.join(outdir, tname + '.grp'), 'wb') as f:
                np.array([nn], dtype=np.int32).tofile(f)
                TT.astype(np.int32).tofile(f)
            cnt += 1
    print('written', cnt)
