# Independent checker for the j-side certificate data/k<k>_jside.txt.gz.
# Plain Python integers and fractions only (no sympy, no PARI, no gmpy2).
# Usage: check.py k [part nparts]   (with parts: part 0 also checks the polynomial conditions;
#        the parts together cover every bracket line; line i must carry j = sigma*(i+1))
# It (1) rebuilds Q, S, D from scratch by a different method (power-series square root in 1/X),
#    (2) checks they agree with the certificate,
#    (3) proves, with its own Sturm-sequence code, the sign conditions on [X1, oo),
#    (4) checks J and every bracket line exactly.
import sys, os, gzip
from fractions import Fraction
from math import gcd

# ---------- integer polynomial helpers, coefficient lists low -> high ----------
def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a
def add(a, b):
    n = max(len(a), len(b)); return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])
def neg(a): return [-c for c in a]
def sub(a, b): return add(a, neg(b))
def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return trim(r)
def scal(c, a): return trim([c * x for x in a])
def deriv(a): return trim([i * a[i] for i in range(1, len(a))] or [0])
def ev(a, x):
    r = 0
    for c in reversed(a):
        r = r * x + c
    return r
def deg(a): return len(trim(a)) - 1

# ---------- (1) Q, S, D via power-series square root ----------
def build(k):
    m = k // 2
    F = [2 ** k]  # will add product below
    P = [1]
    for i in range(1, m + 1):
        P = mul(P, [-(2 * i - 1) ** 2, 0, 1])
    F = add(P, [2 ** k])
    # reversed: f(t) = t^{2m} F(1/t) = sum F[2m-i] t^i, f(0)=1. g = sqrt(f) mod t^{m+1}.
    f = [Fraction(F[2 * m - i]) for i in range(2 * m + 1)]
    g = [Fraction(0)] * (m + 1)
    g[0] = Fraction(1)
    # g^2 = f  =>  2 g0 g_n = f_n - sum_{i=1}^{n-1} g_i g_{n-i}
    for n in range(1, m + 1):
        s = sum(g[i] * g[n - i] for i in range(1, n))
        g[n] = (f[n] - s) / 2
    # G(X) = X^m g(1/X): coefficient of X^{m-i} is g_i
    Gc = [g[m - e] for e in range(m + 1)]
    D = 1
    for c in Gc:
        D = D * c.denominator // gcd(D, c.denominator)
    Q = [int(c * D) for c in Gc]
    S = sub(scal(D * D, F), mul(Q, Q))
    assert deg(S) < m
    return m, D, F, Q, S

# ---------- (3) Sturm sequences (own implementation) ----------
def prem_signed(a, b):
    # remainder of |lc(b)|^(da-db+1) * a by b  (positive multiplier keeps signs)
    a = trim(a); b = trim(b)
    lb = b[-1]; mlt = abs(lb)
    r = list(a)
    d = deg(a) - deg(b)
    r = scal(mlt ** (d + 1), r)
    while len(r) - 1 >= len(b) - 1 and any(r):
        if len(r) < len(b):
            break
        c = r[-1]
        sh = len(r) - len(b)
        # r -= (c/lb) x^sh b ; c divisible by lb because of the multiplier
        assert c % lb == 0
        q = c // lb
        for i, y in enumerate(b):
            r[i + sh] -= q * y
        r = trim(r)
        if len(r) == 1 and r[0] == 0:
            break
    return r
def primitive(a):
    g = 0
    for c in a:
        g = gcd(g, c)
    return [c // g for c in a] if g else a
def sturm_chain(p):
    ch = [trim(p), deriv(p)]
    while deg(ch[-1]) > 0:
        r = prem_signed(ch[-2], ch[-1])
        if len(r) == 1 and r[0] == 0:
            break
        ch.append(primitive(neg(r)))
    return ch
def sign(v): return (v > 0) - (v < 0)
def changes(sg):
    sg = [s for s in sg if s != 0]
    return sum(1 for i in range(len(sg) - 1) if sg[i] != sg[i + 1])
def positive_on(p, a):
    """True iff p(a) > 0 and p has no real root in (a, oo)."""
    if ev(p, a) <= 0:
        return False
    if deg(p) == 0:
        return True
    ch = sturm_chain(p)
    va = changes([sign(ev(q, a)) for q in ch])
    vinf = changes([sign(q[-1]) for q in ch])
    return va - vinf == 0

# ---------- main ----------
def main():
    k = int(sys.argv[1])
    here = os.path.dirname(os.path.abspath(__file__))
    fh = gzip.open(os.path.join(here, '..', 'data', f'k{k}_jside.txt.gz'), 'rt')
    hdr = {}
    for _ in range(8):
        key, *vals = fh.readline().split()
        hdr[key] = vals
    assert int(hdr['k'][0]) == k
    m, D, F, Q, S = build(k)
    assert D == int(hdr['D'][0]), 'D mismatch'
    assert Q == [int(v) for v in hdr['Q']], 'Q mismatch'
    assert trim(S) == trim([int(v) for v in hdr['S']]), 'S mismatch'
    xmax = int(hdr['xmax'][0]); X1 = int(hdr['X1'][0]); sigma = int(hdr['sigma'][0]); J = int(hdr['J'][0])
    assert X1 == 2 * xmax + k + 1 and sigma in (1, -1)
    # identity D^2 F = Q^2 + S (trivially true by construction; recheck at a few points)
    for t in (3, 17, 10 ** 6 + 1):
        assert D * D * ev(F, t) == ev(Q, t) ** 2 + ev(S, t)
    dQ, dS = deriv(Q), deriv(S)
    if sigma == 1:
        mono = sub(scal(4, mul(Q, sub(mul(dQ, S), mul(Q, dS)))), mul(S, dS))
    else:
        mono = sub(mul(Q, dS), mul(S, dQ))
    part, nparts = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, 1)
    if part == 0:
        for name, p in (('Q', Q), ("Q'", dQ), ('F', F), ('sigma*S', scal(sigma, S)), ('mono', mono)):
            assert positive_on(p, X1), name
            print(f"  {name} > 0 on [X1, oo): ok", flush=True)
    H = lambda j, x: j * j + 2 * j * ev(Q, x) - ev(S, x)
    assert ev(Q, X1) > J
    if sigma == 1:
        assert H(J, X1) > 0
    else:
        assert H(-J, X1) < 0
    L = -(-(J - 1) // nparts)
    a0, a1 = part * L, min(J - 1, (part + 1) * L)
    nL = 0; cnt = 0
    for i, line in enumerate(fh):
        if i < a0:
            continue
        if i >= a1:
            break
        a, b = line.split()
        j = int(a)
        assert j == sigma * (i + 1)
        if b == 'L':
            h = H(j, X1)
            assert (h > 0) if sigma == 1 else (h < 0)
            nL += 1
        else:
            n = int(b)
            assert n >= X1
            h0, h1 = H(j, n), H(j, n + 1)
            assert h0 != 0 and h1 != 0 and ((h0 < 0) != (h1 < 0))
        cnt += 1
    assert cnt == a1 - a0
    if nparts == 1:
        assert fh.readline() == ''
        print(f"k={k}: certificate OK. D={D}, X1={X1}, sigma={sigma}, J={J}, brackets={J-1-nL}, left-of-X1={nL}.")
        print(f"k={k}: no integer X >= {X1} has F(X) a square; remaining range is x <= {xmax} (sieve).")
    else:
        print(f"k={k}: part {part}/{nparts} OK: lines {a0}..{a1-1} (j = {sigma*(a0+1)}..{sigma*a1}), left-of-X1={nL}; J={J}")

if __name__ == '__main__':
    main()
