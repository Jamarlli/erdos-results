"""Sanity checks for the proof in NOTES.md (Lemma 6 and step (B3)).

Part 1. For every pair of linear forms P_j(u) = al_j*u + be_j with
1 <= al_j <= AMAX, |be_j| <= AMAX, Delta != 0, build the forms S_1, S_2 exactly
as in the proof of Lemma 6 (remove content; if 2 is a fixed divisor, split
u = 2w + s and halve the even form) and check:
  * S_j primitive, leading coefficient >= 1;
  * det(S_1, S_2) = +-Delta/(c_1 c_2) and disc(S_1 S_2) = det^2;
  * S_1 S_2 has no fixed prime divisor (p = 2, 3 by brute force);
  * rho_0(p) <= 1 for every prime p | det;
  * gamma_j | 2 alpha_j, rho_0(p) <= 1 for every p | beta*D, and Tenenbaum's factor
    beta*D/phi_0(beta*D) <= 4 (alpha_1/phi(alpha_1)) (alpha_2/phi(alpha_2)) (|Delta|/phi(|Delta|)),
    where beta = gamma_1 gamma_2 is the leading coefficient of S_1 S_2 and D = det^2;
  * for sample u, omega(P_1(u)) - omega(P_2(u)) - (omega(S_1(w)) - omega(S_2(w)))
    lies in the window allowed by the proof.
Part 2. For n in (X, X + NR], 1 <= h < HMAX with tau(n) = tau(n+h) and squarefull
parts a = sqf(n), a' = sqf(n+h): check gcd(a, a') | h, the CRT parametrisation
n = n_0 + M u, P_1(u) = n/a, P_2(u) = (n+h)/a', Delta = h/gcd(a,a'), and
omega(n/a) - omega((n+h)/a') = log_2(tau(a')/tau(a)).
Prints CHECK OK at the end if nothing failed.
"""
import sys
from fractions import Fraction
from math import gcd
from sympy import factorint, primefactors

AMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 24
X = int(sys.argv[2]) if len(sys.argv) > 2 else 10**6
NR = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
HMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 20

_om = {}


def omega(n):
    n = abs(n)
    if n not in _om:
        _om[n] = len(factorint(n)) if n > 1 else 0
    return _om[n]


def rho(forms, p):
    return sum(1 for t in range(p)
               if ((forms[0][0]*t + forms[0][1]) * (forms[1][0]*t + forms[1][1])) % p == 0)


def phirat(n):
    r = Fraction(1)
    for p in primefactors(abs(n)):
        r *= Fraction(p, p - 1)
    return r


bad = 0
nbeta = 0
nbig = 0


def fail(*a):
    global bad
    bad += 1
    if bad < 20:
        print('FAIL', *a)


def build(al1, be1, al2, be2):
    """Return list of (s or None, S1, S2, shift window) per Lemma 6."""
    c1, c2 = gcd(al1, be1), gcd(al2, be2)
    R = [(al1 // c1, be1 // c1), (al2 // c2, be2 // c2)]
    fixed2 = all(((R[0][0]*t + R[0][1]) * (R[1][0]*t + R[1][1])) % 2 == 0 for t in (0, 1))
    if not fixed2:
        return c1, c2, R, [(None, R[0], R[1])]
    out = []
    for s in (0, 1):
        i = 0 if (R[0][0]*s + R[0][1]) % 2 == 0 else 1
        j = 1 - i
        al, be = R[i]
        Ti = (al, (al*s + be) // 2)
        al_, be_ = R[j]
        Tj = (2*al_, al_*s + be_)
        S = [None, None]
        S[i], S[j] = Ti, Tj
        out.append((s, S[0], S[1]))
    return c1, c2, R, out


ncase = 0
for al1 in range(1, AMAX + 1):
    for al2 in range(1, AMAX + 1):
        for be1 in range(-AMAX, AMAX + 1):
            for be2 in range(-AMAX, AMAX + 1):
                D = al1*be2 - al2*be1
                if D == 0:
                    continue
                ncase += 1
                c1, c2, R, pieces = build(al1, be1, al2, be2)
                for s, S1, S2 in pieces:
                    for g_, e_ in (S1, S2):
                        if g_ < 1 or gcd(g_, e_) != 1:
                            fail('not primitive', al1, be1, al2, be2, s)
                    det = S1[0]*S2[1] - S2[0]*S1[1]
                    if abs(det) * c1 * c2 != abs(D):
                        fail('det', al1, be1, al2, be2, s, det)
                    A2 = S1[0]*S2[0]
                    A1 = S1[0]*S2[1] + S2[0]*S1[1]
                    A0 = S1[1]*S2[1]
                    if A1*A1 - 4*A2*A0 != det*det:
                        fail('disc', al1, be1, al2, be2, s)
                    for p in (2, 3):
                        if rho((S1, S2), p) >= p:
                            fail('fixed divisor', p, al1, be1, al2, be2, s)
                    for p in primefactors(abs(det)):
                        if rho((S1, S2), p) > 1:
                            fail('rho0>1', p, al1, be1, al2, be2, s)
                    # Tenenbaum's arithmetic factor beta*D/phi_0(beta*D), beta = A2 the
                    # leading coefficient of S_1 S_2 and D = det^2 (Lemma 6, Step 3).
                    if (2*al1) % S1[0] or (2*al2) % S2[0]:
                        fail('gamma_j does not divide 2 alpha_j', al1, be1, al2, be2, s)
                    ratio_bD = Fraction(1)
                    for p in primefactors(abs(A2 * det * det)):
                        r0 = rho((S1, S2), p)
                        if r0 > 1:
                            fail('rho0>1 at p | beta*D', p, al1, be1, al2, be2, s)
                            continue
                        ratio_bD *= Fraction(p, p - r0)
                    if ratio_bD > 4 * phirat(al1) * phirat(al2) * phirat(D):
                        fail('beta*D/phi_0(beta*D) bound', al1, be1, al2, be2, s)
                    nbeta += 1
                    if ratio_bD > phirat(D):  # control: the bound without beta would fail here
                        nbig += 1
                # omega window on sample u (only for a sub-sample, to save time)
                if (al1 + al2 + be1 + be2) % 7:
                    continue
                for u in range(200, 260):
                    P1, P2 = al1*u + be1, al2*u + be2
                    k = omega(P1) - omega(P2)
                    if pieces[0][0] is None:
                        S1, S2, w = pieces[0][1], pieces[0][2], u
                        lo, hi = -omega(c1), omega(c2)
                    else:
                        s = u % 2
                        _, S1, S2 = pieces[s]
                        w = (u - s) // 2
                        lo, hi = -omega(c1) - 1, omega(c2) + 1
                    kk = omega(S1[0]*w + S1[1]) - omega(S2[0]*w + S2[1])
                    if not (lo <= kk - k <= hi):
                        fail('omega window', al1, be1, al2, be2, u)
print('part 1: pairs of forms checked:', ncase, '; systems with beta*D/phi_0(beta*D) checked:', nbeta, '; failures so far:', bad)
print('part 1 control: systems with beta*D/phi_0(beta*D) > |Delta|/phi(|Delta|):', nbig)

# Part 2: the joint (a, a') parametrisation on real data.
N = X + NR + HMAX + 1
spf = list(range(N + 1))
i = 2
while i * i <= N:
    if spf[i] == i:
        for j in range(i*i, N + 1, i):
            if spf[j] == j:
                spf[j] = i
    i += 1


def fac(n):
    f = {}
    while n > 1:
        p = spf[n]
        f[p] = f.get(p, 0) + 1
        n //= p
    return f


def data(n):
    f = fac(n)
    a = 1
    for p, e in f.items():
        if e >= 2:
            a *= p**e
    t = 1
    for e in f.values():
        t *= e + 1
    return t, a, len(f)


cache = {n: data(n) for n in range(X + 1, N + 1)}
npairs = 0
for n in range(X + 1, X + NR + 1):
    tn, a, wn = cache[n]
    for h in range(1, HMAX):
        tm, a2, wm = cache[n + h]
        if tn != tm:
            continue
        npairs += 1
        g = gcd(a, a2)
        if h % g:
            fail('gcd does not divide h', n, h)
            continue
        M = a * a2 // g
        n0 = next(r for r in range(0, M, a) if (r + h) % a2 == 0)
        if (n - n0) % M:
            fail('CRT class', n, h)
            continue
        u = (n - n0) // M
        al1, be1 = M // a, n0 // a
        al2, be2 = M // a2, (n0 + h) // a2
        if al1*u + be1 != n // a or al2*u + be2 != (n + h) // a2:
            fail('param', n, h)
        if al1*be2 - al2*be1 != h // g:
            fail('Delta', n, h)
        ta, ta2 = data(a)[0], data(a2)[0]
        r = ta2 // ta
        if ta2 % ta or r & (r - 1):
            # tau(a')/tau(a) must be a power of 2 (possibly 1/2^j): check symmetric
            r2 = ta // ta2
            if ta % ta2 or r2 & (r2 - 1):
                fail('tau ratio not power of 2', n, h)
                continue
            kappa = -(r2.bit_length() - 1)
        else:
            kappa = r.bit_length() - 1
        if len(fac(n // a)) - len(fac((n + h) // a2)) != kappa:
            fail('kappa', n, h)
print('part 2: equal-tau pairs checked:', npairs, '(X=%d, NR=%d, h<%d)' % (X, NR, HMAX))
print('failures:', bad)
print('CHECK OK' if bad == 0 else 'CHECK FAILED')
