"""Solve listed symmetric shapes (lines produced by count_all.py) and classify the solutions.

usage: python solve_all.py shapes.txt starts seed [filter-substring]
Each shape line looks like
    V4 d=12 act1 dim=0 D=3 orb=1.60  |H|=2:g6 | |H|=2:s0^1,s1^1,g5
For every non-degenerate numerical solution prints the rationality class:
  RATIONAL?        all invariants rational (to be confirmed exactly)
  real-irrational  real configuration, some invariant irrational
  non-real         no real model
plus, for shapes without 3 distinguished points, quadratic-form invariants.
"""
import sys, re, itertools
import numpy as np
from symcurves import (Setup, build_terms, analyse_config, form_from_div, solve_shape,
                       classify_hit, div_slots, CYCLIC, chordal)

_setups = {}


def get_setup(G):
    if G not in _setups:
        _setups[G] = Setup(G)
    return _setups[G]


def parse(line):
    m = re.match(r'\s*(\w+) d=(\d+) act(\d+) dim=(-?\d+) D=(\d+) orb=([\d.]+)\s+(.*)$', line)
    if not m:
        return None
    G, d, ai, dim, D = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
    combo = []
    for part in m.group(7).split('|H|=')[1:]:
        part = part.strip().rstrip('|').strip()
        h, slots = part.split(':')
        sl = []
        for tok in slots.split(','):
            tok = tok.strip()
            if tok.startswith('g'):
                sl.append(('g', int(tok[1:])))
            else:
                j, e = tok[1:].split('^')
                sl.append(('s', int(j), int(e)))
        combo.append(sl)
    return G, d, ai, dim, D, combo


def make_shape(G, d, ai, combo, dim, D):
    setup = get_setup(G)
    act = setup.acts[ai]
    per_orbit = [div_slots(setup, H, d, 99)[1] for H in act]
    nfree = sum(1 for sl in combo for s in sl if s[0] == 'g')
    rng = np.random.default_rng(7)
    zs = rng.normal(size=nfree) + 1j * rng.normal(size=nfree)
    terms, _ = build_terms(setup, act, combo, per_orbit, zs)
    pts, E, orb, ok = analyse_config(terms)
    return setup, dict(G=G, d=d, act=ai, combo=combo, dim=dim, D=D, nfree=nfree,
                       npts=len(pts), E=E, orb=orb)


def quad_invariants(h):
    """for terms that are (powers of) products of 2 points: SL2-invariant pairing ratios"""
    out = []
    Qs = []
    for div in h['terms']:
        # collect the points with the largest exponent class of size 2, if any
        from collections import Counter
        c = Counter()
        for p, e in div:
            c[e] += 1
        pair = [p for p, e in div if c[e] == 2]
        if len(pair) != 2:
            return None
        (a1, b1), (a2, b2) = pair
        # Q = (b1 X - a1 Y)(b2 X - a2 Y) = b1b2 X^2 - (b1a2 + a1b2) XY + a1a2 Y^2
        Qs.append((b1 * b2, -(b1 * a2 + a1 * b2), a1 * a2))

    def pair_(Q, R):
        return Q[0] * R[2] + Q[2] * R[0] - Q[1] * R[1] / 2
    Gm = np.array([[pair_(Q, R) for R in Qs] for Q in Qs])
    for i, j in itertools.combinations(range(4), 2):
        out.append(Gm[i, j] ** 2 / (Gm[i, i] * Gm[j, j]))
    for i, j, k in itertools.combinations(range(4), 3):
        out.append(Gm[i, j] * Gm[j, k] * Gm[k, i] / (Gm[i, i] * Gm[j, j] * Gm[k, k]))
    return out


def ratcheck(vals):
    from fractions import Fraction
    worst_im = max(abs(v.imag) for v in vals)
    if worst_im > 1e-6:
        return 'non-real'
    for v in vals:
        fr = Fraction(v.real).limit_denominator(1000)
        if abs(float(fr) - v.real) > 1e-10 * max(1, abs(v.real)):
            return 'real-irrational'
    return 'RATIONAL?'


if __name__ == '__main__':
    fname, starts, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    filt = sys.argv[4] if len(sys.argv) > 4 else ''
    rng = np.random.default_rng(seed)
    for line in open(fname):
        if filt and filt not in line:
            continue
        P = parse(line)
        if P is None:
            continue
        G, d, ai, dim, D, combo = P
        setup, sh = make_shape(G, d, ai, combo, dim, D)
        hits = solve_shape(setup, sh, starts, rng)
        print(('HIT ' if hits else 'none'), line.strip(), len(hits), flush=True)
        seen = []
        for h in hits:
            sig = tuple(np.round(sorted(abs(k) for k in h['kap'] / h['kap'][0]), 4))
            if sig in seen:
                continue
            seen.append(sig)
            cl, rec = classify_hit(h)
            extra = ''
            if cl.startswith('few'):
                qi = quad_invariants(h)
                if qi is not None:
                    extra = ' quad-inv: ' + ratcheck(qi)
            print('     %s%s dmin=%.2e s3=%.2e zs=%s' % (cl, extra, h['dmin'], h['s3'],
                  np.round(h['zs'], 6)), flush=True)
