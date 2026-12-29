"""Reviewer B: independent check of data/certificate.txt, written from the claim text only.
Usage: brk_check.py sage_MOLS_handbook_data.py.txt certificate.txt
Line format: n published new TYPE params
  P a b        n = a*b,           bound = min(N(a), N(b))
  C1 m q r     n = m*q + r,       0<=r<=q, bound = min(N(q)-1, N(m), N(m+1), N(r))
  C2 m q r s   n = m*q + r + s,   0<=r,s<=q, bound = min(N(q)-2, N(m), N(m+1), N(m+2), N(r), N(s))
N(0) = N(1) = infinity.  Inputs: Handbook (Sage tuple, parsed here) plus the post-2007 values typed
below from the papers themselves (not from the author's files)."""
import re, sys
from sympy import factorint

src = open(sys.argv[1]).read()
body = src[src.index('_LOWER_BOUNDS = ('):]
body = body[:body.index(')')]
body = re.sub(r'#[^\n]*', '', body)
H = [int(x) for x in re.findall(r'\d+', body.split('(', 1)[1])]
assert len(H) == 10000, len(H)

INF = 10 ** 9
# Values allowed as witness inputs, with provenance.
NEWIN = {
    # Rosin arXiv:2611.16299, squares re-verified by brk_mols.py from a fresh GitHub download
    54: (9, 'Rosin'), 72: (8, 'Rosin'), 80: (10, 'Rosin'), 90: (8, 'Rosin'), 96: (11, 'Rosin'),
    144: (14, 'Rosin'), 192: (9, 'Rosin'), 288: (17, 'Rosin'), 324: (11, 'Rosin'), 442: (11, 'Rosin'),
    108: (9, 'AJS2024'),          # Abel-Janiszczak-Staszewski, DCC 2025
    48: (10, 'JS2019'),           # Janiszczak-Staszewski 2019, in Miller 2024 Table 1
}
def isppow(n):
    return n >= 2 and len(factorint(n)) == 1

def N(n, used):
    if n <= 1:
        return INF
    v = H[n]
    if isppow(n):
        assert v == n - 1, ('handbook prime power mismatch', n, v)
    if n in NEWIN and NEWIN[n][0] > v:
        used.add(f'N({n})>={NEWIN[n][0]}[{NEWIN[n][1]}]')
        return NEWIN[n][0]
    return v

# Post-2007 published bounds at orders >= 500 that a baseline must include (typed from the sources):
PUB = {}
for n, v in [(936, 8), (1224, 8), (1144, 8), (5168, 16), (6800, 16), (9424, 16), (7429, 17), (9367, 17)]:
    PUB[n] = max(PUB.get(n, 0), v)                 # Dukes-Ling 2014 Table 1
for n in [622, 635, 754, 756, 764, 766, 774, 778, 802, 810, 822, 826, 894, 906, 916, 920]:
    PUB[n] = max(PUB.get(n, 0), 10)                # Miller et al. 2024 Thm 4
PUB[567] = max(PUB.get(567, 0), 8); PUB[936] = max(PUB[936], 8)
PUB[7968] = max(PUB.get(7968, 0), 31)              # Dinitz update
# Dukes-Ling quote N_HCD at their 8 orders: use it to spot-check the Sage transcription.
for n, v in [(936, 7), (1224, 7), (1144, 7), (5168, 15), (6800, 15), (9424, 15), (7429, 16), (9367, 16)]:
    assert H[n] == v, ('Sage vs printed Handbook (as quoted by Dukes-Ling)', n, H[n], v)

fails = 0
usage = {}
for line in open(sys.argv[2]):
    t = line.split()
    if not t:
        continue
    n, pub, new, typ = int(t[0]), int(t[1]), int(t[2]), t[3]
    p = list(map(int, t[4:]))
    used = set()
    err = []
    if typ == 'P':
        a, b = p
        if a * b != n: err.append('arith')
        bound = min(N(a, used), N(b, used))
    elif typ == 'C1':
        m, q, r = p
        if m * q + r != n: err.append('arith')
        if not (0 <= r <= q): err.append('r range')
        bound = min(N(q, used) - 1, N(m, used), N(m + 1, used), N(r, used))
    elif typ == 'C2':
        m, q, r, s = p
        if m * q + r + s != n: err.append('arith')
        if not (0 <= r <= q and 0 <= s <= q): err.append('r/s range')
        bound = min(N(q, used) - 2, N(m, used), N(m + 1, used), N(m + 2, used), N(r, used), N(s, used))
        # C2 needs two disjoint blocks in TD(k, m+2), k = bound+2: holds when k <= m+2
        if bound + 2 > m + 2: err.append('C2 disjoint-blocks condition')
    else:
        err.append('unknown type')
        bound = -1
    base = max(H[n], PUB.get(n, 0), 6 if n > 68 else 0, n - 1 if isppow(n) else 0)
    if bound < new: err.append(f'bound {bound} < new {new}')
    if base != pub: err.append(f'baseline mine {base} != claimed {pub}')
    if new <= base: err.append('not an improvement')
    if not used: err.append('uses Handbook values only')
    for u in used: usage[u] = usage.get(u, 0) + 1
    if err: fails += 1
    print(n, pub, new, bound, typ, *p, ';'.join(sorted(used)), 'FAIL:' + ','.join(err) if err else 'ok', sep='\t')
print('# input usage:', dict(sorted(usage.items())))
print(f'# brk_check: {fails} failures')
