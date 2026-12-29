# Second reviewer: independent check of data/certificate.txt (own code, written from the claim text).
# Usage: r2_check.py SAGE_FILE CERT [OUT_TSV]
# 1. Handbook 2007 table parsed from the Sage tuple (with Dinitz's two web updates already in it).
# 2. Input overrides typed here from the papers (not from the author's files).
# 3. Each witness: exact arithmetic, range conditions, min-formula >= claimed new.
# 4. Baseline: max(Handbook, q-1, Dukes-Ling T1, Miller Thm 4, Balsa 478, Rosin general) == "published"?
# 5. Per line: which non-Handbook inputs the witness needs, and the value with only 2007 / 2019 / 2024 inputs.
import re, sys
from sympy import factorint

sage, cert = sys.argv[1], sys.argv[2]
out = sys.argv[3] if len(sys.argv) > 3 else None
txt = open(sage).read()
body = txt[txt.index('_LOWER_BOUNDS = ('):]
body = body[body.index('(') + 1: body.index(')')]
body = re.sub(r'#[^\n]*', '', body)
HB = [int(x) for x in body.replace('\n', ' ').split(',') if x.strip()]
assert len(HB) == 10000, len(HB)
INF = 10 ** 9

def pp(n):
    f = factorint(n)
    return n >= 2 and len(f) == 1

# sanity of the Sage tuple against prime powers and a few textbook values
bad_pp = [n for n in range(2, 10000) if pp(n) and HB[n] != n - 1]
assert not bad_pp, bad_pp[:10]
assert HB[6] == 1 and HB[10] == 2 and HB[12] == 5 and HB[60] == 5 and HB[7968] == 31

ERA = {
    2019: {35: 6, 48: 10, 63: 8, 96: 8, 14: 4, 18: 5},     # Janiszczak-Staszewski 2019; Dinitz web (14, 18)
    2024: {54: 8, 96: 10, 108: 9},                        # Abel-Janiszczak-Staszewski 2024/25
    2026: {22: 4, 45: 7, 50: 7, 54: 9, 60: 6, 72: 8, 74: 6, 78: 7, 80: 10, 85: 7, 90: 8, 92: 7,
           96: 11, 98: 7, 144: 14, 162: 9, 175: 7, 183: 7, 192: 9, 207: 9, 225: 9, 288: 17,
           324: 11, 328: 9, 335: 9, 427: 12, 430: 11, 442: 11, 456: 11, 469: 11, 482: 7,
           486: 9, 494: 11},                               # Rosin 2026 Table 1
}

def table(era):
    T = list(HB)
    T[0] = T[1] = INF                                     # TD(k,0), TD(k,1) trivial
    for e in sorted(ERA):
        if e <= era:
            for n, v in ERA[e].items():
                T[n] = max(T[n], v)
    if era >= 2024:
        T[486] = max(T[486], 8)                           # Miller 2024 Table 1: 9*54 product
    return T

def evalw(w, T):
    k = w[0]; a = list(map(int, w[1:]))
    if k == 'P':
        x, y = a; return x * y, min(T[x], T[y]), True
    if k == 'C1':
        m, q, r = a
        return m * q + r, min(T[q] - 1, T[m], T[m + 1], T[r]), 0 <= r <= q
    if k == 'C2':
        m, q, r, s = a
        return m * q + r + s, min(T[q] - 2, T[m], T[m + 1], T[m + 2], T[r], T[s]), 0 <= r <= q and 0 <= s <= q
    raise ValueError(w)

# Published values above 500 that are not in the Handbook
PUB = {936: 8, 1144: 8, 1224: 8, 5168: 16, 6800: 16, 9424: 16, 7429: 17, 9367: 17,   # Dukes-Ling T1
       567: 8, 478: 7}                                                                # Miller Thm4, Balsa
for n in [622, 635, 754, 756, 764, 766, 774, 778, 802, 810, 822, 826, 894, 906, 916, 920]:
    PUB[n] = max(PUB.get(n, 0), 10)                                                   # Miller Thm 4

T26, T24, T19, T07 = table(2026), table(2024), table(2019), table(2007)
fails = 0; rows = []; gains = {}
seen = set()
for line in open(cert):
    p = line.split()
    if not p:
        continue
    n, pub, new = int(p[0]), int(p[1]), int(p[2]); w = p[3:]
    if n in seen:
        print('DUPLICATE', n); fails += 1
    seen.add(n)
    val_n, b, okr = evalw(w, T26)
    base = max(HB[n], PUB.get(n, 0), 6 if n > 68 else 0, n - 1 if pp(n) else 0)
    prob = []
    if val_n != n: prob.append('arith %d' % val_n)
    if not okr: prob.append('range')
    if b < new: prob.append('bound %d<%d' % (b, new))
    if b > new: prob.append('bound %d>new (understated)' % b)
    if base != pub: prob.append('baseline mine %d vs claimed %d' % (base, pub))
    if new <= base: prob.append('not an improvement')
    # inputs that exceed the Handbook
    args = [int(x) for x in w[1:]]
    m = args[0]
    if w[0] == 'P':
        ins = args
    elif w[0] == 'C1':
        ins = [args[1], m, m + 1, args[2]]
    else:
        ins = [args[1], m, m + 1, m + 2, args[2], args[3]]
    nonhb = sorted({x for x in ins if T26[x] > HB[x] and x > 1})
    v24, v19, v07 = evalw(w, T24)[1], evalw(w, T19)[1], evalw(w, T07)[1]
    if prob: fails += 1
    gains[new - pub] = gains.get(new - pub, 0) + 1
    rows.append((n, pub, new, ' '.join(w), b, v24, v19, v07, ','.join('N(%d)>=%d' % (x, T26[x]) for x in nonhb), ';'.join(prob)))
    if prob:
        print('PROBLEM', n, ' '.join(w), prob)

if out:
    with open(out, 'w') as fh:
        fh.write('n\tpub\tnew\twitness\tbound2026\tbound2024\tbound2019\tbound2007\tnon_handbook_inputs\tproblems\n')
        for r in rows:
            fh.write('\t'.join(map(str, r)) + '\n')
t2 = sum(1 for r in rows if r[5] >= r[2])
t19 = sum(1 for r in rows if r[6] >= r[2])
t07 = sum(1 for r in rows if r[7] >= r[2])
print('r2_check: %d lines, %d with problems; gains %s' % (len(rows), fails, dict(sorted(gains.items()))))
print('witness reaches new with 2024 inputs: %d, with 2019 inputs: %d, with 2007 inputs: %d' % (t2, t19, t07))
