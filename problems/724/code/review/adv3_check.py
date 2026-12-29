"""Third-round adversarial checker for the #724 certificate.

Written from the claim text and data/certificate.txt only.  Inputs:
  * Handbook 2007 Table 3.87 as encoded in SageMath (parsed here with ast),
    plus Dinitz's two published updates (60 -> 5, 7968 -> 31);
  * post-2007 values typed by hand from the sources named in the claim:
      Miller-Abel-Valkov-Fraser 2024 Table 1 (as read off the MDPI page),
      Rosin arXiv:2611.16299 Thm 2.1 (as listed in innov8ion/mols-lower-bounds),
      Miller 2024 Thm 4, Balsa N(478) >= 7.
Convention: N(0) = N(1) = infinity (TD(k,0), TD(k,1) exist for every k).
"""
import ast, sys, re
from math import gcd

ROOT = ""
INF = 10 ** 9

src = open(ROOT + "data/sources/sage_MOLS_handbook_data.py.txt").read()
m = re.search(r"_LOWER_BOUNDS = \((.*?)\)\s*\n", src, re.S)
body = re.sub(r"#[^\n]*", "", m.group(1))
HB = list(ast.literal_eval("(" + body + ")"))
assert len(HB) == 10000, len(HB)
# Dinitz updates (check whether the Sage tuple already has them)
print("sage N(60) =", HB[60], " N(7968) =", HB[7968])
HB[60] = max(HB[60], 5)
HB[7968] = max(HB[7968], 31)

def is_pp(q):
    if q < 2:
        return False
    p = next(d for d in range(2, q + 1) if q % d == 0)
    while q % p == 0:
        q //= p
    return q == 1

# sanity: the table must give q-1 at every prime power
bad = [q for q in range(2, 10000) if is_pp(q) and HB[q] != q - 1]
print("prime powers where table != q-1:", bad[:10])

MILLER = {48: 10, 54: 8, 72: 7, 80: 9, 90: 6, 96: 10, 108: 9, 144: 10,
          192: 7, 288: 15, 324: 8, 442: 7}
ROSIN = {22: 4, 45: 7, 50: 7, 54: 9, 60: 6, 72: 8, 74: 6, 78: 7, 80: 10,
         85: 7, 90: 8, 92: 7, 96: 11, 98: 7, 144: 14, 162: 9, 175: 7,
         183: 7, 192: 9, 207: 9, 225: 9, 288: 17, 324: 11, 328: 9, 335: 9,
         427: 12, 430: 11, 442: 11, 456: 11, 469: 11, 482: 7, 486: 9,
         494: 11}
THM4 = {567: 8, 936: 8}
for v in (622, 635, 754, 756, 764, 766, 774, 778, 802, 810, 822, 826, 894,
          906, 916, 920):
    THM4[v] = 10

N = HB[:]
N[0] = N[1] = INF
for d in (MILLER, ROSIN):
    for k, v in d.items():
        N[k] = max(N[k], v)

def val(w):
    t = w[0]
    a = list(map(int, w[1:]))
    if t == "P":
        x, y = a
        return x * y, min(N[x], N[y]), "ok" if gcd(x, y) >= 1 else ""
    if t == "C1":
        mm, q, r = a
        cond = 0 <= r <= q
        return mm * q + r, min(N[q] - 1, N[mm], N[mm + 1], N[r]), cond
    if t == "C2":
        mm, q, r, s = a
        cond = 0 <= r <= q and 0 <= s <= q
        # two disjoint blocks needed in TD(k, m+2): k < m+3
        return mm * q + r + s, min(N[q] - 2, N[mm], N[mm + 1], N[mm + 2],
                                   N[r], N[s]), cond
    raise ValueError(t)

fails = 0
gains = {}
rows = []
for line in open(ROOT + "data/certificate.txt"):
    f = line.split()
    if not f:
        continue
    n, pub, new = map(int, f[:3])
    w = f[3:]
    v, b, cond = val(w)
    ok = (v == n) and (b >= new) and bool(cond)
    # P is only valid if both factors have at least `new` MOLS: implied by b
    hb = HB[n]
    base = max(hb, THM4.get(n, 0), 7 if n == 478 else 0,
               6 if n > 68 else 0)
    if not ok:
        fails += 1
        print("FAIL", line.strip(), v, b, cond)
    if base != pub:
        print("BASELINE MISMATCH", n, "claimed pub", pub, "mine", base,
              "handbook", hb)
    if new <= base:
        print("NOT AN IMPROVEMENT", n, new, base)
    if b > new:
        print("NOTE witness gives more than claimed", n, b, new)
    gains[new - base] = gains.get(new - base, 0) + 1
    rows.append((n, pub, new, " ".join(w), b, base))
print("adv3_check: %d lines, %d failures, gains %s" %
      (len(rows), fails, dict(sorted(gains.items()))))
inputs_used = {}
for n, pub, new, w, b, base in rows:
    f = w.split()
    for x in f[1:]:
        x = int(x)
    a = list(map(int, f[1:]))
    if f[0] == "P":
        args = a
    elif f[0] == "C1":
        args = [a[0], a[0] + 1, a[1], a[2]]
    else:
        args = [a[0], a[0] + 1, a[0] + 2, a[1], a[2], a[3]]
    for x in args:
        if x > 1 and N[x] != HB[x]:
            inputs_used[x] = inputs_used.get(x, 0) + 1
print("post-2007 inputs used (order: #lines):", dict(sorted(inputs_used.items())))
