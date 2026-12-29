"""Reviewer's independent checker for problemas/724/data/certificate.txt.

Written from the claim statement and the certificate only (not from check.py/check2.py/propagate.c).
Inputs:
  * Handbook 2007 Table 3.87 as transcribed in SageMath (data/sources/sage_MOLS_handbook_data.py.txt),
    parsed here with ast, nothing else from the author's tables.
  * Post-2007 input values typed below by the reviewer from the cited papers.
Checks per line: arithmetic n = witness, range conditions (0<=r<=q, 0<=r,s<=q), the min-formula bound
using only allowed inputs, bound >= claimed new, claimed published == reviewer baseline, new > baseline.
Also lists which non-Handbook inputs each line depends on.
"""
import ast, sys, re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
src = (ROOT / "data/sources/sage_MOLS_handbook_data.py.txt").read_text()
m = re.search(r"_LOWER_BOUNDS = \((.*?)\)\s*\n", src, re.S)
body = re.sub(r"#[^\n]*", "", m.group(1))
H = list(ast.literal_eval("(" + body + ")"))
assert len(H) == 10000, len(H)
INF = 10**9

def is_pp(n):
    if n < 2: return False
    p = next(d for d in range(2, n + 1) if n % d == 0)
    while n % p == 0: n //= p
    return n == 1

# sanity: Handbook gives q-1 at prime powers
bad = [q for q in range(2, 10000) if is_pp(q) and H[q] != q - 1]
assert not bad, bad[:10]

# Post-2007 inputs (value, source). Reviewer-typed.
EXTRA = {
    14: (4, "Todorov 2012"), 18: (5, "Abel 2015"), 60: (5, "Abel 2015"),
    35: (6, "JS2019"), 48: (10, "JS2019"), 63: (8, "JS2019"),
    54: (8, "AJS2024"), 96: (10, "AJS2024"), 108: (9, "AJS2024"),
}
# Rosin 2026 Table 1 (as in arXiv:2611.16299); only the 10 whose MOLS the reviewer re-checked are
# allowed as inputs (mols_check.c); others are only used for the baseline.
ROSIN = {22: 4, 45: 7, 50: 7, 54: 9, 60: 6, 72: 8, 74: 6, 78: 7, 80: 10, 85: 7, 90: 8, 92: 7, 96: 11,
         98: 7, 144: 14, 162: 9, 175: 7, 183: 7, 192: 9, 207: 9, 225: 9, 288: 17, 324: 11, 328: 9,
         335: 9, 427: 12, 430: 11, 442: 11, 456: 11, 469: 11, 482: 7, 486: 9, 494: 11}
ROSIN_VERIFIED = {54, 72, 80, 90, 96, 144, 192, 288, 324, 442}

def N_input(n, allow_rosin=True):
    """best allowed input lower bound, with source"""
    if n <= 1: return INF, "trivial"
    best, srcs = H[n], "Handbook"
    if n in EXTRA and EXTRA[n][0] > best: best, srcs = EXTRA[n][0], EXTRA[n][1]
    if allow_rosin and n in ROSIN_VERIFIED and ROSIN[n] > best: best, srcs = ROSIN[n], "Rosin2026"
    return best, srcs

# Baseline: published values at the claimed orders.
DL = {936: 8, 1144: 8, 1224: 8, 5168: 16, 6800: 16, 9424: 16, 7429: 17, 9367: 17}
THM4 = {567: 8, 936: 8}
THM4.update({n: 10 for n in (622, 635, 754, 756, 764, 766, 774, 778, 802, 810, 822, 826, 894, 906, 916, 920)})
BALSA = {478: 7}

def baseline(n):
    b = H[n]
    for d in (DL, THM4, BALSA, ROSIN):
        b = max(b, d.get(n, 0))
    if n > 68: b = max(b, 6)
    if is_pp(n): b = max(b, n - 1)
    return b

def evaluate(w, allow_rosin=True):
    kind, a = w[0], list(map(int, w[1:]))
    deps = []
    def N(x):
        v, s = N_input(x, allow_rosin)
        if s not in ("Handbook", "trivial"): deps.append(f"N({x})>={v}[{s}]")
        return v
    if kind == "P":
        x, y = a; return x * y, min(N(x), N(y)), deps
    if kind == "C1":
        mm, q, r = a
        if not (0 <= r <= q): return None, None, ["range violated"]
        return mm * q + r, min(N(q) - 1, N(mm), N(mm + 1), N(r)), deps
    if kind == "C2":
        mm, q, r, s = a
        if not (0 <= r <= q and 0 <= s <= q): return None, None, ["range violated"]
        return mm * q + r + s, min(N(q) - 2, N(mm), N(mm + 1), N(mm + 2), N(r), N(s)), deps
    raise ValueError(kind)

fails = 0; lines = 0; out = []
for line in (ROOT / "data/certificate.txt").read_text().split("\n"):
    if not line.strip(): continue
    t = line.split(); n, pub, new = map(int, t[:3]); w = t[3:]
    lines += 1
    nn, bound, deps = evaluate(w)
    nn0, bound0, _ = evaluate(w, allow_rosin=False)
    base = baseline(n)
    ok = (nn == n and bound is not None and bound >= new and new > base)
    flag = "" if ok else "FAIL"
    if pub != base: flag += f" PUBMISMATCH(claimed {pub}, reviewer {base})"
    if flag: fails += 1
    out.append(f"{n}\t{base}\t{new}\t{bound}\t{bound0}\t{' '.join(w)}\t{'; '.join(deps)}\t{flag}")
print("n\tbaseline\tnew\twitness_bound\tbound_without_Rosin\twitness\tnonHandbook_inputs\tflag")
print("\n".join(out))
print(f"# review_check: {lines} lines, {fails} failures/mismatches", file=sys.stderr)
