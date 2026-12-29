"""Tier check (repair 2026-12-28). Tiers are novelty bookkeeping only, not part of correctness.

For every line of data/claims.tsv, evaluate its witness with the min-formulas of P, C1, C2 on the
reviewer's input tables data/review/in_2024.txt (2024-era) and data/review/in_2026.txt (with Rosin):
  tier 2 -> the witness must reach `new` from 2024-era inputs alone;
  tier 1 -> the witness must fall short of `new` on 2024-era inputs (it needs Rosin's MOLS)
            and reach `new` on 2026 inputs.
usage: python check_tiers.py [CLAIMS_TSV]   (default data/claims.tsv)
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INF = float("inf")


def table(rel):
    t = {}
    for ln in (ROOT / rel).read_text().split("\n"):
        if ln.strip():
            a, b = ln.split()
            t[int(a)] = int(b)
    return t


def value(wit, N):
    f = lambda x: INF if x <= 1 else N[x]
    kind, *p = wit.split()
    p = list(map(int, p))
    if kind == "P":
        a, b = p
        return min(f(a), f(b))
    if kind == "C1":
        m, q, r = p
        assert 0 <= r <= q
        return min(f(q) - 1, f(m), f(m + 1), f(r))
    if kind == "C2":
        m, q, r, s = p
        assert 0 <= r <= q and 0 <= s <= q
        return min(f(q) - 2, f(m), f(m + 1), f(m + 2), f(r), f(s))
    raise ValueError(wit)


N24, N26 = table("data/review/in_2024.txt"), table("data/review/in_2026.txt")
cnt, bad = {1: 0, 2: 0}, []
CLAIMS = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data/claims.tsv"
for ln in CLAIMS.read_text().split("\n")[1:]:
    if not ln.strip():
        continue
    t = ln.split("\t")
    n, new, tier, wit = int(t[0]), int(t[2]), int(t[3]), t[4]
    cnt[tier] += 1
    v24, v26 = value(wit, N24), value(wit, N26)
    ok = v26 >= new and (v24 >= new if tier == 2 else v24 < new)
    if not ok:
        bad.append((n, tier, wit, v24, v26, new))
for b in bad:
    print("MISMATCH", b)
print(f"check_tiers: tier 1 = {cnt[1]}, tier 2 = {cnt[2]}, mismatches = {len(bad)}")
