"""Reviewer: compare closures (P,C1,C2 only) by era with the claims and tiers."""
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]; D = ROOT / "data/review"
def load(p):
    T = {}
    for l in p.read_text().split("\n"):
        if l.strip(): a, b = map(int, l.split()); T[a] = b
    return T
IN = load(D / "in_2007.txt")
C = {e: load(D / f"closure_{e}.txt") for e in ("2007", "2019", "2024", "2026")}
diff07 = [n for n in range(2, 10000) if C["2007"][n] > IN[n]]
print("closure of Handbook-2007 inputs exceeds Handbook at", len(diff07), "orders:", diff07[:30])
tiers = {}
for l in (ROOT / "data/claims.tsv").read_text().split("\n")[1:]:
    t = l.split("\t")
    if len(t) > 3: tiers[int(t[0])] = int(t[3])
bad = 0
print("n new tier | closure2019 closure2024 closure2026")
for l in (ROOT / "data/certificate.txt").read_text().split("\n"):
    if not l.strip(): continue
    n, pub, new = map(int, l.split()[:3]); tr = tiers.get(n)
    a, b, c = C["2019"][n], C["2024"][n], C["2026"][n]
    flag = []
    if a >= new: flag.append("DERIVABLE-FROM-2019")
    if tr == 1 and b >= new: flag.append("TIER1-BUT-DERIVABLE-FROM-2024")
    if tr == 2 and b < new: flag.append("tier2-not-reached-by-PC1C2-2024")
    if c < new: flag.append("not-reached-by-PC1C2-2026")
    if flag: bad += 1
    print(n, new, tr, "|", a, b, c, " ".join(flag))
print("lines with flags:", bad)
# how many orders in 500..9999 improve over the 2007 table in the 2026 closure
imp = [n for n in range(500, 10000) if C["2026"][n] > max(IN[n], C["2024"][n])]
print("orders n>=500 where 2026 closure (P,C1,C2) beats 2024 closure:", len(imp))
