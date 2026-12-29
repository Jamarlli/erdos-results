"""Reviewer: build input tables for closure.c from the Sage Handbook file plus reviewer-typed updates.
Writes data/review/in_2007.txt, in_2019.txt, in_2024.txt, in_2026.txt.
Also prints where Miller et al. 2024 Table 1 (author's transcription) exceeds the Handbook, as a cross-check."""
import ast, re
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
src = (ROOT / "data/sources/sage_MOLS_handbook_data.py.txt").read_text()
body = re.sub(r"#[^\n]*", "", re.search(r"_LOWER_BOUNDS = \((.*?)\)\s*\n", src, re.S).group(1))
H = list(ast.literal_eval("(" + body + ")"))
out = ROOT / "data/review"; out.mkdir(parents=True, exist_ok=True)

U2019 = {14: 4, 18: 5, 60: 5, 35: 6, 48: 10, 63: 8, 96: 8,
         936: 8, 1144: 8, 1224: 8, 5168: 16, 6800: 16, 9424: 16, 7429: 17, 9367: 17}
U2024 = dict(U2019); U2024.update({54: 8, 96: 10, 108: 9, 567: 8})
U2024.update({n: 10 for n in (622, 635, 754, 756, 764, 766, 774, 778, 802, 810, 822, 826, 894, 906, 916, 920)})
ROSIN = {22: 4, 45: 7, 50: 7, 54: 9, 60: 6, 72: 8, 74: 6, 78: 7, 80: 10, 85: 7, 90: 8, 92: 7, 96: 11,
         98: 7, 144: 14, 162: 9, 175: 7, 183: 7, 192: 9, 207: 9, 225: 9, 288: 17, 324: 11, 328: 9,
         335: 9, 427: 12, 430: 11, 442: 11, 456: 11, 469: 11, 482: 7, 486: 9, 494: 11}
U2026 = dict(U2024); U2026.update({478: 7})
for k, v in ROSIN.items(): U2026[k] = max(U2026.get(k, 0), v)

for name, U in (("2007", {}), ("2019", U2019), ("2024", U2024), ("2026", U2026)):
    with open(out / f"in_{name}.txt", "w") as f:
        for n in range(10000):
            f.write(f"{n} {max(H[n], U.get(n, 0))}\n")

# cross-check of author's Miller transcription (n<500)
rows = (ROOT / "data/miller2024_table1_raw.tsv").read_text().split("\n")[1:]
M = {}
for row in rows:
    t = row.split("\t")
    if len(t) < 3 or not t[1].strip().isdigit(): continue
    b = int(t[1])
    for j, x in enumerate(t[2:22]):
        if x.strip().isdigit(): M[b + j] = int(x)
print("Miller T1 > Handbook at:", {n: (H[n], M[n]) for n in sorted(M) if M[n] > H[n]})
print("Miller T1 < Handbook at:", {n: (H[n], M[n]) for n in sorted(M) if M[n] < H[n]})
