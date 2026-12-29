"""Split the improvements of the published table (prop_pub_mode0) by which inputs they need.

tier 1: new value > everything derivable (mode 1 + T: P,C1,C2,C3,C4,C6,T) from 2024-era inputs -> needs Rosin 2026.
All runs use the files with suffix T (Dukes-Ling triple product included); claims use P, C1, C2, T only.
tier 2: new value > everything derivable from 2019-era inputs, and reached from 2024-era inputs by a
        P/C1/C2/T witness (prop_2024_mode0T) -> needs Abel-Janiszczak-Staszewski 2024 / Miller et al. 2024
        values; not listed by them. The certificate then uses that 2024-era witness.
        An order that 2024-era inputs reach only through C3/C4/C6 (hole conditions not checked) is put in
        tier 1, and flagged in the last column of claims.tsv (repair 2026-12-28: this moved n = 3140).
Tiers are novelty bookkeeping only; correctness rests on the witness in certificate.txt.
tier 0: derivable from 2019-era inputs -> covered by Janiszczak-Staszewski 2019's unlisted remark; not claimed.
Writes data/certificate.txt (tiers 1-2, propagate.c format) and data/claims.tsv.
"""
from pathlib import Path

D = Path(__file__).resolve().parent.parent / "data"


def table(name):
    out = {}
    for ln in (D / name).read_text().splitlines():
        a, b = ln.split()
        out[int(a)] = int(b)
    return out


def prop(name):
    out = {}
    for ln in (D / name).read_text().splitlines():
        t = ln.split()
        out[int(t[0])] = (int(t[1]), int(t[2]), t[3:])
    return out


pub, i19, i24 = table("inputs_pub.txt"), table("inputs_2019.txt"), table("inputs_2024.txt")
p19, p24, p0, p1, q24 = (prop(f) for f in ("prop_2019_mode1T.txt", "prop_2024_mode1T.txt",
                                            "prop_pub_mode0T.txt", "prop_pub_mode1T.txt",
                                            "prop_2024_mode0T.txt"))
e19 = {n: max(i19[n], p19[n][1] if n in p19 else -1) for n in i19}
e24 = {n: max(i24[n], p24[n][1] if n in p24 else -1) for n in i24}

cert, rows, count = [], [], {0: 0, 1: 0, 2: 0}
for v, (old, new, wit) in sorted(p0.items()):
    assert old == pub[v]
    w24 = max(i24[v], q24[v][1] if v in q24 else -1)   # 2024-era inputs, P/C1/C2/T only
    tier = 0 if new <= e19[v] else (2 if new <= w24 else 1)
    count[tier] += 1
    note = ""
    if tier == 2:
        wit = q24[v][2]   # the witness uses only 2024-era inputs
    elif tier == 1 and new <= e24[v]:
        note = "2024-era inputs reach new only via unchecked C3/C4/C6: " + " ".join(p24[v][2])
    if tier:
        cert.append(f"{v} {old} {new} {' '.join(wit)}")
        rows.append(f"{v}\t{old}\t{new}\t{tier}\t{' '.join(wit)}\t2019-era:{e19[v]}\t2024-era:{e24[v]}"
                    f"\t2024-era-PC1C2T:{w24}\t{note}")
only_mode1 = sorted(set(p1) - set(p0))
(D / "certificate.txt").write_text("\n".join(cert) + "\n")
(D / "claims.tsv").write_text("n\tpublished\tnew\ttier\twitness\tbest_from_2019_inputs\tbest_from_2024_inputs\tbest_from_2024_inputs_PC1C2T\tnote\n"
                              + "\n".join(rows) + "\n")
print("tier counts", count, "| mode-1-only improvements (not claimed):", len(only_mode1))
print("gain histogram (tiers 1-2):",
      {g: sum(1 for c in cert if int(c.split()[2]) - int(c.split()[1]) == g) for g in range(1, 6)})
