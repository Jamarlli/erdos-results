"""Second, independent checker for data/certificate.txt (written from scratch, not sharing code
with propagate.c, classify.py or check.py).

Method: works in transversal-design language. A line "v old new TYPE params" claims
TD(new+2, v), i.e. N(v) >= new. For TYPE it lists every ingredient TD(k', n') demanded by the
published construction (statements as quoted in Miller-Abel-Valkov-Fraser, Symmetry 16 (2024) 1678,
Section 4), and asks an oracle whether each ingredient is known to exist, naming the source.

  P  a b      : TD(k,a), TD(k,b)                       -> TD(k, ab)          (MacNeish product)
  C1 m q r    : 0<=r<=q; TD(k+1,q), TD(k,r), TD(k,m), TD(k,m+1)  -> TD(k, mq+r)   (Wilson 1974 Thm 2.3)
  T  a b c    : 2<=a<=b<=c; TD(k-1,a), TD(k,b), TD(k,c) -> TD(k, abc)  (Dukes-Ling 2014 Thm 2.2:
                RTD(k-1,abc) from TD(k-1,a), RTD(k-1,b), RTD(k-1,c); RTD(k-1,n) <=> TD(k,n))
  C2 m q r s  : 0<=r,s<=q; TD(k+2,q), TD(k,r), TD(k,s), TD(k,m), TD(k,m+1), TD(k,m+2)
                                                        -> TD(k, mq+r+s)      (Wilson 1974 Thm 2.4)

Lower bounds are read straight from the original files:
  data/sources/sage_MOLS_handbook_data.py.txt  Handbook 2007 Table 3.87 (SageMath transcription)
  data/miller2024_table1_raw.tsv               Miller et al. 2024 Table 1 (n < 500)
  data/rosin2026_table1.tex                    Rosin arXiv:2611.16299 Table 1
plus Miller et al. Theorem 4, Dukes-Ling 2014 Table 1 and Balsa (EPAD iv7zuy) typed below.

usage: python check2.py [CERT]     (default data/certificate.txt)
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent / "data"


def is_pp(n):
    if n < 2:
        return False
    d = 2
    while n % d:
        d += 1
    while n % d == 0:
        n //= d
    return n == 1


def sage_handbook():
    txt = (HERE / "sources/sage_MOLS_handbook_data.py.txt").read_text()
    body = txt.split("_LOWER_BOUNDS = (", 1)[1].split(")", 1)[0]
    body = re.sub(r"#[^\n]*", "", body)
    vals = [int(x) for x in re.findall(r"\d+", body)]
    assert len(vals) == 10000, len(vals)
    return vals


def miller():
    rows = [r.split("\t") for r in (HERE / "miller2024_table1_raw.tsv").read_text().split("\n")]
    cols = [int(x) for x in rows[0] if x.strip().isdigit()]
    assert cols == list(range(20))
    out = {}
    for r in rows[1:]:
        cells = [c.strip() for c in r if c.strip()]
        if not cells:
            continue
        base, entries = int(cells[0]), cells[1:]
        assert len(entries) == 20 and base % 20 == 0
        for j, e in enumerate(entries):
            out[base + j] = None if e == "\u221e" else int(e)
    assert len(out) == 500
    return out


def rosin():
    out = {}
    for line in (HERE / "rosin2026_table1.tex").read_text().splitlines():
        f = [x.strip() for x in line.split("&")]
        if len(f) == 5 and f[0].isdigit():
            out[int(f[0])] = (int(f[1]), int(f[2]))
    assert len(out) == 33
    return out


HB, MI, RO = sage_handbook(), miller(), rosin()
THM4 = {567: 8, 936: 8, **{n: 10 for n in (622, 635, 754, 756, 764, 766, 774, 778, 802, 810,
                                            822, 826, 894, 906, 916, 920)}}
BALSA = {478: 7}
DL14 = {936: 8, 1224: 8, 1144: 8, 5168: 16, 6800: 16, 9424: 16, 7429: 17, 9367: 17}

# consistency of the transcriptions: Rosin's "2024" column must equal Miller's table entry
for n, (old, new) in RO.items():
    assert MI[n] == old, (n, MI[n], old)


def known(n):
    """(lower bound on N(n), source) for 2 <= n < 10000; best of all sources."""
    c = [(HB[n], "Handbook2007")]
    if n < 500 and MI[n] is not None:
        c.append((MI[n], "Miller2024-T1"))
    if n in RO:
        c.append((RO[n][1], "Rosin2026"))
    if n in THM4:
        c.append((THM4[n], "Miller2024-Thm4"))
    if n in BALSA:
        c.append((BALSA[n], "Balsa2026"))
    if n in DL14:
        c.append((DL14[n], "DukesLing2014"))
    if is_pp(n):
        c.append((n - 1, "prime power"))
    if n > 10:
        c.append((4, "Rosin2026-Thm2.2"))
    if n > 68:
        c.append((6, "Rosin2026-Thm2.3"))
    best = max(b for b, _ in c)
    return best, "+".join(s for b, s in c if b == best)


def td(k, n):
    """Is TD(k, n) known to exist? Returns source string or None."""
    if n in (0, 1):
        return "trivial"
    b, src = known(n)
    return f"N({n})>={b} [{src}]" if k <= b + 2 else None


def ingredients(v, typ, p, k):
    if typ == "P":
        a, b = p
        return (a * b == v and a > 1 and b > 1), [(k, a), (k, b)]
    if typ == "T":
        a, b, c = p
        return (a * b * c == v and 2 <= a <= b <= c), [(k - 1, a), (k, b), (k, c)]
    if typ == "C1":
        m, q, r = p
        return (m * q + r == v and 0 <= r <= q and m >= 1), [(k + 1, q), (k, r), (k, m), (k, m + 1)]
    if typ == "C2":
        m, q, r, s = p
        return ((m * q + r + s == v and 0 <= r <= q and 0 <= s <= q and m >= 1),
                [(k + 2, q), (k, r), (k, s), (k, m), (k, m + 1), (k, m + 2)])
    return False, []


def main(cert, write_report):
    lower = [n for n in range(2, 500) if MI[n] is not None and MI[n] < HB[n]]
    raised = [n for n in range(2, 500) if MI[n] is not None and MI[n] > HB[n]]
    print(f"transcription cross-check n<500: Miller2024 below Handbook at {lower}; above at {len(raised)} orders")
    good = bad = 0
    report = []
    for line in Path(cert).read_text().splitlines():
        t = line.split()
        if not t:
            continue
        v, old, new, typ, p = int(t[0]), int(t[1]), int(t[2]), t[3], list(map(int, t[4:]))
        k = new + 2
        arith, need = ingredients(v, typ, p, k)
        srcs = [td(kk, nn) for kk, nn in need]
        base = known(v)
        ok = arith and all(srcs) and new > base[0] and old == base[0] and all(nn < v for _, nn in need)
        if ok:
            good += 1
            used = sorted({s for s in srcs if s != "trivial"})
            report.append(f"{v}\t{base[0]} [{base[1]}]\t{new}\t{typ} {' '.join(t[4:])}\t" + "; ".join(used))
        else:
            bad += 1
            print("FAIL", line, "| arith", arith, "| ingredients", list(zip(need, srcs)), "| published", base)
    out = HERE / "check2_report.tsv"
    if write_report:
        out.write_text("n\tpublished [source]\tnew\tconstruction\tingredients used (beyond trivial)\n"
                       + "\n".join(report) + "\n")
    print(f"check2: {good} lines verified, {bad} failures; report in {out.name}")
    return bad


if __name__ == "__main__":
    custom = len(sys.argv) > 1
    sys.exit(1 if main(sys.argv[1] if custom else HERE / "certificate.txt", not custom) else 0)
