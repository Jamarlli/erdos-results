"""Independent checker for the MOLS propagation certificate.

Written separately from propagate.c / search.py / make_inputs.py: it re-reads the source tables
itself, rebuilds the published bounds, and verifies each certificate line directly.

usage: python check.py CERT
CERT lines: "v published new TYPE params"  (see propagate.c for the TYPE meanings).
"""
import re
import sys
from pathlib import Path

from sympy import factorint

D = Path(__file__).resolve().parent.parent / "data"
BIG = float("inf")


def prime_power(n):
    return n >= 2 and len(factorint(n)) == 1


# --- published sources -------------------------------------------------------------
def miller_table():
    """Miller-Abel-Valkov-Fraser 2024, Table 1: entry (row i, column j) bounds N(i+j)."""
    lines = (D / "miller2024_table1_raw.tsv").read_text().splitlines()
    cols = [int(t) for t in lines[0].split()]
    out = {}
    for ln in lines[1:]:
        toks = ln.split()
        if not toks:
            continue
        i, vals = int(toks[0]), toks[1:]
        assert len(vals) == len(cols)
        for j, t in zip(cols, vals):
            out[i + j] = BIG if t == "\u221e" else int(t)
    assert sorted(out) == list(range(500))
    return out


def handbook():
    h = {}
    for ln in (D / "handbook2007_table387.txt").read_text().splitlines():
        if ln and ln[0] != "#":
            a, b = map(int, ln.split())
            h[a] = b
    assert sorted(h) == list(range(10000))
    return h


def rosin():
    r = {}
    for ln in (D / "rosin2026_table1.tex").read_text().splitlines():
        m = re.match(r"^(\d+) & (\d+) & (\d+) & (\d+) &", ln)
        if m:
            n, old, new, gain = map(int, m.groups())
            assert new - old == gain
            r[n] = new
    assert len(r) == 33
    return r


MT = miller_table()
HB = handbook()
RO = rosin()
# Miller et al. 2024 Theorem 3/4 values above 500 (typed from the paper text), Balsa 2026
EXTRA = {567: 8, 936: 8, 478: 7}
# Dukes-Ling 2014 (arXiv:1401.1466) Table 1
EXTRA.update({1224: 8, 1144: 8, 5168: 16, 6800: 16, 9424: 16, 7429: 17, 9367: 17})
EXTRA.update({n: 10 for n in [622, 635, 754, 756, 764, 766, 774, 778, 802, 810, 822, 826,
                              894, 906, 916, 920]})


def published(n):
    if n <= 1:
        return BIG
    cands = [MT[n] if n < 500 else HB[n], RO.get(n, 0), EXTRA.get(n, 0)]
    if n == 500:
        cands.append(7)
    if prime_power(n):
        cands.append(n - 1)
    if n > 10:
        cands.append(4)   # Rosin 2026, Thm 2.2
    if n > 68:
        cands.append(6)   # Rosin 2026, Thm 2.3
    return max(cands)


# --- construction checks -------------------------------------------------------------
def disjoint_blocks(V, K, n, h):
    """Sufficient condition for a TD(K+2, n) (from N(n) >= K) with h pairwise disjoint blocks."""
    if h <= 1:
        return True
    if V(n) >= K + 1 and h <= n:
        return True
    k = K + 2
    return (h - 1) * (k * (n - 1) + 1) < n * n


def value(V, v, typ, p):
    """Bound implied by the witness, or None if a parameter condition fails."""
    if typ == "P":
        a, b = p
        return min(V(a), V(b)) if a * b == v and a >= 2 and b >= 2 else None
    if typ == "T":
        a, b, c = p
        if not (2 <= a <= b <= c and a * b * c == v):
            return None
        return min(V(a) + 1, V(b), V(c))
    if typ == "C1":
        m, q, r = p
        if not (m >= 1 and q >= 2 and 0 <= r <= q and m * q + r == v):
            return None
        return min(V(q) - 1, V(m), V(m + 1), V(r))
    if typ == "C2":
        m, q, r, s = p
        if not (m >= 1 and q >= 2 and 0 <= r <= q and 0 <= s <= q and m * q + r + s == v):
            return None
        return min(V(q) - 2, V(m), V(m + 1), V(m + 2), V(r), V(s))
    if typ == "C3":
        m, q, r = p
        if not (m >= 1 and r >= 1 and m * q + r == v):
            return None
        K = min(V(q) - r, V(m), V(m + 1), V(m + r))
        return K if disjoint_blocks(V, K, m + r, r) else None
    if typ == "C6":
        m, q, r = p
        if not (prime_power(q) and 0 <= r <= q + 1 and m * q + r == v):
            return None
        return min(q - 1 - r, V(m), V(m + 1), V(m + 2))
    if typ == "C4":
        m, q, r, s, y = p
        if not (1 <= s <= q - 1 and r >= 1 and y in (r, r + 1) and m * q + r + s == v):
            return None
        K = min(V(q) - r - 1, V(s), V(m), V(m + 1), V(m + 2), V(m + y))
        return K if disjoint_blocks(V, K, m + y, y) else None
    return None


def main(cert):
    proved = {}

    def V(x):
        return max(published(x), proved.get(x, 0))

    rows = []
    for ln in Path(cert).read_text().splitlines():
        t = ln.split()
        if t:
            rows.append((int(t[0]), int(t[1]), int(t[2]), t[3], tuple(map(int, t[4:]))))
    rows.sort()
    bad = 0
    for v, old, new, typ, p in rows:
        pub = published(v)
        got = value(V, v, typ, p)
        ok = got is not None and got >= new and new > pub and old == pub
        # every input order must be smaller than v (no circularity)
        ok = ok and all(x < v for x in _inputs(typ, p))
        if not ok:
            bad += 1
            print("FAIL", v, old, new, typ, p, "published", pub, "witness gives", got)
            continue
        proved[v] = new
    chained = [v for v, _, _, typ, p in rows if any(x in proved for x in _inputs(typ, p))]
    print(f"checked {len(rows)} lines, {bad} failures, {len(rows) - bad} verified improvements")
    print("improvements using another new value as input:", len(chained))


def _inputs(typ, p):
    if typ in ("P", "T"):
        return list(p)
    if typ == "C1":
        m, q, r = p
        return [q, m, m + 1, r]
    if typ == "C3":
        m, q, r = p
        return [q, m, m + 1, m + r]
    if typ == "C6":
        m, q, r = p
        return [m, m + 1, m + 2]
    if typ == "C2":
        m, q, r, s = p
        return [q, m, m + 1, m + 2, r, s]
    m, q, r, s, y = p
    return [q, s, m, m + 1, m + 2, m + y]


if __name__ == "__main__":
    main(sys.argv[1])
