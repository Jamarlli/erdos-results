"""Propagate updated MOLS lower bounds through standard recursive constructions.

Inputs:
  data/miller2024_table1_raw.tsv  Table 1 of Miller-Abel-Valkov-Fraser, Symmetry 16 (2024) 1678
                                   (lower bounds for N(n), n < 500), parsed from the open-access HTML.
  New values after that table: Rosin arXiv:2611.16299 Table 1 (33 orders), Rosin Thms 2.2/2.3
  (N(n) >= 4 for n > 10, N(n) >= 6 for n > 68), Balsa N(478) >= 7 (EPAD, verified).

Constructions (K = number of MOLS, TD(K+2, n) <=> N(n) >= K):
  P : N(ab) >= min(N(a), N(b))                                  (MacNeish / Handbook III.3.? )
  C1: v = mq + r, 0<=r<=q : min(N(q)-1, N(m), N(m+1), N(r))      Wilson 1974 Thm 2.3
  C2: v = mq + r + s, 0<=r,s<=q : min(N(q)-2, N(m), N(m+1), N(m+2), N(r), N(s))   Wilson 1974 Thm 2.4

Writes data/improvements.json (certificate) and prints a summary.
"""
import json, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INF = 10**9
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 500
EXTRA = len(sys.argv) > 2 and sys.argv[2] == 'extra'


def is_prime_power(n):
    if n < 2:
        return False
    p = 2
    while p * p <= n:
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
        p += 1
    return True


def load_table():
    T = {}
    rows = (ROOT / "data/miller2024_table1_raw.tsv").read_text().split("\n")
    head = [int(x) for x in rows[0].split("\t")[3:]]
    for line in rows[1:]:
        f = line.split("\t")
        if len(f) < 3:
            continue
        base = int(f[1])
        for j, val in zip(head, f[2:]):
            n = base + j
            T[n] = INF if val.strip() == "\u221e" else int(val)
    return T


ROSIN = {22: 4, 45: 7, 50: 7, 54: 9, 60: 6, 72: 8, 74: 6, 78: 7, 80: 10, 85: 7, 90: 8, 92: 7,
         96: 11, 98: 7, 144: 14, 162: 9, 175: 7, 183: 7, 192: 9, 207: 9, 225: 9, 288: 17,
         324: 11, 328: 9, 335: 9, 427: 12, 430: 11, 442: 11, 456: 11, 469: 11, 482: 7,
         486: 9, 494: 11}
BALSA = {478: 7}


def baseline(T, top):
    """Best published value: Table 1, Rosin, Balsa, prime powers, Rosin's >=4 / >=6 theorems."""
    B = {0: INF, 1: INF}
    for n in range(2, top):
        b = T.get(n, 0)
        if n == 500:
            b = max(b, 7)
        if is_prime_power(n):
            b = max(b, n - 1)
        b = max(b, ROSIN.get(n, 0), BALSA.get(n, 0))
        if n > 10:
            b = max(b, 4)
        if n > 68:
            b = max(b, 6)
        B[n] = b
    return B


def best_construction(N, v):
    """Best bound for v from P, C1, C2 using bounds N on smaller orders. Returns (value, witness)."""
    best, wit = 0, None
    for a in range(2, int(v ** 0.5) + 1):
        if v % a == 0:
            val = min(N[a], N[v // a])
            if val > best:
                best, wit = val, ("P", a, v // a)
    for q in range(2, v):
        if N[q] - 1 <= best:
            continue
        for m in range(1, v // q + 1):
            r = v - m * q
            if 0 <= r <= q:
                val = min(N[q] - 1, N[m], N[m + 1], N[r])
                if val > best:
                    best, wit = val, ("C1", m, q, r)
            if N[q] - 2 > best:
                rest = v - m * q
                for r in range(0, min(q, rest) + 1):
                    s = rest - r
                    if s < r or s > q:
                        continue
                    val = min(N[q] - 2, N[m], N[m + 1], N[m + 2], N[r], N[s])
                    if val > best:
                        best, wit = val, ("C2", m, q, r, s)
    if EXTRA:
        best, wit = extra_constructions(N, v, best, wit)
    return best, wit


def holes_ok(N, K, n, h):
    """A TD(K+2, n) with h pairwise disjoint blocks exists, given N(n) >= K (sufficient tests only)."""
    k = K + 2
    if h <= 1:
        return True
    if N[n] >= K + 1 and h <= n:      # TD(k+1,n): blocks through a point of the extra group
        return True
    return (h - 1) * (k * (n - 1) + 1) < n * n   # greedy


def extra_constructions(N, v, best, wit):
    # C3 (Wojtas): v = mq + r, TD(k+r,q), TD(k,m), TD(k,m+1), ITD(k; m+r; r holes of size 1)
    for q in range(2, v):
        for m in range(1, v // q + 1):
            r = v - m * q
            if r < 1 or N[q] - r <= best:
                continue
            K = min(N[q] - r, N[m], N[m + 1], N[m + r])
            if K > best and holes_ok(N, K, m + r, r):
                best, wit = K, ("C3", m, q, r)
    # C6: q prime power, v = mq + r, k + r <= q + 1 (oval), every block meets <= 2 truncated groups
    for q in range(2, v):
        if not is_prime_power(q):
            continue
        for m in range(1, v // q + 1):
            r = v - m * q
            if 0 <= r <= q + 1:
                K = min(q - 1 - r, N[m], N[m + 1], N[m + 2])
                if K > best:
                    best, wit = K, ("C6", m, q, r)
    # C4 (Brouwer-van Rees): v = mq + r + s, 1 <= s <= q-1, TD(k+r+1,q)
    for q in range(3, v):
        for m in range(1, v // q + 1):
            rest = v - m * q
            for r in range(1, rest):
                s = rest - r
                if not (1 <= s <= q - 1) or N[q] - r - 1 <= best:
                    continue
                base = min(N[q] - r - 1, N[s], N[m], N[m + 1], N[m + 2])
                for y in (r, r + 1):
                    K = min(base, N[m + y])
                    if K > best and holes_ok(N, K, m + y, y):
                        best, wit = K, ("C4", m, q, r, s, y)
    return best, wit


def propagate(start, top):
    N = dict(start)
    wit = {}
    changed = True
    while changed:
        changed = False
        for v in range(2, top):
            val, w = best_construction(N, v)
            if val > N[v]:
                N[v], wit[v] = val, w
                changed = True
    return N, wit


def main():
    T = load_table()
    top = LIMIT
    # sanity: the 2024 inputs alone should not beat the 2024 table below 500
    old = {0: INF, 1: INF}
    for n in range(2, top):
        old[n] = max(T.get(n, 0), n - 1 if is_prime_power(n) else 0)
    Nold, wold = propagate(old, min(top, 500))
    print("2024 inputs alone beat Table 1 at:", sorted(wold))
    B = baseline(T, top)
    Nnew, wnew = propagate(B, top)
    imp = {v: {"new": Nnew[v], "published": B[v], "witness": wnew[v]} for v in sorted(wnew)}
    for v, d in imp.items():
        print(v, d["published"], "->", d["new"], d["witness"])
    out = {"note": "lower bounds; witness tuples: P(a,b) n=ab; C1(m,q,r) n=mq+r; C2(m,q,r,s) n=mq+r+s",
           "inputs": {str(n): B[n] for n in range(2, top) if B[n] < INF},
           "improvements": {str(v): d for v, d in imp.items()}}
    (ROOT / f"data/improvements_lt{top}{'_extra' if EXTRA else ''}.json").write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
