"""Third-round novelty cross-check (independent of propagate.c / closure.c).

For each claimed order n with claimed value v, ask whether v is reachable from an
older input table by ONE application of
  P   N(ab)       >= min(N(a), N(b))
  C1  N(mq+r)     >= min(N(q)-1, N(m), N(m+1), N(r)),            0<=r<=q
  C2  N(mq+r+s)   >= min(N(q)-2, N(m), N(m+1), N(m+2), N(r), N(s)), 0<=r,s<=q
  W   N(mq+r)     >= min(N(q)-r, N(m), N(m+1), N(m+r))   (Wojtas, Miller's Constr. 3), r>=2
  T   N(abc)      >= min(N(a)+1, N(b), N(c))   (Dukes-Ling; applied without side conditions,
                                                which is conservative for this purpose)
where the older table is first closed under P and C1 (iterated in increasing n),
so unlisted P/C1 consequences of the old inputs count as old.
Eras: 2019 = Handbook(+Dinitz) + {14:4,18:5,35:6,48:10,63:8,96:8};
      2024 = 2019 + Miller Table 1 values {54:8,96:10,108:9,486:8};
      2026 = 2024 + Rosin's 33 values.
"""
import numpy as np, numba as nb, sys
sys.path.insert(0, "code/review")
import importlib.util
spec = importlib.util.spec_from_file_location(
    "c3", "code/review/adv3_check.py")
# reuse only the parsed Handbook list; adv3_check prints its own report on import
import io, contextlib
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    c3 = importlib.util.module_from_spec(spec); spec.loader.exec_module(c3)
HB = c3.HB
INF = 10 ** 6
LIM = 10000

def table(extra):
    N = np.array(HB, dtype=np.int64)
    N[0] = N[1] = INF
    for d in extra:
        for k, v in d.items():
            N[k] = max(N[k], v)
    return N

E2019 = {14: 4, 18: 5, 35: 6, 48: 10, 63: 8, 96: 8}
E2024 = {54: 8, 96: 10, 108: 9, 486: 8}

@nb.njit(cache=False)
def close_pc1(N):
    n_lim = N.size
    for n in range(2, n_lim):
        b = N[n]
        a = 2
        while a * a <= n:
            if n % a == 0:
                v = min(N[a], N[n // a])
                if v > b:
                    b = v
            a += 1
        for q in range(2, n):
            if N[q] - 1 <= b:
                continue
            m = n // q
            for mm in (m, m - 1):
                if mm < 2:
                    continue
                r = n - mm * q
                if r < 0 or r > q or mm + 1 >= n:
                    continue
                v = min(N[q] - 1, N[mm], N[mm + 1], N[r])
                if v > b:
                    b = v
        N[n] = b
    return N

@nb.njit(cache=False)
def best_onestep(N, n, v):
    # returns a code >0 if value v is reachable at n by one step, else 0
    a = 2
    while a * a <= n:
        if n % a == 0 and min(N[a], N[n // a]) >= v:
            return 1
        a += 1
    for q in range(2, n):
        if N[q] - 1 < v:
            continue
        for mm in range(max(2, (n - 2 * q) // q), n // q + 1):
            t = n - mm * q
            if mm + 2 >= n:
                continue
            # C1
            if 0 <= t <= q and min(N[q] - 1, N[mm], N[mm + 1], N[t]) >= v:
                return 2
            # C2
            if N[q] - 2 >= v and 0 <= t <= 2 * q and min(N[mm], N[mm + 1], N[mm + 2]) >= v:
                lo = max(0, t - q)
                hi = min(q, t)
                for r in range(lo, hi + 1):
                    if N[r] >= v and N[t - r] >= v:
                        return 3
    # Wojtas: n = mq + r, r >= 2, needs N(q) - r >= v
    for q in range(2, n):
        rmax = N[q] - v
        if rmax < 2:
            continue
        mm = (n - 2) // q
        while mm >= 2:
            r = n - mm * q
            if r > rmax:
                break
            if mm + r < n and min(N[mm], N[mm + 1], N[mm + r]) >= v:
                return 4
            mm -= 1
    # Dukes-Ling triple product
    a = 2
    while a * a * a <= n:
        if n % a == 0:
            rest = n // a
            b = a
            while b * b <= rest:
                if rest % b == 0:
                    c = rest // b
                    if min(N[a] + 1, N[b], N[c]) >= v:
                        return 5
                b += 1
        a += 1
    return 0

cert = [l.split() for l in open(
    "data/certificate.txt") if l.strip()]
NAMES = {1: "P", 2: "C1", 3: "C2", 4: "Wojtas", 5: "T"}
T19 = close_pc1(table([E2019]))
T24 = close_pc1(table([E2019, E2024]))
T26 = close_pc1(table([E2019, E2024, c3.ROSIN]))
hb = np.array(HB, dtype=np.int64)
print("P/C1 closure of 2019 table exceeds Handbook at", int((T19[2:] > hb[2:]).sum()), "orders")
r19 = r24 = 0
tiers = {}
for f in cert:
    n, pub, v = int(f[0]), int(f[1]), int(f[2])
    a19 = best_onestep(T19, n, v)
    a24 = best_onestep(T24, n, v)
    a26 = best_onestep(T26, n, v)
    better = best_onestep(T26, n, v + 1)
    if a19:
        r19 += 1
        print("REACHED FROM 2019 ERA", n, v, NAMES[a19])
    if a24:
        r24 += 1
    tiers[(a24 > 0)] = tiers.get(a24 > 0, 0) + 1
    if not a26:
        print("NOT REACHED FROM 2026 ERA?!", n, v)
    if better:
        print("note: 2026 inputs give >= %d at %d (%s); claim says %d" % (v + 1, n, NAMES[better], v))
    if a24:
        print("2024-era reaches", n, v, "via", NAMES[a24])
print("adv3_onestep: reached from 2019 era: %d; from 2024 era: %d (of %d)" % (r19, r24, len(cert)))
