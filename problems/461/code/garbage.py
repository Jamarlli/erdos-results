"""Print the factorisations of the 'garbage' positions (s >= t/K) of a configuration."""
import sys
from collections import Counter
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from analyze import load


def profile(t, conf, i):
    fac = {}
    for p, q, o in conf:
        pk, v = p, 0
        while pk <= q and (i - o) % pk == 0:
            v += 1
            pk *= p
        if v:
            fac[p] = v
    return fac


def main():
    t, f, conf = load(sys.argv[1])
    K = float(sys.argv[2])
    D = t / K
    rows = []
    for i in range(t):
        fac = profile(t, conf, i)
        s = 1
        for p, v in fac.items():
            s *= p ** v
        if s >= D:
            big = [p for p in fac if p > D]
            med = [p for p in fac if t ** 0.5 < p <= D]
            rows.append((i, s, fac, big, med))
    nb = Counter(len(r[3]) for r in rows)
    print(f"garbage positions: {len(rows)}; by number of primes > t/K dividing: {dict(sorted(nb.items()))}")
    nobig = [r for r in rows if not r[3]]
    print(f"garbage positions with no prime > t/K: {len(nobig)}")
    for r in nobig[:40]:
        print(r[0], r[1], r[2])


if __name__ == "__main__":
    main()
