"""Structure of a configuration (offsets o_p, position i <-> m = n+1+i, p^k | m iff i = o_p mod p^k).
Computes the smooth part (as gcd(m, M_t), exact for values < t) of every position and statistics."""
import sys
from collections import Counter
from math import log


def load(fn):
    lines = open(fn).read().split("\n")
    t, f = map(int, lines[0].split())
    conf = []
    for ln in lines[1:]:
        if ln.strip():
            p, q, o = map(int, ln.split())
            conf.append((p, q, o))
    return t, f, conf


def values(t, conf):
    vals = [1] * t
    for p, q, o in conf:
        pk = p
        while pk <= q:
            for i in range(o % pk, t, pk):
                vals[i] *= p
            pk *= p
    return vals


def main():
    t, f, conf = load(sys.argv[1])
    vals = values(t, conf)
    cnt = Counter(vals)
    fd = len(cnt)
    print(f"t={t} f={fd} (file says {f}) ratio={fd/t:.4f}")
    big = sum(1 for v in vals if v >= t)
    print(f"positions with s>=t (unique values): {big} = {big/t:.3f} t")
    small_vals = [v for v in cnt if v < t]
    print(f"distinct values < t: {len(small_vals)};  positions with s<t: {t-big}")
    for K in (2, 4, 8, 16, 32):
        b = sum(1 for v in vals if v >= t / K)
        print(f"  K={K:3d}: #{{s >= t/K}} = {b} = {b/t:.3f} t ; distinct values >= t/K: {sum(1 for v in cnt if v >= t/K)}")
    hist = Counter(cnt.values())
    print("class-size histogram (size: #classes):", dict(sorted(hist.items())))
    top = sorted(((c, v) for v, c in cnt.items()), reverse=True)[:25]
    print("largest classes (size, value):", top)
    # where do big primes sit?
    pos_big = Counter()
    for p, q, o in conf:
        if p * p > t:
            for i in range(o % p, t, p):
                pos_big[i] += 1
    stack = sorted(pos_big.items(), key=lambda x: -x[1])[:10]
    print("positions hit by most primes > sqrt t (pos, #primes):", stack)
    # log-mass
    lm = sum(log(v) for v in vals) / t
    print(f"mean log s = {lm:.3f}, log t = {log(t):.3f}")


if __name__ == "__main__":
    main()
