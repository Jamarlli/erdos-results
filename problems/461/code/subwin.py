"""Sub-window diagnostics for a configuration.
For each prime p, the multiples of p in the window form the sub-window I_p (length ~t/p);
a multiple m = p k is 'good' (at threshold t/K) iff s(m) < t/K, i.e. s(k) < t/(Kp).
Reports, by ranges of p, the fraction of bad multiples, the stacking (multiples carrying
>= 2 primes > sqrt t), and two random-n comparisons, each like-for-like:
  - all multiples: the exact random-n expectation from the local densities,
    P(s_t(pk) >= t/K) = 1 - sum_{d < t/(Kp)} (1/d) prod_{q<t}(1-1/q);
  - unstacked multiples only: an empirical average over R random offset vectors
    (R = third argument, default 20, fixed seed), since stacking changes the conditional rate.
(Fixed 2026-12-28: the old "random-bad%" column averaged over all multiples but was printed
next to the unstacked rate, which overstated the optimiser's advantage.)
usage: python subwin.py config_file [K] [R]"""
import sys, random
from math import log, sqrt
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from analyze import load, values


def bins_for(t, K):
    return [(2, sqrt(t)), (sqrt(t), t ** 0.6), (t ** 0.6, t ** 0.7), (t ** 0.7, t ** 0.8),
            (t ** 0.8, t / K if K > 1 else t), (t / K if K > 1 else t, t)]


def stats(t, conf, D, bins):
    """Per bin: (#multiples, #bad, #unstacked, #bad unstacked)."""
    vals = values(t, conf)
    nbig = [0] * t
    for p, q, o in conf:
        if p * p > t:
            for i in range(o % p, t, p):
                nbig[i] += 1
    out = []
    for lo, hi in bins:
        nm = nb = nus = nbus = 0
        for p, q, o in conf:
            if not (lo < p <= hi):
                continue
            for i in range(o % p, t, p):
                b = vals[i] >= D
                nm += 1
                nb += b
                if p * p > t and nbig[i] >= 2:
                    continue
                nus += 1
                nbus += b
        out.append((nm, nb, nus, nbus))
    return out, vals, nbig


def main():
    t, f, conf = load(sys.argv[1])
    K = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
    R = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    D = t / K
    V = 1.0
    for p, q, o in conf:
        V *= 1 - 1 / p
    H = [0.0]
    for d in range(1, t + 1):
        H.append(H[-1] + 1 / d)
    bins = bins_for(t, K)
    st, vals, nbig = stats(t, conf, D, bins)
    rng = random.Random(461)
    racc = [[0, 0, 0, 0] for _ in bins]
    for _ in range(R):
        rconf = [(p, q, rng.randrange(q)) for p, q, o in conf]
        rs, _, _ = stats(t, rconf, D, bins)
        for a, r in zip(racc, rs):
            for k in range(4):
                a[k] += r[k]
    print(f"t={t} K={K} threshold t/K={D:.1f}; overall bad fraction {sum(v >= D for v in vals)/t:.3f}; "
          f"random-n bad fraction (exact) {1 - V*H[int(-(-D//1))-1]:.3f}; random samples R={R}")
    print("p-range             #mult  bad%(all)  random(all,exact)  bad%(unstacked)  random(unstacked,R)  stacked%")
    for (lo, hi), (nm, nb, nus, nbus), ra in zip(bins, st, racc):
        if not nm:
            continue
        rnd = 0.0
        for p, q, o in conf:
            if lo < p <= hi:
                dmax = max(0, min(int(-(-(D / p) // 1)) - 1, t))
                rnd += (1 - V * H[dmax]) * len(range(o % p, t, p))
        print(f"({lo:7.1f},{hi:7.1f}]  {nm:6d}  {100*nb/nm:8.1f}  {100*rnd/nm:12.1f}  {100*nbus/max(nus,1):14.1f}  "
              f"{100*ra[3]/max(ra[2],1):16.1f}  {100*(nm-nus)/nm:12.1f}")
    free = [i for i in range(t) if nbig[i] == 0]
    print(f"positions free of primes > sqrt t: {len(free)} = {len(free)/t:.3f} t ; bad among them {sum(vals[i] >= D for i in free)/max(len(free),1):.3f}")
    print(f"positions with >=2 primes > sqrt t: {sum(1 for x in nbig if x >= 2)}")


if __name__ == "__main__":
    main()
