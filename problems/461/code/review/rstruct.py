"""Referee recount of the structure claims for the t=2000 certificate (own code, uses rcheck.profiles).
Bad = s_t(m) >= t. Stacked = divisible by >= 2 primes in (sqrt t, t).
For p-ranges (sqrt t, t^0.6] and (t^0.6, t^0.7]: bad rate among unstacked multiples,
for the certificate n and averaged over random n (empirical sampling, not a formula).
usage: rstruct.py n_file t samples
"""
import sys, random
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from rcheck import profiles, value


def stats(n, t):
    ps, prof = profiles(n, t)
    vals = [value(pr) for pr in prof]
    nbig = [sum(1 for p in pr if p * p > t) for pr in prof]
    out = {"ge_t": sum(v >= t for v in vals), "stacked": sum(x >= 2 for x in nbig),
           "stacked_and_ge_t": sum(1 for i in range(t) if nbig[i] >= 2 and vals[i] >= t)}
    for lo, hi in ((t ** 0.5, t ** 0.6), (t ** 0.6, t ** 0.7)):
        tot = bad = 0
        for i in range(t):
            if nbig[i] >= 2:
                continue
            if any(lo < p <= hi for p in prof[i]):
                tot += 1
                bad += vals[i] >= t
        out[f"({lo:.1f},{hi:.1f}]"] = (bad, tot, round(bad / tot, 3))
    return out


if __name__ == "__main__":
    n = int(open(sys.argv[1]).read().strip()); t = int(sys.argv[2]); S = int(sys.argv[3])
    print("certificate:", stats(n, t))
    rng = random.Random(12345)
    acc = {}
    for _ in range(S):
        st = stats(rng.getrandbits(8000), t)
        for k, v in st.items():
            if isinstance(v, tuple):
                a = acc.setdefault(k, [0, 0]); a[0] += v[0]; a[1] += v[1]
    print("random n:", {k: round(a / b, 3) for k, (a, b) in acc.items()})
