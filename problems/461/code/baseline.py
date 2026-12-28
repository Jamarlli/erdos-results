"""Random-n baseline: f(n,t) for n uniform mod M_t (offsets o_p uniform mod p^{e_p},
independent by CRT), sampled exactly via valuation profiles.  Also reports the exact
expectation of #{m : s_t(m) >= t} = t * (1 - H_{t-1} * prod_{p<t}(1-1/p)).

usage: python baseline.py t samples seed
"""
import sys, random
from fractions import Fraction
from sympy import primerange


def main():
    t, S, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    ps = list(primerange(2, t))
    qe = []
    for p in ps:
        q, e = 1, 0
        while q < t:
            q *= p; e += 1
        qe.append((p, q, e))
    fs, gs = [], []
    for _ in range(S):
        prof = [[] for _ in range(t)]
        for (p, q, e) in qe:
            o = rng.randrange(q)
            # valuations: i = o (mod p^k)
            pk = p
            for k in range(1, e + 1):
                r = o % pk
                for i in range(r, t, pk):
                    prof[i].append(p)  # one more factor p at position i
                pk *= p
        vals = []
        for i in range(t):
            v = 1
            for p in prof[i]:
                v *= p
            vals.append(v)
        fs.append(len(set(vals)))
        gs.append(sum(1 for v in vals if v >= t))
    H = sum(Fraction(1, d) for d in range(1, t))
    P = Fraction(1)
    for p in ps:
        P *= Fraction(p - 1, p)
    eg = 1 - float(H * P)
    mf = sum(fs) / S
    print(f"t={t} samples={S}: mean f/t={mf / t:.4f}  min f/t={min(fs) / t:.4f}  "
          f"mean #(s>=t)/t={sum(gs) / S / t:.4f}  exact E#(s>=t)/t={eg:.4f}")


if __name__ == "__main__":
    main()
