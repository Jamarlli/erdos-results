"""Referee: check Facts 1-2 of Theorem S for all q = 2^a 3^b <= QMAX, the M_q bound on the
elements actually used, and the inequality |R+A_q^0| >= (r + c(r)) q on random and structured
R for larger q (sanity only; Theorem S is proved by hand).
Usage: python ref_theoremS_facts.py QMAX NRAND"""
import sys, random
from math import sqrt

QMAX, NRAND = int(sys.argv[1]), int(sys.argv[2])


def c(r):
    return (-9 * r + sqrt(81 * r * r + 32 * r * (1 - r))) / 16


def Aq(q):
    P2 = {pow(2, m, q) for m in range(2 * q.bit_length() + q + 1)}
    P3 = {pow(3, n, q) for n in range(2 * q.bit_length() + q + 1)}
    return {0} | {x * y % q for x in P2 for y in P3}


qs = sorted({2 ** a * 3 ** b for a in range(0, 20) for b in range(0, 13) if 2 ** a * 3 ** b <= QMAX})
bad = 0
for q in qs:
    a = (q & -q).bit_length() - 1
    b = 0
    t = q >> a
    while t % 3 == 0:
        t //= 3; b += 1
    two, three = 2 ** a, 3 ** b
    # elements used in the proof, with explicit exponent ranges, and their size vs M_q
    from math import log
    logM = max((a + 2 * 3 ** (b - 1)) * log(2) + b * log(3) if b >= 1 else a * log(2),
               (b + (2 ** (a - 2) if a >= 2 else 1)) * log(3))
    used = set([0]); maxlog = 0.0
    for n in range(b):  # Fact 1: m in [a, a + phi(3^(b-n)))
        ph = 2 * 3 ** (b - n - 1)
        for m in range(a, a + ph):
            used.add(pow(2, m, q) * pow(3, n, q) % q); maxlog = max(maxlog, m * log(2) + n * log(3))
    per = 2 ** (a - 2) if a >= 3 else 2
    for n in range(b, b + per):  # Fact 2: 3^n, n in [b, b + ord)
        used.add(pow(3, n, q)); maxlog = max(maxlog, n * log(3))
    f1 = all((k * two) % q in used for k in range(three))
    if a >= 3:
        f2 = all(x in used for x in range(0, q, three) if (x % two) % 8 == 1)
    else:
        f2 = all(x in used for x in range(0, q, three) if (x % two) == 1 % two)
    if maxlog > logM + 1e-9:
        print("MQ-EXCEEDED", q, maxlog, logM); bad += 1
    if not (f1 and f2):
        bad += 1
        print("FAIL", q, a, b, f1, f2)
print(f"facts checked for {len(qs)} moduli q<={QMAX}, failures={bad}")

rng = random.Random(1)
worst = 1e9
for q in [48, 54, 64, 72, 96, 108, 128, 144, 192, 216, 256, 288, 384, 432, 512, 576, 648, 729, 768, 864, 972, 1024, 1152]:
    S = sorted(Aq(q))
    for trial in range(NRAND):
        kind = trial % 4
        if kind == 0:
            s = rng.randint(1, q - 1); R = set(rng.sample(range(q), s))
        elif kind == 1:
            s = rng.randint(1, q - 1); st = rng.randrange(q); R = {(st + i) % q for i in range(s)}
        elif kind == 2:  # union of cosets of a subgroup d Z/q
            d = rng.choice([d for d in range(2, q) if q % d == 0])
            cos = rng.sample(range(d), rng.randint(1, max(1, d - 1)))
            R = {x for x in range(q) if x % d in cos}
        else:  # product-like set X x Y under CRT
            R = set(x for x in range(q) if rng.random() < 0.5)
        if not R or len(R) == q:
            continue
        RS = {(x + y) % q for x in R for y in S}
        r = len(R) / q
        sl = (len(RS) - len(R)) / q - c(r)
        worst = min(worst, sl)
        if sl < -1e-12:
            print("VIOLATION", q, len(R))
print(f"random/structured tests: worst slack {worst:+.5f}")
