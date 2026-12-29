"""classify13.py -- is every given 13-element odd set with d <= 5 in the project's list
(a dilate of a listed ray, or a point a R1 + b R2, a, b > 0, of a listed family)?
usage: classify13.py data_dir sets_file   (also checks the 14 13-subsets of O14)"""
import re, sys, math
from fractions import Fraction


def parse(path):
    rays, fams = set(), set()
    for line in open(path):
        if line.startswith("ray "):
            rays.add(tuple(int(x) for x in re.search(r"\[([^\]]*)\]", line).group(1).split(",")))
        elif line.startswith("family "):
            g = re.findall(r"\[([^\]]*)\]", line)
            fams.add((tuple(int(x) for x in g[0].split(",")), tuple(int(x) for x in g[1].split(","))))
    return rays, fams


def prim(v):
    g = 0
    for x in v:
        g = math.gcd(g, x)
    return tuple(x // g for x in v)


def in_family(O, R1, R2):
    # solve O = a R1 + b R2 from two independent coordinates, then check all
    n = len(O)
    for i in range(n):
        for j in range(i + 1, n):
            det = R1[i] * R2[j] - R1[j] * R2[i]
            if det:
                a = Fraction(O[i] * R2[j] - O[j] * R2[i], det)
                b = Fraction(R1[i] * O[j] - R1[j] * O[i], det)
                ok = all(a * R1[k] + b * R2[k] == O[k] for k in range(n))
                return ok and a > 0 and b > 0
    return False


d = sys.argv[1]
r1, f1 = parse(d + "/m5_o13_all_indep.txt")
r2, f2 = parse(d + "/m5_o13_all_os2.txt")
rays = {prim(r) for r in r1 | r2}
fams = f1 | f2


def where(O):
    O = tuple(sorted(O))
    p = prim(O)
    hits = []
    if p in rays:
        hits.append("ray")
    for k, (R1, R2) in enumerate(sorted(fams)):
        if in_family(p, R1, R2):
            hits.append("fam%d" % k)
    return hits


O14 = list(range(1, 24, 2)) + [27, 29]
miss = 0
for x in O14:
    s = [y for y in O14 if y != x]
    h = where(s)
    if not h:
        miss += 1
        print("O14 minus", x, "NOT FOUND")
print("13-subsets of O14 not in the list:", miss)
sets = [tuple(int(t) for t in line.split()) for line in open(sys.argv[2]) if line.strip()]
nf = 0
stats = {}
for O in sets:
    h = where(O)
    key = "ray" if "ray" in h else ("family" if h else "MISSING")
    stats[key] = stats.get(key, 0) + 1
    if not h:
        nf += 1
        print("MISSING", O)
print(sys.argv[2], "sets", len(sets), stats, "missing", nf)
