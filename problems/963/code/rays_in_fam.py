"""rays_in_fam.py -- which rays of a m5_leaves_any.py output lie inside one of its two-dimensional families (positive combination of R1, R2).  usage: rays_in_fam.py analysis_file"""
import re, ast, sys
from fractions import Fraction
fams, rays = [], []
for line in open(sys.argv[1]):
    if line.startswith("family"):
        a = re.findall(r"\[[^\]]*\]", line)
        fams.append((ast.literal_eval(a[0]), ast.literal_eval(a[1])))
    elif line.startswith("ray"):
        rays.append(ast.literal_eval(re.findall(r"\[[^\]]*\]", line)[0]))
inside = 0
for v in rays:
    for R1, R2 in fams:
        # solve v = l R1 + m R2 using two coordinates, then check all
        ok = False
        for i in range(13):
            for j in range(i + 1, 13):
                det = R1[i] * R2[j] - R1[j] * R2[i]
                if det:
                    l = Fraction(v[i] * R2[j] - v[j] * R2[i], det)
                    m = Fraction(R1[i] * v[j] - R1[j] * v[i], det)
                    ok = l > 0 and m > 0 and all(l * a + m * b == x for a, b, x in zip(R1, R2, v))
                    break
            else:
                continue
            break
        if ok:
            inside += 1
            print("ray", v, "in family", R1, R2)
            break
print(len(rays), "rays,", inside, "inside a family")
