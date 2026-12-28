# Exact check of sieve survivors: reads sieve logs (SURV x / SURVX X x=...) and tests P_k(x)+1 = square exactly.
import sys, re
from math import isqrt, prod
k = int(sys.argv[1])
for fn in sys.argv[2:]:
    for line in open(fn):
        mm = re.match(r'SURV (\d+)|SURVX \d+ x=(\d+)', line)
        if mm:
            x = int(mm.group(1) or mm.group(2))
            v = prod(range(x, x + k)) + 1
            r = isqrt(v)
            print(f"k={k} x={x}: P_k(x)+1 {'IS' if r*r == v else 'is NOT'} a square" + (f" ({r}^2)" if r*r == v else ""))
