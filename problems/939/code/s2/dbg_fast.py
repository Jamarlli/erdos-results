import numpy as np
from fastsolve import *
line = "    C2 d=6 act0 dim=0 D=3 orb=2.00  |H|=1:g3,g3 | |H|=1:g6"
G, d, ai, dim, D, combo = parse(line)
C = Compiled(G, d, ai, combo)
print('nfree', C.nfree, 'nz', C.nz, 'nx', C.nx, 'cyc', C.cyc)
for t in C.plan: print([(k, (dd if k=='fixed' else (dd[0], np.round(dd[1],3).tolist())), e) for k, dd, e in t])
rng = np.random.default_rng(0)
x = rng.normal(size=C.nx)
J = C.jac(x); f0 = C.fun(x)
Jfd = np.zeros_like(J)
for i in range(C.nx):
    h = 1e-7; xp = x.copy(); xp[i] += h
    Jfd[:, i] = (C.fun(xp) - f0) / h
print('jac err', np.max(np.abs(J - Jfd)), np.max(np.abs(J)))
# known solution from slow solver: zs = [1, -0.055728, -0.236068]
import itertools
best = None
for s in range(200):
    x0 = rng.normal(size=C.nx)
    sol = least_squares(C.fun, x0, jac=C.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=200*C.nx)
    z = C.zs(sol.x); k = C.kap(sol.x)
    A, _ = C.forms(z)
    scale = max(np.max(np.abs(ki * a)) for ki, a in zip(k, A))
    r = np.linalg.norm(sol.fun) / scale
    if best is None or r < best[0]: best = (r, z, k)
print('best rel residual', best[0], np.round(best[1], 6))
