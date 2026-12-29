"""Real-only search for a shape: every unknown (var points, lam, kappas) real.
A rational identity in which each var/special point is the unique root of its multiplicity
in its form has all points rational, hence real; so 'no real solution' rules out Q-forms
of that shape (computational evidence, d).

usage: python real_search.py FW d starts seed "<forms literal>"
"""
import sys, ast
import numpy as np
from scipy.optimize import least_squares
from orbi_search import Shape, analyse

fw, d, starts, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
forms = ast.literal_eval(sys.argv[5])
sh = Shape(fw, d, forms)
rng = np.random.default_rng(seed)

def fun(x):
    r, _ = sh.res_jac(x.astype(complex))
    return r.real

def jac(x):
    _, J = sh.res_jac(x.astype(complex))
    return J.real

hits = []
for _ in range(starts):
    x0 = rng.normal(size=sh.nvar) * rng.choice([0.5, 1.5, 4.0])
    sol = least_squares(fun, x0, jac=jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                        max_nfev=400)
    w = sol.x.astype(complex)
    kap = sh.kap(w)
    scale = max(np.max(np.abs(k * sh.form(i, w))) for i, k in enumerate(kap))
    if not np.isfinite(scale) or scale == 0 or np.linalg.norm(sol.fun) / scale > 1e-10:
        continue
    info = analyse(sh, w)
    if info['kmin'] < 1e-4 or info['dmin'] < 1e-4 or info['s3'] < 1e-6:
        continue
    hits.append(info)
print(f"{fw} d={d} {forms}: {len(hits)} real nondegenerate hits in {starts} starts")
for h in hits[:5]:
    print('   w', np.round(h['w'].real, 10))
