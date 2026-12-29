"""Driver: for each group with order in [nmin,nmax], run caysearch for degree d, line-diameter t.
Usage: python drive.py BIN TMPDIR d t nmin nmax secs_per_group [filter]
"""
import sys, os, subprocess, random
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import groups as G

binp, tmp, d, t, nmin, nmax, secs = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7])
filt = sys.argv[8] if len(sys.argv) > 8 else None
os.makedirs(tmp, exist_ok=True)
base = G.gen_all(nmin, nmax)
smalls = {'': None, 'xZ2': G.cyc(2), 'xZ3': G.cyc(3), 'xZ2Z2': G.direct(G.cyc(2), G.cyc(2))}
jobs = []
for n, name, spec in base:
    for sname, S in smalls.items():
        m = 1 if S is None else len(S)
        if nmin <= n * m <= nmax and (n * m) % 2 == 0:
            if spec[0] == 'meta' and sname and spec[1] * spec[2] < 4:
                continue
            jobs.append((n * m, name + sname, spec, S))
if filt:
    jobs = [j for j in jobs if filt in j[1]]
random.seed(1)
jobs.sort(key=lambda j: -j[0])
print('jobs', len(jobs), flush=True)
cache = {}
for nn, name, spec, S in jobs:
    T = G.build(spec)
    if S is not None:
        T = G.direct(T, S)
    path = os.path.join(tmp, 'g.grp')
    with open(path, 'wb') as f:
        np.array([len(T)], dtype=np.int32).tofile(f)
        T.astype(np.int32).tofile(f)
    out = subprocess.run([binp, path, str(d), str(t), str(secs), str(random.randrange(1 << 30))], capture_output=True, text=True).stdout
    best = [l for l in out.split('\n') if l.startswith('BEST')]
    fnd = [l for l in out.split('\n') if l.startswith('FOUND')]
    print(nn, name, best[0] if best else out.strip(), *fnd, flush=True)
    os.remove(path)
