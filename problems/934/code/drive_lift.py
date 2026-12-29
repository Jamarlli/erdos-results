"""Driver for liftsearch. Usage:
python drive_lift.py BIN TMPDIR k d t mmin mmax secs maxsemi [filter]
Runs liftsearch for every generated group of order m in [mmin, mmax] (groups.py families, no products)."""
import sys, os, subprocess, random
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import groups as G

binp, tmp = sys.argv[1], sys.argv[2]
k, d, t, mmin, mmax = map(int, sys.argv[3:8])
secs = float(sys.argv[8]); maxsemi = sys.argv[9]
filt = sys.argv[10] if len(sys.argv) > 10 else None
os.makedirs(tmp, exist_ok=True)
jobs = [(n, name, spec) for n, name, spec in G.gen_all(mmin, mmax) if mmin <= n <= mmax]
extra = []
for n, name, spec in G.gen_all(2, mmax // 2):
    if spec[0] != 'meta' and mmin <= 2 * n <= mmax:
        extra.append((2 * n, name + 'xZ2', spec))
jobs += extra
if filt:
    jobs = [j for j in jobs if filt in j[1]]
jobs.sort(key=lambda j: -j[0])
print('jobs', len(jobs), flush=True)
random.seed(7)
for n, name, spec in jobs:
    T = G.build(spec)
    if name.endswith('xZ2'):
        T = G.direct(T, G.cyc(2))
    path = os.path.join(tmp, 'g%d.grp' % os.getpid())
    with open(path, 'wb') as f:
        np.array([len(T)], dtype=np.int32).tofile(f)
        T.astype(np.int32).tofile(f)
    out = subprocess.run([binp, path, str(k), str(d), str(t), str(secs), str(random.randrange(1 << 30)), maxsemi],
                         capture_output=True, text=True).stdout
    best = [l for l in out.split('\n') if l.startswith('BEST')]
    fnd = [l for l in out.split('\n') if l.startswith('FOUND')]
    print(n * k, name, best[0] if best else out.strip(), *fnd, flush=True)
    os.remove(path)
