"""Run a Cayley search binary (t5anneal or caysearch) on named groups.
Usage: python t5_run.py BIN TMPDIR d t secs seed NAME [NAME ...]
NAME as printed by drive.py (meta_m_k_r[xZ2|xZ3|xZ2Z2], PSL2_p, SL2_p, PGL2_p).
Prints one line per group: n NAME result.
"""
import sys, os, subprocess
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import groups as G
from t5_export import parse

binp, tmp, d, t, secs, seed = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6])
os.makedirs(tmp, exist_ok=True)
for i, name in enumerate(sys.argv[7:]):
    spec, suffix = parse(name)
    T = G.build(spec)
    small = {None: None, 'xZ2': G.cyc(2), 'xZ3': G.cyc(3), 'xZ2Z2': G.direct(G.cyc(2), G.cyc(2))}[suffix]
    if small is not None:
        T = G.direct(T, small)
    path = os.path.join(tmp, 'g%d.grp' % os.getpid())
    with open(path, 'wb') as f:
        np.array([len(T)], dtype=np.int32).tofile(f)
        T.astype(np.int32).tofile(f)
    out = subprocess.run([binp, path, d, t, secs, str(seed + i)], capture_output=True, text=True).stdout
    print(len(T), name, out.strip().replace('\n', ' | '), flush=True)
    os.remove(path)
