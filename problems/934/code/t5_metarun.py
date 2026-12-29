"""Fast driver: build the table of Z_m x|_r Z_k with numpy and run a Cayley search binary.
Element (a, b) has index a*k + b; (a, b)(c, d) = (a + r^b c mod m, b + d mod k).
Usage: python t5_metarun.py BIN TMPDIR d t secs seed NAME [NAME ...]   (NAME = meta_m_k_r)
"""
import sys, os, subprocess
import numpy as np

binp, tmp, d, t, secs, seed = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6])
os.makedirs(tmp, exist_ok=True)
for i, name in enumerate(sys.argv[7:]):
    _, m, k, r = name.split('_')
    m, k, r = int(m), int(k), int(r)
    n = m * k
    a = np.repeat(np.arange(m), k)
    b = np.tile(np.arange(k), m)
    rb = np.array([pow(r, int(x), m) for x in range(k)], dtype=np.int64)[b]
    A = (a[:, None] + rb[:, None] * a[None, :]) % m
    B = (b[:, None] + b[None, :]) % k
    T = (A * k + B).astype(np.int32)
    path = os.path.join(tmp, 'g%d.grp' % os.getpid())
    with open(path, 'wb') as f:
        np.array([n], dtype=np.int32).tofile(f)
        T.tofile(f)
    del A, B, T
    out = subprocess.run([binp, path, d, t, secs, str(seed + i)], capture_output=True, text=True).stdout
    print(n, name, out.strip().replace('\n', ' | '), flush=True)
    os.remove(path)
