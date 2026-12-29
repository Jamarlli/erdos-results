import sys, time
from symcurves import *
t0 = time.time()
dimmin = int(sys.argv[1]); d0, d1 = int(sys.argv[2]), int(sys.argv[3])
groups = sys.argv[4].split(',')
for G in groups:
    for d in range(d0, d1 + 1):
        setup, shl = shape_list(G, d, dimmin, maxfree=5)
        print('== %s d=%d : %d shapes with dim >= %d  (t=%.0fs)' % (G, d, len(shl), dimmin, time.time()-t0), flush=True)
        for sh in shl:
            print('   ', describe(setup, sh), flush=True)
