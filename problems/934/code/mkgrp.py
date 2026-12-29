"""Write one group table. Usage: python mkgrp.py OUT spec
spec: cyc:n | meta:m:k:r | lin:p:KIND | sq:m:k:a,b,c,d | any of these joined by 'x' (direct product)."""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import groups as G


def one(s):
    p = s.split(':')
    if p[0] == 'cyc':
        return G.cyc(int(p[1]))
    if p[0] == 'meta':
        return G.build(('meta', int(p[1]), int(p[2]), int(p[3])))
    if p[0] == 'lin':
        return G.build(('lin', int(p[1]), p[2]))
    if p[0] == 'sq':
        a, b, c, d = map(int, p[3].split(','))
        return G.build(('sq', int(p[1]), int(p[2]), ((a, b), (c, d))))
    raise ValueError(s)


T = None
for part in sys.argv[2].split('x'):
    U = one(part)
    T = U if T is None else G.direct(T, U)
with open(sys.argv[1], 'wb') as f:
    np.array([len(T)], dtype=np.int32).tofile(f)
    T.astype(np.int32).tofile(f)
print(len(T))
