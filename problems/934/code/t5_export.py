"""Turn a caysearch FOUND line into an explicit edge list (certificate).

Usage: python t5_export.py NAME OUTFILE s1 s2 ... sd
NAME is the group name printed by drive.py (e.g. meta_221_2_220 or meta_47_5_1xZ2);
s1..sd are the element indices printed by caysearch.  The table is rebuilt exactly as
drive.py builds it (groups.build, then direct product with Z2/Z3/Z2^2 if suffixed).
Writes "N E" and the edges {g, g*s} of Cay(G, S).  Also writes OUTFILE.group.txt with
the elements of S in the group's own coordinates.
"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import groups as G


def parse(name):
    suffix = None
    for s in ('xZ2Z2', 'xZ2', 'xZ3'):
        if name.endswith(s):
            suffix = s
            name = name[: -len(s)]
            break
    p = name.split('_')
    if p[0] == 'meta':
        spec = ('meta', int(p[1]), int(p[2]), int(p[3]))
    elif p[0] in ('PSL2', 'SL2', 'PGL2'):
        spec = ('lin', int(p[1]), p[0][:-1])
    else:
        raise ValueError('unsupported ' + name)
    return spec, suffix


def main():
    name, out = sys.argv[1], sys.argv[2]
    S = [int(x) for x in sys.argv[3:]]
    spec, suffix = parse(name)
    T = G.build(spec)
    small = {None: None, 'xZ2': G.cyc(2), 'xZ3': G.cyc(3), 'xZ2Z2': G.direct(G.cyc(2), G.cyc(2))}[suffix]
    if small is not None:
        T = G.direct(T, small)
    n = len(T)
    edges = set()
    for g in range(n):
        for s in S:
            h = int(T[g, s])
            if h != g:
                edges.add((min(g, h), max(g, h)))
    edges = sorted(edges)
    with open(out, 'w') as f:
        f.write('%d %d\n' % (n, len(edges)))
        for u, v in edges:
            f.write('%d %d\n' % (u, v))
    # describe S in coordinates (meta: (a, b) means x^a y^b in Z_m x|_r Z_k)
    m2 = 1 if small is None else len(small)
    with open(out + '.group.txt', 'w') as f:
        f.write('group %s, order %d, spec %s, direct factor %s\n' % (name, n, spec, suffix))
        if spec[0] == 'meta':
            _, m, k, r = spec
            f.write('base group: pairs (a,b), a in Z_%d, b in Z_%d, (a,b)(c,d) = (a + %d^b c mod %d, b + d mod %d)\n' % (m, k, r, m, k))
            for s in S:
                base, z = divmod(s, m2)
                a, b = divmod(base, k)
                f.write('generator index %d = base (a=%d, b=%d), extra factor %d\n' % (s, a, b, z))
    print(n, len(edges))


if __name__ == '__main__':
    main()
