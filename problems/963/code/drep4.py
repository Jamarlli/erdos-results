"""drep4.py -- independent check of F(4) <= 7 by the D-representation method.

Claim checked: no set O of 8 positive odd integers has d(O) <= 4.
(Run with argument 3 as a positive control: 7 odd integers with d <= 4 do exist.)

Reduction (elementary): F(3) = 4 < 8, so d(O) = 4.  Fix a maximum dissociated
D = {b1,..,b4} in O.  For x in O \\ D, D u {x} is dependent and the relation uses x
with coefficient +-1, so x = v.b with v in {-1,0,1}^4; x odd forces |supp v| odd,
and |supp v| = 1 would give x = +-b_i.  So |supp v| = 3.  Signs of elements are
irrelevant for d, so we work with vector classes up to sign and b any odd integer
vector (flipping b_i = flipping coordinate i of every vector; this is the
hyperoctahedral symmetry used to reduce the configurations).
O has d <= 4 iff every 5-subset carries a relation; odd elements => even support;
support 2 means two elements equal up to sign (excluded), so support exactly 4.
A quadruple with vectors V_1..V_4 is dependent at b iff some sign pattern eps gives
w = sum eps_t V_t with w.b = 0 (w = 0: dependent for every b).

For each choice of support-3 classes we search the flats F (subspaces of b-space,
kept as a Z-basis of F cap Z^4) obtained by imposing w.b = 0 for chosen w,
branching on an uncovered 5-subset.  A flat is rejected if it lies inside a 'bad'
hyperplane (D dependent: eps.b = 0 for eps in {-1,0,1}^4 \\ 0; a value zero; two
values equal up to sign).  A leaf flat whose lattice contains an all-odd vector
gives a genuine odd configuration (a generic odd point avoids the finitely many
bad hyperplanes not containing F).  Every such leaf is printed.
"""
from itertools import combinations, product, permutations
from math import gcd
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ordsearch import int_kernel_basis, has_all_odd_vector

DIM = 4


def prim(w):
    g = 0
    for x in w:
        g = gcd(g, abs(x))
    if g == 0:
        return tuple(w)
    w = [x // g for x in w]
    for x in w:
        if x != 0:
            if x < 0:
                w = [-y for y in w]
            break
    return tuple(w)


def classes3():
    out = []
    for T in combinations(range(DIM), 3):
        for s in product((1, -1), repeat=2):
            v = [0] * DIM
            v[T[0]] = 1; v[T[1]] = s[0]; v[T[2]] = s[1]
            out.append(tuple(v))
    return out


def bad_vectors(V):
    bad = set()
    for eps in product((-1, 0, 1), repeat=DIM):
        if any(eps):
            bad.add(prim(eps))
    for v in V:
        bad.add(prim(v))
    for a, b in combinations(V, 2):
        bad.add(prim([x - y for x, y in zip(a, b)]))
        bad.add(prim([x + y for x, y in zip(a, b)]))
    bad.discard(tuple([0] * DIM))
    return list(bad)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def in_span(w, Fb):
    """w lies in the span of the imposed equations  <=>  w is orthogonal to F."""
    return all(dot(w, f) == 0 for f in Fb)


def restrict(Fb, w):
    """Z-basis of F cap w^perp cap Z^4, given a Z-basis Fb of F cap Z^4."""
    row = [[dot(w, f) for f in Fb]]
    kb = int_kernel_basis(row, len(Fb))
    return [tuple(sum(c * f[i] for c, f in zip(coef, Fb)) for i in range(DIM)) for coef in kb]


def analyse(V):
    n = len(V)
    qinfo = {}
    for Q in combinations(range(n), 4):
        formal = False
        ws = set()
        for s in product((1, -1), repeat=3):
            eps = s + (1,)
            w = [sum(e * V[q][i] for e, q in zip(eps, Q)) for i in range(DIM)]
            if not any(w):
                formal = True
            else:
                ws.add(prim(w))
        qinfo[Q] = (formal, tuple(ws))
    fives = [F for F in combinations(range(n), 5)
             if not any(qinfo[Q][0] for Q in combinations(F, 4))]
    fq = {F: [w for Q in combinations(F, 4) for w in qinfo[Q][1]] for F in fives}
    bad = bad_vectors(V)
    found = []
    seen = set()

    def rec(Fb):
        key = tuple(sorted(Fb))
        if key in seen:
            return
        seen.add(key)
        for bv in bad:
            if in_span(bv, Fb):
                return
        best = None
        for F in fives:
            ws = fq[F]
            if any(in_span(w, Fb) for w in ws):
                continue
            if len(Fb) <= 1:
                return  # an uncovered 5-set but b already determined
            opts = set(ws)
            if best is None or len(opts) < len(best[1]):
                best = (F, opts)
        if best is None:
            if has_all_odd_vector([list(f) for f in Fb], DIM):
                found.append(Fb)
            return
        for w in sorted(best[1]):
            rec(restrict(Fb, w))

    rec([tuple(1 if i == j else 0 for j in range(DIM)) for i in range(DIM)])
    return found


def act(p, sg, v):
    w = [0] * len(v)
    for i in range(len(v)):
        w[p[i]] = sg[i] * v[i]
    return prim(w)


def main():
    extra = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    C = classes3()
    G = [(p, sg) for p in permutations(range(DIM)) for sg in product((1, -1), repeat=DIM)]
    D = [tuple(1 if i == j else 0 for j in range(DIM)) for i in range(DIM)]
    total = canon = hits = 0
    for choice in combinations(C, extra):
        total += 1
        key = tuple(sorted(choice))
        if any(tuple(sorted(act(p, sg, v) for v in choice)) < key for p, sg in G):
            continue
        canon += 1
        f = analyse(D + list(choice))
        if f:
            hits += 1
            print("CONFIG", choice, "odd-realizable leaf flats:", len(f))
            for Fb in f[:3]:
                print("   flat basis", Fb)
            sys.stdout.flush()
    print("extra=%d configurations %d canonical %d with odd-realizable leaf: %d" % (extra, total, canon, hits))


if __name__ == "__main__":
    main()
