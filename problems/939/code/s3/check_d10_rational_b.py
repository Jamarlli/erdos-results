"""Rational parameters b met in the degree-10 analysis (NOTES section L).

For each b, the Tate normal form E_b: y^2 + (1-b)xy - by = x^3 - bx^2 (T = (0,0) of order 5):
minimal model, conductor, torsion, L(E,1), analytic rank and PARI's ellrank bounds.
Also checks that the cubic 2c^3 - 10c^2 + 10c - 5 (the values of c at b = 3) is irreducible.
usage: python check_d10_rational_b.py
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(200 * 10**6, silent=True)

for b in ['3', '-1/3', '-2', '1/2']:
    E = pari(f'ellinit([1-({b}), -({b}), -({b}), 0, 0])')
    Em = pari.ellminimalmodel(E)
    N = pari.ellglobalred(Em)[0]
    tors = pari.elltors(Em)
    L1 = pari(f'lfun(lfuncreate(ellminimalmodel(ellinit([1-({b}), -({b}), -({b}), 0, 0]))), 1)')
    ar = pari.ellanalyticrank(Em)[0]
    rk = pari.ellrank(Em)[:2]
    print(f'b = {b}: minimal model {list(Em[:5])}  j = {Em[12]}  conductor {N}  torsion {tors[1]}  '
          f'L(E,1) = {float(L1):.6f}  analytic rank {ar}  ellrank bounds {list(rk)}')

f = pari('2*c^3 - 10*c^2 + 10*c - 5')
print('2c^3-10c^2+10c-5 irreducible over Q:', bool(pari.polisirreducible(f)),
      ' rational roots:', pari.nfroots(None, f))
