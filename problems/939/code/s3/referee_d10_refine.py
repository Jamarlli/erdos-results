"""Refine the candidates of referee_d10.py: for given p, type and b values, decide EXACTLY whether
(c1, c2) over F_p-bar exist (c1 != c2 for one pencil), including members at infinity.
Polynomials come from referee_d10.pencil_vectors (own construction); PARI (cypari2) is used only
for polynomial algebra over finite fields (resultant, factor, gcd over F_p[z]/h via ffgen).
usage: referee_d10_refine.py p type b1 b2 ...     (type in kk1 kk2 12)
"""
import sys
import cypari2
from referee_d10 import curve, points, pencil_vectors

pari = cypari2.Pari()

def polstr(coeffs, var):
    return "(" + "+".join("(%d)*%s^%d" % (c, var, i) for i, c in enumerate(coeffs)) + ")"

def check(p, typ, b):
    A = curve(b, p)
    pts = points(A, p)
    E1, B1 = pencil_vectors(A, b, 1, pts, p)
    E2, B2 = pencil_vectors(A, b, 2, pts, p)
    if typ == "kk1":
        V1, V2, same = B1, B1, True
    elif typ == "kk2":
        V1, V2, same = B2, B2, True
    elif typ == "12":
        V1, V2, same = B1, B2, False
    else:
        raise ValueError
    pari("p=%d" % p)
    pari("U=[%s]*Mod(1,p)" % ",".join(polstr(v, "c1") for v in V1))
    pari("V=[%s]*Mod(1,p)" % ",".join(polstr(v, "c2") for v in V2))
    pari("Ui=[%s]*Mod(1,p)" % ",".join(str(v[5]) for v in V1))   # member at infinity of pencil 1
    pari("Vi=[%s]*Mod(1,p)" % ",".join(str(v[5]) for v in V2))
    pari("ms=List(); forsubset([4,2],S, my(m=U[S[1]]*V[S[2]]-U[S[2]]*V[S[1]]); %s listput(ms,m)); ms=Vec(ms)"
         % ("m=m/(c1-c2);" if same else ""))
    out = []
    # affine part
    g = pari("g=0; for(i=1,#ms, for(j=i+1,#ms, my(r=polresultant(ms[i],ms[j],c2)); if(r!=0, g=gcd(g,r)))); g")
    if str(g) == "0":
        out.append("affine: resultants identically zero (positive-dimensional?)")
    else:
        sols = pari("""sols=List(); fa=factor(g); for(k=1,#fa[,1], my(h=fa[k,1]); if(poldegree(h,c1)>0,
          my(a=ffgen(h,'a), G=0); for(i=1,#ms, my(q=substpol(lift(ms[i]),c1,0)); G=gcd(G, subst(lift(ms[i]),c1,a)));
          if(G==0 || poldegree(G,c2)>0, listput(sols, [h, G])))); Vec(sols)""")
        for s in sols:
            out.append("affine solution: c1 root of %s, c2 root of %s" % (s[0], s[1]))
    # c2 = oo : U(c1) || Vi
    gi = pari("gi=0; forsubset([4,2],S, gi=gcd(gi, U[S[1]]*Vi[S[2]]-U[S[2]]*Vi[S[1]])); gi")
    if str(gi) == "0" or int(pari("poldegree(gi,c1)")) > 0:
        out.append("c2=oo solution: c1 root of %s" % gi)
    if not same:
        gj = pari("gj=0; forsubset([4,2],S, gj=gcd(gj, Ui[S[1]]*V[S[2]]-Ui[S[2]]*V[S[1]])); gj")
        if str(gj) == "0" or int(pari("poldegree(gj,c2)")) > 0:
            out.append("c1=oo solution: c2 root of %s" % gj)
        bo = pari("bo=0; forsubset([4,2],S, bo=gcd(bo, Ui[S[1]]*Vi[S[2]]-Ui[S[2]]*Vi[S[1]])); bo")
        if str(bo) == "0":
            out.append("both oo: parallel")
    return out

def main():
    p = int(sys.argv[1]); typ = sys.argv[2]
    for b in map(int, sys.argv[3:]):
        r = check(p, typ, b)
        print("REFINE", typ, p, b, "GENUINE" if r else "none", r)
        sys.stdout.flush()

if __name__ == "__main__":
    main()
