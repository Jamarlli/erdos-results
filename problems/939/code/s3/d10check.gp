\\ Examine rational candidates b0 of the degree-10 eliminations (d10exact.gp): the curve E_b0, its
\\ Mordell-Weil group, and whether the configuration is genuine (common zeros in c1, c2).
\\ usage: gprun.py d10check.gp -e 'chk12(-2)' / 'chkii(3, 1)'

L; c2; c1; c; b;

read("../../data/s3/d10_pencil1.txt"); BP1 = B; EP1 = E;

read("../../data/s3/d10_pencil2.txt"); BP2 = B; EP2 = E;

curve(b0) = my(E = ellinit([1 - b0, -b0, -b0, 0, 0]), Em = ellminimalmodel(E)); print("  E_b0: j = ", E.j, "  minimal model ", Em[1..5], "  conductor ", ellglobalred(Em)[1], "  torsion ", elltors(Em)[1..2], "  rank bounds (ellrank) ", ellrank(Em)[1..2], "  analytic rank ", ellanalyticrank(Em)[1]);

\\ type (1,4,2,3) at b = b0: all 2x2 minors of [B_1(c1) | B_2(c2)]
c1info(ms, U, p) = my(g2 = 0, r1); if(poldegree(p, c1) != 1, print("   (irrational c1, degree ", poldegree(p, c1), ")"); return(0)); r1 = -polcoef(p, 0, c1)/polcoef(p, 1, c1); for(k = 1, #ms, g2 = gcd(g2, subst(ms[k], c1, r1))); print("   c1 = ", r1, ":  common c2-factor ", factor(g2), "   B1(c1) = ", subst(U, c1, r1));

chk12(b0) = my(U = subst(subst(BP1, b, b0), c, c1), V = subst(subst(BP2, b, b0), c, c2), ms = List(), g1 = 0, f); print("b0 = ", b0); curve(b0); forsubset([4, 2], S, listput(ms, U[S[1]]*V[S[2]] - U[S[2]]*V[S[1]])); ms = Vec(ms); for(i = 1, #ms, for(j = i+1, #ms, my(r = polresultant(ms[i], ms[j], c2)); if(r != 0, g1 = gcd(g1, r)))); print("  c1 candidates: ", if(g1 == 0, "ALL", factor(g1))); if(g1 == 0 || poldegree(g1, c1) == 0, return(0)); f = factor(g1); for(i = 1, #f[,1], c1info(ms, U, f[i,1]));

\\ type (0,0,k,-k) at b = b0: catalecticant minors of the even part, common roots in c
cat(a) = my(A = vector(6, j, a[j] / binomial(5, j-1))); matrix(3, 4, i, j, A[i+j-1]);

chkii(b0, k) = my(Ev = subst(if(k == 1, EP1, EP2), b, b0), M = cat(Ev), g = 0); print("b0 = ", b0, "  pencil ", k); curve(b0); forsubset([4, 3], S, g = gcd(g, matdet(matrix(3, 3, i, j, M[i, S[j]])))); print("  common c-roots of the minors: ", factor(g));

\\ type (1,4,2,3), sub-case removed in d10exact.gp: both 4th coordinates zero, c1 = (3b-4)/5, c2 = (b-3)/5
sub12() = my(U = subst(BP1, c, (3*b-4)/5), V = subst(BP2, c, (b-3)/5), g = 0); print("sub-case B1_4 = B2_4 = 0: U = ", U, "  V = ", V); forsubset([3, 2], S, g = gcd(g, numerator(U[S[1]]*V[S[2]] - U[S[2]]*V[S[1]]))); print("  gcd of the 2x2 minors in b: ", factor(g));

\\ members at infinity (c = oo: the section sigma_k itself), not seen by the affine resultants of d10exact.gp
lead(v) = my(d = 0); for(i = 1, #v, d = max(d, poldegree(v[i], c))); vector(#v, i, polcoef(v[i], d, c));

inf12() = my(B1i = lead(BP1), B2i = lead(BP2), g, V, U, E1i = lead(EP1), E2i = lead(EP2)); print("B1(oo) = ", B1i, "   B2(oo) = ", B2i); V = subst(BP2, c, c2); g = 0; forsubset([4, 2], S, g = gcd(g, numerator(B1i[S[1]]*V[S[2]] - B1i[S[2]]*V[S[1]]))); print("  c1 = oo, c2 affine: common factor of the minors (in c2, b): ", factor(g)); U = subst(BP1, c, c1); g = 0; forsubset([4, 2], S, g = gcd(g, numerator(U[S[1]]*B2i[S[2]] - U[S[2]]*B2i[S[1]]))); print("  c2 = oo, c1 affine: common factor of the minors (in c1, b): ", factor(g)); g = 0; forsubset([4, 2], S, g = gcd(g, B1i[S[1]]*B2i[S[2]] - B1i[S[2]]*B2i[S[1]])); print("  both oo (antisymmetric): ", factor(g)); print("E1(oo) = ", E1i, "   E2(oo) = ", E2i); g = 0; forsubset([6, 2], S, g = gcd(g, E1i[S[1]]*E2i[S[2]] - E1i[S[2]]*E2i[S[1]])); print("  both oo (symmetric): ", factor(g));

\\ isolated common zeros of a list of polynomials in (v, b): gcd over pairs of resultants in v
elimv(ms, v) = my(G = 0); for(i = 1, #ms, for(j = i+1, #ms, if(ms[i] != 0 && ms[j] != 0, my(r = polresultant(ms[i], ms[j], v)); if(r != 0, G = gcd(G, r))))); G;

inf12b() = my(B1i = lead(BP1), B2i = lead(BP2), V = subst(BP2, c, c2), U = subst(BP1, c, c1), ms, G); ms = List(); forsubset([4, 2], S, listput(ms, numerator(B1i[S[1]]*V[S[2]] - B1i[S[2]]*V[S[1]]))); G = elimv(Vec(ms), c2); print("  c1 = oo: b must be a root of ", factor(G)); ms = List(); forsubset([4, 2], S, listput(ms, numerator(U[S[1]]*B2i[S[2]] - U[S[2]]*B2i[S[1]]))); G = elimv(Vec(ms), c1); print("  c2 = oo: b must be a root of ", factor(G));

\\ type (0,0,k,-k) with the member at infinity f = sigma_k: catalecticant rank of the even part of sigma_k
infii(k) = my(Ei = lead(if(k == 1, EP1, EP2)), M = cat(Ei), g = 0); forsubset([4, 3], S, g = gcd(g, matdet(matrix(3, 3, i, j, M[i, S[j]])))); print("  pencil ", k, ", c = oo: even part ", Ei, "; 3x3 minors vanish for b-roots of ", factor(g));
