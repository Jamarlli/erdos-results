\\ Independent check of the rational genus-1 configurations found by torsfam/torsgen (d = 6, 8)
\\ and of the golden one (d = 5): sections built by Miller's algorithm (products of lines),
\\ not by the invariant-derivation linear algebra used in the scan.
\\ For each curve: the 4 sections, their exact linear relation, nondegeneracy (rank 3, all
\\ coefficients nonzero), and the Mordell-Weil group.

Y = varhigher("Y");

\\ normal form A(x) + B(x) Y of a rational function in x, Y on y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6
nf(E, g) = my(F = Y^2 + E.a1*x*Y + E.a3*Y - (x^3 + E.a2*x^2 + E.a4*x + E.a6), num = numerator(g), den = denominator(g), nb, cj); num = lift(Mod(num, F)); den = lift(Mod(den, F)); cj = subst(den, Y, -Y - E.a1*x - E.a3); nb = lift(Mod(num*cj, F)); [polcoef(nb, 0, Y), polcoef(nb, 1, Y)] / lift(Mod(den*cj, F));

\\ line through P, Q (or tangent), as function; vertical line at R
ell(E, P, Q) = my(l); if(P == Q, l = (3*P[1]^2 + 2*E.a2*P[1] + E.a4 - E.a1*P[2]) / (2*P[2] + E.a1*P[1] + E.a3), if(P[1] == Q[1], return(x - P[1]), l = (Q[2]-P[2])/(Q[1]-P[1]))); Y - P[2] - l*(x - P[1]);

vert(E, R) = if(R == [0], 1, x - R[1]);

\\ Miller: f with divisor n(P) - n(O) when nP = O
miller(E, P, n) = my(f = 1, R = P); for(k = 1, n-1, my(S = elladd(E, R, P)); f = f * ell(E, R, P) / vert(E, S); R = S); if(R != [0], error("nP != O")); f;

\\ express g (in L(dO)) in basis 1,x,..,x^{d/2}, Y, xY, ...
coords(E, g, d) = my(v = nf(E, g), A = v[1], B = v[2]); if(type(A) == "t_RFRAC" || type(B) == "t_RFRAC", error("not in L(dO)")); concat(vector(d\2 + 1, i, polcoef(A, i-1, x)), vector((d-3)\2 + 1, i, polcoef(B, i-1, x)));

report(E, fs, d, names) = my(M = matrix(d, #fs, i, j, coords(E, fs[j], d)[i]), K = matker(M)); print("  rank of the 4 sections: ", matrank(M), "   relation(s): ", K~); if(#K == 1, print("  all coefficients nonzero: ", vecmin(abs(K[,1])) > 0); my(chk = nf(E, sum(j=1, #fs, K[j,1]*fs[j]))); print("  identity check (should be [0,0]): ", chk));

\\ ---- d = 6 : Z/6 family at t = -1/4  (minimal model 30a1 = [1,0,1,1,2])
E6 = ellinit([5/4, 3/16, 3/16, 0, 0]);

print("E6: j = ", E6.j, "  torsion ", elltors(E6)[1..2], "  rank bounds ", ellrank(ellminimalmodel(E6))[1..2]);

P6 = [0, 0]; Q2 = elladd(E6, P6, P6); Q4 = elladd(E6, Q2, Q2); Q5 = elladd(E6, Q4, P6);

fs6 = [miller(E6, P6, 6), miller(E6, Q2, 3)^2, miller(E6, Q4, 3)^2, miller(E6, Q5, 6)];

print("d=6 sections with divisors 6(P), 6(2P), 6(4P), 6(5P):"); report(E6, fs6, 6);

Q3 = elladd(E6, Q2, P6);

fs6b = [1, miller(E6, P6, 6), (x - Q3[1])^3, miller(E6, Q4, 3)^2];

print("d=6 sections with divisors 6(O), 6(P), 6(3P), 6(4P):"); report(E6, fs6b, 6);

\\ ---- d = 8 : Z/4 family at b = -1/2  (minimal model [0,0,0,1,2], conductor 56)
E8 = ellinit([1, 1/2, 1/2, 0, 0]);

print("E8: j = ", E8.j, "  torsion ", elltors(E8)[1..2], "  rank bounds ", ellrank(ellminimalmodel(E8))[1..2], "  conductor ", ellglobalred(ellminimalmodel(E8))[1]);

P8 = [0, 0]; R2 = elladd(E8, P8, P8); R3 = elladd(E8, R2, P8);

fs8 = [1, miller(E8, P8, 4)^2, (x - R2[1])^4, miller(E8, R3, 4)^2];

print("d=8 sections with divisors 8(O), 8(P), 8(2P), 8(3P):"); report(E8, fs8, 8);

\\ ---- negative control: Z/4 family at b = -1/3 (not special): expect rank 4, no relation
E8n = ellinit([1, 1/3, 1/3, 0, 0]); P8n = [0, 0]; R2n = elladd(E8n, P8n, P8n); R3n = elladd(E8n, R2n, P8n);

print("negative control b = -1/3:"); report(E8n, [1, miller(E8n, P8n, 4)^2, (x - R2n[1])^4, miller(E8n, R3n, 4)^2], 8);

\\ ---- d = 5 golden: over Q(sqrt5) the 5 sections span 3 dims (check with b = (1+sqrt5)/2 numerically)
E5 = ellinit([1 - (1+sqrt(5))/2, -(1+sqrt(5))/2, -(1+sqrt(5))/2, 0, 0]);

print("golden curve j = ", E5.j, "  (algdep: ", algdep(E5.j, 2), ")");
