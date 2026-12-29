\\ Exact elimination for the [-1]-symmetric degree-10 genus-1 configurations (NOTES section L).
\\ Input: data/s3/d10_pencil{1,2}.txt written by d10.gp: for f(c) = sigma_k (g_k - c)^5 in pencil C_k
\\ (k = 1, 2) on E_b: y^2 + (1-b)xy - by = x^3 - bx^2, B = odd-part coefficients (x^0..x^3) and
\\ E = even-part coefficients (x^0..x^5), polynomials in b, c.
\\ Types (pencils of the four divisors):
\\   (ii) (0,0,k,-k): even part of f(c) is a binary quintic of Waring rank 2;
\\   (kk) (k,-k,k,-k): B_k(c1) || B_k(c2), c1 != c2  <=>  the pencil ker M_k(b) (M_k: binary quintics
\\        -> odd parts, B_k(c) = M_k (X - cY)^5) contains a quintic of catalecticant rank <= 2;
\\   (12) (1,4,2,3): B_1(c1) || B_2(c2)   (done by resultants, see run12).
\\ For each type: an elimination polynomial in b (gcd of resultants), factored; rational roots
\\ are then examined.  usage: gprun.py d10exact.gp -e 'runii(1)' / 'runkk(1)' / 'run12()'

L; c2; c1; c; b;

read("../../data/s3/d10_pencil1.txt"); BP1 = B; EP1 = E;

read("../../data/s3/d10_pencil2.txt"); BP2 = B; EP2 = E;

DISC = b * (b^2 - 11*b - 1);

\\ catalecticant 3x4 of the binary quintic sum_j a_j X^j Y^(5-j)
cat(a) = my(A = vector(6, j, a[j] / binomial(5, j-1))); matrix(3, 4, i, j, A[i+j-1]);

minors3(M) = my(v = List()); forsubset([4, 3], S, listput(v, matdet(matrix(3, 3, i, j, M[i, S[j]])))); Vec(v);

strip(g) = my(h = g); if(h == 0, return(0)); while(poldegree(gcd(h, DISC), b) > 0, h = h / gcd(h, DISC)); h;

\\ gcd of resultants (w.r.t. variable v) of all pairs of the list
elim(ms, v) = my(G = 0, n = #ms); for(i = 1, n, for(j = i+1, n, if(ms[i] != 0 && ms[j] != 0, my(r = polresultant(ms[i], ms[j], v)); if(r != 0, G = gcd(G, r))))); G;

showf(G) = if(G == 0, print("    IDENTICALLY ZERO"), my(f = factor(strip(G))); for(i = 1, #f[,1], my(p = f[i,1]); if(poldegree(p, b) > 0, print("    factor deg ", poldegree(p, b), " (mult ", f[i,2], "): ", if(poldegree(p, b) <= 4, p, "..."), "   real roots: ", polsturm(p)))));

pnorm(v) = my(D = 1, g = 0); for(i = 1, #v, D = lcm(D, denominator(v[i]))); v = v*D; for(i = 1, #v, g = gcd(g, v[i])); v / g;

\\ (ii): even part of f(c) in pencil k has catalecticant rank <= 2
runii(k) = my(Ev = if(k == 1, EP1, EP2), ms, G); ms = minors3(cat(Ev)); print("type (0,0,", k, ",-", k, "): minors c-degrees ", vector(#ms, i, poldegree(ms[i], c)), "  b-degrees ", vector(#ms, i, poldegree(ms[i], b))); G = elim(ms, c); print("  elimination polynomial in b (gcd of resultants), degree ", poldegree(G, b), ", factors off the discriminant:"); showf(G); G;

\\ matrix M_k: column j (j = 0..5) = image of X^j Y^(5-j);  B_k(c) = sum_e c^e V_e, V_{5-j} = binom(5,j) (-1)^(5-j) N_j
mk(k) = my(Bv = if(k == 1, BP1, BP2)); matrix(4, 6, i, j, polcoef(Bv[i], 6 - j, c) * (-1)^(6-j) / binomial(5, j-1));

runkk(k) = my(M = mk(k), K, K1, K2, ms, G, g4 = 0); forsubset([6, 4], S, g4 = gcd(g4, numerator(matdet(matrix(4, 4, i, j, M[i, S[j]]))))); print("type (", k, ",-", k, ",", k, ",-", k, "): rank drop of M_k at b-roots of ", factor(g4)); K = matker(M); if(#K != 2, error("kernel dim")); K1 = pnorm(K[,1]~); K2 = pnorm(K[,2]~); ms = minors3(cat(L*K1 + K2)); ms = vector(#ms, i, numerator(ms[i])); G = elim(ms, L); print("  elimination polynomial (pencil part L != oo), degree ", poldegree(G, b), ":"); showf(G); my(m0 = minors3(cat(K1)), g0 = 0); for(i = 1, #m0, g0 = gcd(g0, numerator(m0[i]))); print("  point L = oo (K1 alone) gives b-roots of: ", if(g0 == 0, 0, factor(strip(g0)))); G;

\\ (12): B_1(c1) = lam B_2(c2); using the linear 4th coordinates (3b - 5c1 - 4, b - 5c2 - 3)
run12() = my(U = subst(BP1, c, c1), V = subst(BP2, c, c2), m, Ra, Rb, l1 = 3*b - 5*c1 - 4, G); m = vector(3, i, U[i]*V[4] - U[4]*V[i]); Ra = polresultant(m[3], m[1], c2); Rb = polresultant(m[3], m[2], c2); while(Ra != 0 && poldegree(gcd(Ra, l1), c1) > 0, Ra = Ra / gcd(Ra, l1)); while(Rb != 0 && poldegree(gcd(Rb, l1), c1) > 0, Rb = Rb / gcd(Rb, l1)); my(g = gcd(Ra, Rb)); print("type (1,4,2,3): deg_c1 Ra, Rb = ", poldegree(Ra, c1), ", ", poldegree(Rb, c1), "  common factor deg_c1 ", poldegree(g, c1)); if(poldegree(g, c1) > 0, Ra = Ra / g; Rb = Rb / g); G = polresultant(Ra, Rb, c1); print("  elimination polynomial degree ", poldegree(G, b)); showf(G); [G, g];

\\ check that the polynomial kernel basis K1(b), K2(b) of M_k stays independent for every b (else a jump hides solutions)
kbasis(k) = my(M = mk(k), K = matker(M), K1 = pnorm(K[,1]~), K2 = pnorm(K[,2]~), g = 0); forsubset([6, 2], S, g = gcd(g, K1[S[1]]*K2[S[2]] - K1[S[2]]*K2[S[1]])); print("pencil ", k, ": gcd of 2x2 minors of [K1 K2] = ", factor(g));

\\ symmetric relations (eps = +1) for two swapped pairs: even parts parallel.  The x^5 coefficient of
\\ every even part is 1, so parallel <=> equal:  E_k1(c1) = E_k2(c2) (5 equations, 3 unknowns b, c1, c2).
\\ Necessary condition from the x^4, x^3, x^2 coefficients, then the rational candidates are tested on all.
runsym(k1, k2) = my(U = subst(if(k1 == 1, EP1, EP2), c, c1), V = subst(if(k2 == 1, EP1, EP2), c, c2), d = vector(5, i, U[i] - V[i]), Ra, Rb, G); if(U[6] != 1 || V[6] != 1, error("x^5 coefficient")); if(k1 == k2, d = vector(5, i, simplify(d[i] / (c1 - c2)))); Ra = polresultant(d[5], d[4], c2); Rb = polresultant(d[5], d[3], c2); my(g = gcd(Ra, Rb)); if(poldegree(g, c1) > 0, print("  common factor in c1: ", factor(g)); Ra = Ra/g; Rb = Rb/g); G = polresultant(Ra, Rb, c1); print("symmetric relation, pencils (", k1, ",", k2, "): elimination polynomial degree ", poldegree(G, b)); showf(G); G;

\\ full test at a rational b0: common zeros (c1, c2) of all five equations
symat(k1, k2, b0) = my(U = subst(subst(if(k1 == 1, EP1, EP2), b, b0), c, c1), V = subst(subst(if(k2 == 1, EP1, EP2), b, b0), c, c2), d = vector(5, i, U[i] - V[i]), g1 = 0); if(k1 == k2, d = vector(5, i, simplify(d[i] / (c1 - c2)))); for(i = 1, 5, for(j = i+1, 5, my(r = polresultant(d[i], d[j], c2)); if(r != 0, g1 = gcd(g1, r)))); print("  b0 = ", b0, ": c1 with a common c2: ", if(g1 == 0, "ALL", factor(g1)));

\\ roots of the low-degree factors (to compare with the random-start Newton solutions of d10solve.py)
roots_small(G, maxd) = my(f = factor(strip(G))); for(i = 1, #f[,1], my(p = f[i,1]); if(poldegree(p, b) > 0 && poldegree(p, b) <= maxd, print("  ", p, "  roots: ", polroots(p))));
