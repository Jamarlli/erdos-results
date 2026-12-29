\\ The two rational special curves of degree <= 9 (section K) have rank 0; here we map ALL their
\\ rational points to the plane x1 + x2 + x3 + x4 = 0 and look at the primitive integer vectors.
\\ (Points that are zeros of a coordinate give a zero coordinate; the others are listed and factored.)
\\ Reuses the Miller construction of verify_g1.gp.  usage: gprun.py extrapts.gp

Y = varhigher("Y");

nf(E, g) = my(F = Y^2 + E.a1*x*Y + E.a3*Y - (x^3 + E.a2*x^2 + E.a4*x + E.a6), num = numerator(g), den = denominator(g), nb, cj); num = lift(Mod(num, F)); den = lift(Mod(den, F)); cj = subst(den, Y, -Y - E.a1*x - E.a3); nb = lift(Mod(num*cj, F)); [polcoef(nb, 0, Y), polcoef(nb, 1, Y)] / lift(Mod(den*cj, F));

ell(E, P, Q) = my(l); if(P == Q, l = (3*P[1]^2 + 2*E.a2*P[1] + E.a4 - E.a1*P[2]) / (2*P[2] + E.a1*P[1] + E.a3), if(P[1] == Q[1], return(x - P[1]), l = (Q[2]-P[2])/(Q[1]-P[1]))); Y - P[2] - l*(x - P[1]);

vert(E, R) = if(R == [0], 1, x - R[1]);

miller(E, P, n) = my(f = 1, R = P); for(k = 1, n-1, my(S = elladd(E, R, P)); f = f * ell(E, R, P) / vert(E, S); R = S); f;

\\ value of the section g in L(dO) at R (at O: coefficient of the pole-order-d monomial)
val(E, g, R, d) = my(v = nf(E, g), A = v[1], B = v[2]); if(R == [0], if(d % 2 == 0, polcoef(A, d/2, x), polcoef(B, (d-3)/2, x)), subst(A, x, R[1]) + subst(B, x, R[1]) * R[2]);

prim(v) = my(D = 1, g = 0); for(i = 1, #v, D = lcm(D, denominator(v[i]))); v = v*D; for(i = 1, #v, g = gcd(g, v[i])); v / g;

full5(n) = if(n == 0, "zero", my(f = factor(abs(n))[,2]); if(#f == 0 || vecmin(f) >= 5, "5-full", "not 5-full"));

show(E, fs, K, d, pts) = for(k = 1, #pts, my(R = pts[k], v = prim(vector(4, i, simplify(K[i] * val(E, fs[i], R, d))))); print("  R = ", R, ":  vector ", v, "  sum ", vecsum(v)); print("      ", vector(4, i, if(v[i] == 0, 0, factor(abs(v[i])))), "  ", vector(4, i, full5(v[i]))));

E6 = ellinit([5/4, 3/16, 3/16, 0, 0]); P6 = [0, 0]; M6 = vector(6, k, ellmul(E6, P6, k-1));

print("30a1 model, E(Q) = Z/6 = {kP}; configuration 6(P),6(2P),6(4P),6(5P), relation [-1,8,-8,1]:"); show(E6, [miller(E6, M6[2], 6), miller(E6, M6[3], 3)^2, miller(E6, M6[5], 3)^2, miller(E6, M6[6], 6)], [-1, 8, -8, 1], 6, M6);

print("configuration 6(O),6(P),6(3P),6(4P), relation [-9,512,-4608,4096]:"); show(E6, [1, miller(E6, M6[2], 6), (x - M6[4][1])^3, miller(E6, M6[5], 3)^2], [-9, 512, -4608, 4096], 6, M6);

E8 = ellinit([1, 1/2, 1/2, 0, 0]); P8 = [0, 0]; M8 = vector(4, k, ellmul(E8, P8, k-1));

print("conductor-56 model, E(Q) = Z/4; configuration 8(O),8(P),8(2P),8(3P), relation [-1,8,-16,8]:"); show(E8, [1, miller(E8, M8[2], 4)^2, (x - M8[3][1])^4, miller(E8, M8[4], 4)^2], [-1, 8, -16, 8], 8, M8);
