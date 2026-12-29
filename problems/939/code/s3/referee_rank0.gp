\\ Referee check for claim 2 (the two rational genus-1 special curves of degree <= 9).
\\ (1) identify the curves, conductor, torsion, and L(E,1) != 0 (analytic rank 0 => rank 0, Kolyvagin);
\\ (2) build the plane image from own Miller functions, its implicit sextic/octic, and list ALL rational
\\     singular points of the image (rational points of the image curve not coming from E(Q)).
\\ usage: gprun.py referee_rank0.gp

Y = varhigher("Y");

info(E) = my(M = ellminimalmodel(E)); print("  minimal model ", M[1..5], "  conductor ", ellglobalred(M)[1], "  torsion ", elltors(M)[1..2], "  L(E,1) = ", lfun(M, 1), "  j = ", M.j);

E6 = ellinit([5/4, 3/16, 3/16, 0, 0]);

E8 = ellinit([1, 1/2, 1/2, 0, 0]);

print("Z/6 family t=-1/4:"); info(E6); print("  30a1 for comparison:"); info(ellinit([1,0,1,1,2]));

print("Z/4 family b=-1/2:"); info(E8); print("  [0,0,0,1,2] for comparison:"); info(ellinit([0,0,0,1,2]));

red(E, g) = my(F = Y^2 + E.a1*x*Y + E.a3*Y - (x^3 + E.a2*x^2 + E.a4*x + E.a6)); lift(Mod(g, F));

lin(E, P, Q) = my(l); if(P == Q, l = (3*P[1]^2 + 2*E.a2*P[1] + E.a4 - E.a1*P[2]) / (2*P[2] + E.a1*P[1] + E.a3), if(P[1] == Q[1], return(x - P[1]), l = (Q[2]-P[2])/(Q[1]-P[1]))); Y - P[2] - l*(x - P[1]);

\\ f with divisor n(P) - n(O): product of lines over product of verticals; returned as rational function
mil(E, P, n) = my(f = 1, R = P); for(k = 1, n-1, my(S = elladd(E, R, P)); f = f * lin(E, R, P); if(S != [0], f = f / (x - S[1])); R = S); f;

\\ express rational function g in L(dO) as polynomial A(x) + B(x) Y (multiply by conjugate of denominator)
nf(E, g) = my(F = Y^2 + E.a1*x*Y + E.a3*Y - (x^3 + E.a2*x^2 + E.a4*x + E.a6), num = lift(Mod(numerator(g), F)), den = lift(Mod(denominator(g), F)), cj = subst(den, Y, -Y - E.a1*x - E.a3)); lift(Mod(num*cj, F)) / lift(Mod(den*cj, F));

\\ implicit equation of degree d of the image of (s1 : s2 : s3)
impl(E, s, d) = my(mons = List(), vals = List(), M, K); forvec(e = vector(3, i, [0, d]), if(vecsum(e) == d, listput(mons, e); listput(vals, red(E, s[1]^e[1] * s[2]^e[2] * s[3]^e[3])))); my(D = 0); for(i = 1, #vals, D = max(D, poldegree(polcoef(vals[i], 0, Y), x)); D = max(D, poldegree(polcoef(vals[i], 1, Y), x))); M = matrix(2*(D+1), #vals, r, c, if(r <= D+1, polcoef(polcoef(vals[c], 0, Y), r-1, x), polcoef(polcoef(vals[c], 1, Y), r-D-2, x))); K = matker(M); print("  kernel dimension of degree-", d, " forms: ", #K); sum(i = 1, #mons, K[i, 1] * 'X1^mons[i][1] * 'X2^mons[i][2] * 'X3^mons[i][3]);

\\ rational singular points of the plane curve F(X1, X2, X3) = 0
sing(F) = my(G = subst(F, 'X3, 1), gx = deriv(G, 'X1), gy = deriv(G, 'X2), out = List(), r, fr, H, fh, F1, F2, F3);
r = polresultant(gx, gy, 'X2); fr = factor(r);
for(i = 1, #fr[,1], my(h = fr[i,1]); if(poldegree(h, 'X1) == 1, my(a = -polcoef(h, 0, 'X1)/polcoef(h, 1, 'X1), gg, fg); gg = gcd(gcd(subst(G, 'X1, a), subst(gx, 'X1, a)), subst(gy, 'X1, a)); fg = factor(gg); for(j = 1, #fg[,1], if(poldegree(fg[j,1], 'X2) == 1, listput(out, [a, -polcoef(fg[j,1], 0, 'X2)/polcoef(fg[j,1], 1, 'X2), 1])))));
F1 = deriv(F, 'X1); F2 = deriv(F, 'X2); F3 = deriv(F, 'X3);
H = subst(subst(F, 'X3, 0), 'X2, 1); fh = factor(H);
for(i = 1, #fh[,1], if(poldegree(fh[i,1], 'X1) == 1, my(a = -polcoef(fh[i,1], 0, 'X1)/polcoef(fh[i,1], 1, 'X1), pt = [a, 1, 0]); if(substvec(F1, ['X1,'X2,'X3], pt) == 0 && substvec(F2, ['X1,'X2,'X3], pt) == 0 && substvec(F3, ['X1,'X2,'X3], pt) == 0, listput(out, pt))));
my(pt = [1, 0, 0]); if(substvec(F, ['X1,'X2,'X3], pt) == 0 && substvec(F1, ['X1,'X2,'X3], pt) == 0 && substvec(F2, ['X1,'X2,'X3], pt) == 0 && substvec(F3, ['X1,'X2,'X3], pt) == 0, listput(out, pt));
Vec(out);

\\ the fourth coordinate from the relation k1 s1 + k2 s2 + k3 s3 + k4 s4 = 0
show(E, s, k, d) = my(F = impl(E, [k[1]*s[1], k[2]*s[2], k[3]*s[3]], d), S = sing(F)); print("  rational singular points (X1:X2:X3), X4 = -(X1+X2+X3): ", S); for(i = 1, #S, my(v = S[i], w = concat(v, -vecsum(v)), D = 1, g = 0); for(j = 1, 4, D = lcm(D, denominator(w[j]))); w = w*D; for(j = 1, 4, g = gcd(g, w[j])); w = w/g; print("    primitive vector ", w, "  factored ", vector(4, j, if(w[j] == 0, 0, factor(abs(w[j]))))));

P = [0, 0];

M6 = vector(6, k, ellmul(E6, P, k-1));

s6 = [nf(E6, mil(E6, M6[2], 6)), nf(E6, mil(E6, M6[3], 3)^2), nf(E6, mil(E6, M6[5], 3)^2), nf(E6, mil(E6, M6[6], 6))];

print("30a1 configuration 6(P),6(2P),6(4P),6(5P):"); K6 =  matker(matrix(6, 4, i, j, my(v = s6[j]); if(i <= 4, polcoef(polcoef(v, 0, Y), i-1, x), polcoef(polcoef(v, 1, Y), i-5, x)))); print("  relation ", K6~); show(E6, s6, K6[,1]~, 6);

M8 = vector(4, k, ellmul(E8, P, k-1));

s8 = [1, nf(E8, mil(E8, M8[2], 4)^2), (x - M8[3][1])^4, nf(E8, mil(E8, M8[4], 4)^2)];

print("conductor-56 configuration 8(O),8(P),8(2P),8(3P):"); K8 =  matker(matrix(8, 4, i, j, my(v = s8[j]); if(i <= 5, polcoef(polcoef(v, 0, Y), i-1, x), polcoef(polcoef(v, 1, Y), i-6, x)))); print("  relation ", K8~); show(E8, s8, K8[,1]~, 8);
