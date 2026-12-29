\\ Genus-1 special curves for Erdos 939, r = 5: elliptic curves with a rational N-torsion point P
\\ (Kubert families, Tate normal form E(b,c): y^2 + (1-c)xy - by = x^3 - bx^2, P = (0,0)),
\\ sections of O(dO) whose divisor is supported on <P> with all multiplicities >= 5.
\\ A 4-term relation among such sections (rank exactly 3) = a map E -> {x1+x2+x3=x4} without
\\ orbifold points.  For each family we compute, for every 4-subset of sections, the gcd of the
\\ 4x4 minors (a polynomial in the family parameter t) and report its factors.

Y = varhigher("Y");

fam(N) = if(N==5, [t, t], N==6, [t+t^2, t], N==7, [t^3-t^2, t^2-t], N==8, [(2*t-1)*(t-1), (2*t-1)*(t-1)/t], N==9, my(c=t^2*(t-1)); [c*(t^2-t+1), c], N==10, my(d=t^2/(t-(t-1)^2), c=t*d-t); [c*d, c], N==12, my(m=(3*t-3*t^2-1)/(t-1), f=m/(1-t), d=m+t, c=f*(d-1)); [c*d, c], error("no family"));

acoef(N) = my(bc = fam(N), b = bc[1], c = bc[2]); [1-c, -b, -b];

eadd(A, P1, P2) = my(a1=A[1], a2=A[2], a3=A[3], l, nu, x3, y3); if(#P1==1, return(P2)); if(#P2==1, return(P1)); if(P1[1]==P2[1], if(P1[2] + P2[2] + a1*P2[1] + a3 == 0, return([0])); l = (3*P1[1]^2 + 2*a2*P1[1] - a1*P1[2]) / (2*P1[2] + a1*P1[1] + a3), l = (P2[2]-P1[2])/(P2[1]-P1[1])); nu = P1[2] - l*P1[1]; x3 = l^2 + a1*l - a2 - P1[1] - P2[1]; y3 = -(l + a1)*x3 - nu - a3; [x3, y3];

Dop(A, g) = my(a1=A[1], a2=A[2], a3=A[3], Fc = Y^2 + a1*x*Y + a3*Y - x^3 - a2*x^2); lift(Mod(deriv(g,x)*(2*Y + a1*x + a3) + deriv(g,Y)*(3*x^2 + 2*a2*x - a1*Y), Fc));

lbasis(d) = my(v=List()); for(i=0, d\2, listput(v, x^i)); for(i=0, (d-3)\2, listput(v, x^i*Y)); Vec(v);

polord(g) = if(poldegree(g, Y) == 1, 2*poldegree(polcoef(g,1,Y), x) + 3, 2*poldegree(g, x));

section(A, pts, d, dv) = my(B = lbasis(d), rows = List(), M, K, G, Q, k, m); for(j=1, #dv, k = dv[j][1]; m = dv[j][2]; if(k == 0, for(l=1, #B, if(polord(B[l]) > d - m, listput(rows, vector(#B, i, i==l)))), Q = pts[k]; G = B; for(i=0, m-1, listput(rows, vector(#B, l, substvec(G[l], [x, Y], [Q[1], Q[2]]))); G = vector(#B, l, Dop(A, G[l]))))); M = matrix(#rows, #B, i, j, rows[i][j]); K = matker(M); if(#K != 1, return(0)); K[,1]~;

\\ divisors of degree d supported on Z/N with multiplicities >= 5 and sum k m = 0 mod N
DIVRES = List();

divsrec(N, start, left, cur) = if(left == 0, if(sum(i=1,#cur, cur[i][1]*cur[i][2]) % N == 0, listput(DIVRES, cur)), for(k = start, N-1, for(m = 5, left, if(left - m == 0 || left - m >= 5, divsrec(N, k+1, left - m, concat(cur, [[k, m]]))))));

divs(N, d) = DIVRES = List(); divsrec(N, 0, d, []); Vec(DIVRES);

torspts(N, A) = my(P = [0, 0], v = vector(N-1)); v[1] = P; for(k=2, N-1, v[k] = eadd(A, v[k-1], P)); v;

numpol(r) = numerator(r);

\\ gcd of all 4x4 minors of the d x 4 matrix (columns = sections), as polynomial in t
mingcd(M) = my(n = matsize(M)[1], g = 0, S); forsubset([n, 4], S, my(s = Vec(S)); my(dt = matdet(matrix(4, 4, i, j, M[s[i], j]))); if(dt != 0, g = gcd(g, numerator(dt)); if(poldegree(g, t) <= 0, return(1)))); g;

discpol(N) = my(A = acoef(N), a1=A[1], a2=A[2], a3=A[3], b2 = a1^2 + 4*a2, b4 = a1*a3, b6 = a3^2, b8 = a1^2*0 + 4*a2*0 - a1*a3*0 + a2*a3^2 - 0); my(D = -b2^2*b8 - 8*b4^3 - 27*b6^2 + 9*b2*b4*b6); numerator(D)*denominator(D);

stripdisc(g, N) = my(D = discpol(N), h); if(g == 0, return(0)); h = g; while(poldegree(gcd(h, D), t) > 0, h = h / gcd(h, D)); h;

run(N, d) = my(A = acoef(N), pts = torspts(N, A), D = divs(N, d), secs = List(), sd = List(), nr = 0); for(i=1, #D, my(s = section(A, pts, d, D[i])); if(s != 0, listput(secs, s); listput(sd, D[i]))); print("N=", N, " d=", d, ": ", #secs, " sections"); forsubset([#secs, 4], S, my(s = Vec(S)); my(M = matrix(d, 4, i, j, secs[s[j]][i])); my(g = stripdisc(mingcd(M), N)); if(g == 0 || poldegree(g, t) > 0, nr++; print("  ", vector(4, j, sd[s[j]]), "  gcd: ", factor(g)))); print("  candidates: ", nr);
