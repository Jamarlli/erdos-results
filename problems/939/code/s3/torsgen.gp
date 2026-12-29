\\ General version of torsfam.gp for torsion groups Z/n1 x Z/n2 (Kubert families incl. Z/2 x Z/2m).
\\ Points are labelled by [i, j] meaning i*Q + j*P (Q of order n1, P = (0,0) of order n2).
\\ Sections of O(dO) with divisor sum m_k (pt_k), m_k >= 5, sum m_k * label_k = 0 in the group.

Y = varhigher("Y");

\\ families: return [a1, a2, a3] in Q(t) (Tate normal form a4 = a6 = 0) and torsion structure
tate(b, c) = [1-c, -b, -b];

fam2(name) = if(name == "4", [tate(t, 0), [1, 4]], name == "5", [tate(t, t), [1, 5]], name == "7", [tate(t^3-t^2, t^2-t), [1, 7]], name == "9", my(c9=t^2*(t-1)); [tate(c9*(t^2-t+1), c9), [1, 9]], name == "2x4", [tate(t^2 - 1/16, 0), [2, 4]], name == "2x6", my(c = (10 - 2*t)/(t^2 - 9)); [tate(c + c^2, c), [2, 6]], name == "6", [tate(t + t^2, t), [1, 6]], name == "8", [tate((2*t-1)*(t-1), (2*t-1)*(t-1)/t), [1, 8]], name == "2x8", my(u = 2*(t+4)/(8-t^2), bb = (2*u-1)*(u-1)); [tate(bb, bb/u), [2, 8]], error("no family"));

eadd(A, P1, P2) = my(a1=A[1], a2=A[2], a3=A[3], l, nu, x3, y3); if(#P1==1, return(P2)); if(#P2==1, return(P1)); if(P1[1]==P2[1], if(P1[2] + P2[2] + a1*P2[1] + a3 == 0, return([0])); l = (3*P1[1]^2 + 2*a2*P1[1] - a1*P1[2]) / (2*P1[2] + a1*P1[1] + a3), l = (P2[2]-P1[2])/(P2[1]-P1[1])); nu = P1[2] - l*P1[1]; x3 = l^2 + a1*l - a2 - P1[1] - P2[1]; y3 = -(l + a1)*x3 - nu - a3; [x3, y3];

Dop(A, g) = my(a1=A[1], a2=A[2], a3=A[3], Fc = Y^2 + a1*x*Y + a3*Y - x^3 - a2*x^2); lift(Mod(deriv(g,x)*(2*Y + a1*x + a3) + deriv(g,Y)*(3*x^2 + 2*a2*x - a1*Y), Fc));

lbasis(d) = my(v=List()); for(i=0, d\2, listput(v, x^i)); for(i=0, (d-3)\2, listput(v, x^i*Y)); Vec(v);

polord(g) = if(poldegree(g, Y) == 1, 2*poldegree(polcoef(g,1,Y), x) + 3, 2*poldegree(g, x));

\\ 2-torsion points other than those in <P>: roots of 4x^3 + b2 x^2 + 2 b4 x + b6 over Q(t)
twotors(A) = my(a1=A[1], a2=A[2], a3=A[3], b2 = a1^2 + 4*a2, b4 = a1*a3, b6 = a3^2, f, fa, res = List()); f = 4*x^3 + b2*x^2 + 2*b4*x + b6; fa = factor(f); for(i=1, #fa[,1], if(poldegree(fa[i,1], x) == 1, my(r = -polcoef(fa[i,1],0,x)/polcoef(fa[i,1],1,x)); listput(res, [r, -(a1*r + a3)/2]))); Vec(res);

\\ all points i*Q + j*P ; Q = a 2-torsion point not in <P> (for n1 = 2)
allpts(A, st) = my(n1 = st[1], n2 = st[2], P = [0,0], mP = vector(n2), Q, lab = List(), pts = List()); mP[1] = [0]; for(j=2, n2, mP[j] = eadd(A, mP[j-1], P)); if(n1 == 2, my(tt = twotors(A), Pm = mP[n2/2 + 1]); Q = 0; for(i=1, #tt, if(tt[i][1] != Pm[1], Q = tt[i]; break)); if(Q == 0, error("no extra 2-torsion"))); for(i=0, n1-1, for(j=0, n2-1, my(pt = if(i == 0, mP[j+1], eadd(A, Q, mP[j+1]))); listput(lab, [i, j]); listput(pts, pt))); [Vec(lab), Vec(pts)];

section(A, pts, d, dv) = my(B = lbasis(d), rows = List(), M, K, G, Q, k, m); for(j=1, #dv, k = dv[j][1]; m = dv[j][2]; if(#pts[k] == 1, for(l=1, #B, if(polord(B[l]) > d - m, listput(rows, vector(#B, i, i==l)))), Q = pts[k]; G = B; for(i=0, m-1, listput(rows, vector(#B, l, substvec(G[l], [x, Y], [Q[1], Q[2]]))); G = vector(#B, l, Dop(A, G[l]))))); M = matrix(#rows, #B, i, j, rows[i][j]); K = matker(M); if(#K != 1, return(0)); K[,1]~;

DIVRES = List();

\\ divisors: list of [index, mult]; condition sum mult*label = 0 mod (n1, n2)
divsrec(lab, st, start, left, cur) = if(left == 0, my(s1 = sum(i=1,#cur, lab[cur[i][1]][1]*cur[i][2]), s2 = sum(i=1,#cur, lab[cur[i][1]][2]*cur[i][2])); if(s1 % st[1] == 0 && s2 % st[2] == 0, listput(DIVRES, cur)), for(k = start, #lab, for(m = 5, left, if(left - m == 0 || left - m >= 5, divsrec(lab, st, k+1, left - m, concat(cur, [[k, m]]))))));

divs(lab, st, d) = DIVRES = List(); divsrec(lab, st, 1, d, []); Vec(DIVRES);

discA(A) = my(a1=A[1], a2=A[2], a3=A[3], b2 = a1^2 + 4*a2, b4 = a1*a3, b6 = a3^2, b8 = a2*a3^2, D); D = -b2^2*b8 - 8*b4^3 - 27*b6^2 + 9*b2*b4*b6; numerator(D)*denominator(D);

stripd(g, D) = my(h); if(g == 0, return(0)); h = g; while(poldegree(gcd(h, D), t) > 0, h = h / gcd(h, D)); h;

mingcd(M) = my(n = matsize(M)[1], g = 0, S); forsubset([n, 4], S, my(s = Vec(S)); my(dt = matdet(matrix(4, 4, i, j, M[s[i], j]))); if(dt != 0, g = gcd(g, numerator(dt)); if(poldegree(g, t) <= 0, return(1)))); g;

\\ also exclude parameter values where the family degenerates (denominators of a-invariants)
dens(A) = my(D = 1); for(i=1,3, D = D*denominator(A[i])); D;

normv(v) = my(D = 1); for(i=1, #v, D = lcm(D, denominator(v[i]))); v = v*D; my(g = 0); for(i=1, #v, g = gcd(g, v[i])); v/g;

\\ only 4-subsets whose divisors' supports contain O are needed when all divisors are single points
\\ (translation by a rational torsion point preserves the problem); flag fullscan = 1 to scan all.
runf(name, d, fullscan = 0) = my(F = fam2(name), A = F[1], st = F[2], LP = allpts(A, st), lab = LP[1], pts = LP[2], DV = divs(lab, st, d), secs = List(), sd = List(), hasO = List(), nr = 0, Dd = discA(A)*dens(A)*t); for(i=1, #DV, my(s = section(A, pts, d, DV[i])); if(s != 0, listput(secs, normv(s)); listput(sd, vector(#DV[i], j, [lab[DV[i][j][1]], DV[i][j][2]])); listput(hasO, sum(j=1, #DV[i], lab[DV[i][j][1]] == [0,0])))); print("family ", name, " d=", d, ": ", #secs, " sections"); forsubset([#secs, 4], S, my(s = Vec(S)); if(!fullscan && sum(j=1,4, hasO[s[j]]) == 0, next); my(M = matrix(d, 4, i, j, secs[s[j]][i])); my(g = stripd(mingcd(M), Dd)); if(g == 0 || poldegree(g, t) > 0, nr++; print("  ", vector(4, j, sd[s[j]]), "  gcd: ", if(g == 0, "IDENTICALLY DEPENDENT", factor(g))))); print("  candidates: ", nr);
