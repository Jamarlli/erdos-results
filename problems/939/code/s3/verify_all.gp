\\ Independent re-run of the whole d <= 9 classification (section J/K of NOTES.md), generic in t.
\\ Differences with torsgen.gp: group law = PARI's ellinit/elladd over Q(t) (not our eadd);
\\ sections = Miller functions (products of lines, powered), not the derivation/linear algebra;
\\ the coordinates are read off the normal form A(x) + B(x) Y.  Only the Kubert/Tate family
\\ parametrisations are shared with torsgen.gp.
\\ usage: gprun.py verify_all.gp -e 'vrun("6", 6)'

Y = varhigher("Y");

tate(b, c) = [1-c, -b, -b];

fam(name) = if(name == "4", [tate(t, 0), [1, 4]], name == "5", [tate(t, t), [1, 5]], name == "6", [tate(t + t^2, t), [1, 6]], name == "7", [tate(t^3-t^2, t^2-t), [1, 7]], name == "8", [tate((2*t-1)*(t-1), (2*t-1)*(t-1)/t), [1, 8]], name == "9", my(c9 = t^2*(t-1)); [tate(c9*(t^2-t+1), c9), [1, 9]], name == "2x4", [tate(t^2 - 1/16, 0), [2, 4]], name == "2x6", my(c = (10 - 2*t)/(t^2 - 9)); [tate(c + c^2, c), [2, 6]], name == "2x8", my(u = 2*(t+4)/(8-t^2), bb = (2*u-1)*(u-1)); [tate(bb, bb/u), [2, 8]], error("no family"));

\\ functions on E as [A, B] = A(x) + B(x) Y, with Y^2 = -(a1 x + a3) Y + g(x)
fmul(E, F, G) = my(g = x^3 + E.a2*x^2 + E.a4*x + E.a6, h = E.a1*x + E.a3); [F[1]*G[1] + F[2]*G[2]*g, F[1]*G[2] + F[2]*G[1] - F[2]*G[2]*h];

fpow(E, F, k) = my(R = [1, 0]); for(i = 1, k, R = fmul(E, R, F)); R;

\\ line through R and P (tangent if R = P), as [A, B]
fline(E, R, P) = my(l, den); if(R == P, den = 2*R[2] + E.a1*R[1] + E.a3; if(den == 0, return([x - R[1], 0])); l = (3*R[1]^2 + 2*E.a2*R[1] + E.a4 - E.a1*R[2]) / den, if(R[1] == P[1], return([x - R[1], 0])); l = (P[2] - R[2]) / (P[1] - R[1])); [-R[2] - l*(x - R[1]), 1];

\\ Miller function with divisor n(P) - n(O), n = exact order of P
miller(E, P, n) = my(f = [1, 0], R = P, S); for(k = 1, n-1, S = elladd(E, R, P); f = fmul(E, f, fline(E, R, P)); if(S != [0], f = f / (x - S[1])); R = S); if(R != [0], error("order")); f;

order(E, P) = my(R = P, k = 1); while(R != [0], R = elladd(E, R, P); k++; if(k > 20, error("order > 20"))); k;

\\ coordinates in the basis 1, x, .., x^(d\2), Y, xY, .., x^((d-3)\2) Y
coords(F, d) = my(A = F[1], B = F[2]); if(type(A) == "t_RFRAC" || type(B) == "t_RFRAC", error("not a polynomial in x")); if(poldegree(A, x) > d\2 || (B != 0 && poldegree(B, x) > (d-3)\2), error("pole order too big")); concat(vector(d\2 + 1, i, polcoef(A, i-1, x)), vector((d-3)\2 + 1, i, polcoef(B, i-1, x)));

primv(v) = my(D = 1, g = 0); for(i = 1, #v, D = lcm(D, denominator(v[i]))); v = v*D; for(i = 1, #v, g = gcd(g, v[i])); v / g;

\\ the group: i Q + j P, Q a rational 2-torsion point outside <P> when n1 = 2
grp(E, st) = my(n1 = st[1], n2 = st[2], P = [0, 0], pts = List(), lab = List(), Q = 0); if(n1 == 2, my(f = factor(elldivpol(E, 2)), xm = ellmul(E, P, n2/2)[1]); for(i = 1, #f[,1], if(poldegree(f[i,1], x) == 1, my(r = -polcoef(f[i,1], 0, x) / polcoef(f[i,1], 1, x)); if(r != xm, Q = [r, -(E.a1*r + E.a3)/2]; break))); if(Q == 0, error("no Q"))); for(i = 0, n1-1, for(j = 0, n2-1, my(R = ellmul(E, P, j)); if(i == 1, R = elladd(E, R, Q)); listput(pts, R); listput(lab, [i, j]))); [Vec(pts), Vec(lab)];

vrun(name, d) = my(F = fam(name), E = ellinit(concat(F[1], [0, 0])), G = grp(E, F[2]), pts = G[1], lab = G[2], cols = List(), cl = List(), bad, nr = 0); bad = numerator(E.disc) * denominator(E.disc) * t; for(i = 1, 3, bad *= denominator(F[1][i])); for(k = 1, #pts, my(R = pts[k]); if(ellmul(E, R, d) != [0], next); my(f = if(R == [0], [1, 0], my(n = order(E, R)); fpow(E, miller(E, R, n), d/n))); listput(cols, primv(coords(f, d))); listput(cl, lab[k])); print("family ", name, " d=", d, ": ", #cols, " sections (Miller)"); forsubset([#cols - 1, 3], S, my(s = concat([1], vector(3, j, S[j] + 1)), M = matrix(d, 4, i, j, cols[s[j]][i]), g = 0); forsubset([d, 4], T, my(dt = matdet(matrix(4, 4, a, b, M[T[a], b]))); if(dt != 0, g = gcd(g, numerator(dt)); if(poldegree(g, t) <= 0, break))); if(g != 0, while(poldegree(gcd(g, bad), t) > 0, g = g / gcd(g, bad))); if(g == 0 || poldegree(g, t) > 0, nr++; print("  ", vector(4, j, cl[s[j]]), "  gcd: ", if(g == 0, "IDENTICALLY DEPENDENT", factor(g))))); print("  candidates: ", nr);
