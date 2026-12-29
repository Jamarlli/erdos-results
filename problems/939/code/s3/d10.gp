\\ Genus-1 special curves of degree 10 for Erdos 939, r = 5 (the [-1]-symmetric dim-0 cases).
\\ E_b: y^2 + (1-b)xy - by = x^3 - bx^2 with T = (0,0) of order 5 (needed: E(Q)[5] != 0 when d = 10).
\\ Pencil C_k (k = 1..4): sections f = sigma_k * (g_k - c)^5 of O(10 O), divisor 5(Q) + 5(kT - Q),
\\ sigma_k = section of O(5O) with divisor 5(kT), g_k = (y - y(-kT))/(x - x(kT)) in L(O + kT).
\\ For h = A(x) + B(x) y in L(10 O):  odd part = B(x) w/2,  even part = A - B (a1 x + a3)/2.
\\ case (i):  B_{f1}(c1) || B_{f2}(c2)  with f1 in C_1, f2 in C_2   (3 conditions on b, c1, c2)
\\ case (ii): even part of f in C_k has Waring rank <= 2              (2 conditions on b, c)

Y = varhigher("Y");

a1 = 1 - b;

a3 = -b;

Fc = Y^2 + a1*x*Y + a3*Y - x^3 + b*x^2;

red(g) = lift(Mod(g, Fc));

T1 = [0, 0];

T2 = [b, b^2];

T3 = [b, 0];

T4 = [0, b];

TT = [T1, T2, T3, T4];

\\ sigma_1 = -x^2 + (x+1)y ; sigma_2 = A2 + B2 y ; sigma_4 = sigma_1 o iota ; sigma_3 = sigma_2 o iota
iota(g) = subst(g, Y, -Y - a1*x - a3);

sig1 = -x^2 + (x+1)*Y;

sig2 = (-2*b*x^2 + (-b^3 + 3*b^2)*x - b^3) + (x + b^2 - b)*Y;

SIG = [sig1, sig2, red(iota(sig2)), red(iota(sig1))];

\\ check divisors numerically later; build pencil section numerator and divide by (x - xk)^5
pencil(k) = my(xk = TT[k][1], ym = TT[5-k][2], h = Y - ym, N, NA, NB); N = red(SIG[k] * (h - c*(x - xk))^5); NA = polcoef(N, 0, Y); NB = polcoef(N, 1, Y); [NA / (x - xk)^5, NB / (x - xk)^5];

P1 = pencil(1);

P2 = pencil(2);

print("deg check: A1 deg_x ", poldegree(P1[1], x), "  B1 deg_x ", poldegree(P1[2], x), "  A2 ", poldegree(P2[1], x), "  B2 ", poldegree(P2[2], x));

print("is polynomial: ", type(P1[1]), " ", type(P1[2]), " ", type(P2[1]), " ", type(P2[2]));

evenpart(P) = P[1] - P[2]*(a1*x + a3)/2;

E1 = evenpart(P1);

E2 = evenpart(P2);

print("even deg: ", poldegree(E1, x), " ", poldegree(E2, x));

\\ export coefficient vectors (in x) of odd part B and even part E for pencils 1 and 2, as polynomials in b, c
writeex(fn, P) = my(B = P[2], Ev = evenpart(P)); write(fn, "B=", vector(4, i, polcoef(B, i-1, x))); write(fn, "E=", vector(6, i, polcoef(Ev, i-1, x)));

system("rm -f ../../data/s3/d10_pencil1.txt ../../data/s3/d10_pencil2.txt");

writeex("../../data/s3/d10_pencil1.txt", P1);

writeex("../../data/s3/d10_pencil2.txt", P2);


\\ numeric sanity check of the pencil construction: f(c) vanishes to order 5 at the two points of the fiber g_k = c
