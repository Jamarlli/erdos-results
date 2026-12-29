\\ Elliptic curves with a rational 5-torsion point: 4-term relations among the sections f_k of O(5O)
\\ with divisor 5(kP).  E_b: y^2 + (1-b)xy - by = x^3 - bx^2, P=(0,0), 2P=(b,b^2), 3P=(b,0), 4P=(0,b).
\\ f1 = y^2 (y - b x)/(x-b)^2  (div 5P - 5O),  f2 = (x-b)(y-bx)^2/y  (div 5(2P) - 5O).
\\ Reduce to A(x) + B(x) y; the odd part is B(x) w / 2.  Condition: B1 || B2.

Y = varhigher("Y");

Fc = Y^2 + (1-b)*x*Y - b*Y - x^3 + b*x^2;

red(g) = my(h = lift(Mod(g, Fc))); h;

\\ f1 * (x-b)^2 = y^2 (y - b x)
g1 = red(Y^2*(Y - b*x));

A1 = polcoef(g1, 0, Y) / (x-b)^2; B1 = polcoef(g1, 1, Y) / (x-b)^2;

print("A1 = ", factor(A1)); print("B1 = ", factor(B1));

\\ f2 * y = (x-b)(y-bx)^2 : need to divide by y in the function field: multiply by conj
\\ y * ybar = norm, where ybar = -y - (1-b)x + b ; y*ybar = -(x^3 - b x^2)
g2n = red((x-b)*(Y-b*x)^2 * (-Y - (1-b)*x + b));

nrm = -(x^3 - b*x^2);

A2 = polcoef(g2n, 0, Y) / nrm; B2 = polcoef(g2n, 1, Y) / nrm;

print("A2 = ", factor(A2)); print("B2 = ", factor(B2));

cond = polcoef(B1,0,x)*polcoef(B2,1,x) - polcoef(B1,1,x)*polcoef(B2,0,x);

print("cond = ", factor(cond));

\\ even-part condition (codim 2): e1 = A1 - B1*(a1 x + a3)/2 type; just print A's

print("raw A1 = ", A1); print("raw B1 = ", B1); print("raw A2 = ", A2); print("raw B2 = ", B2);

\\ check vanishing order at P=(0,0) via local expansion: y as series in x
ys = 0; for(i=1,8, ys = ys - subst(subst(Fc,Y,ys),x,x)/subst(deriv(Fc,Y),Y,ys) + O(x^7)); print("y(x) near P: ", ys);

print("f1 near P: ", subst(A1,x,x) + subst(B1,x,x)*ys + O(x^7));
