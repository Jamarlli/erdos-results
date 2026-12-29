# Erdős #939 — notes (r = 5 finiteness)

## State of the problem (own words, from the sources opened 2026-12-28)

Sources opened: FC `ErdosProblems/939.lean`; Plasma page `E0939/_index.md` and its six
claim pages; Plasma research `research/erdos_939/connections.md` and the lead
`research/leads/quintic_powerful_identity_route/_index.md`; library cards for An
(theorems 1, 2), Nitaj, Cohn, Walsh; EPAD ledger line for #939 (28 Jul 2026, PARTIAL);
our internal triage file (not published with this folder).

Update (2026-12-29, after the referee pass). The EPAD page for #939 now lists, besides its own
working report of 28 Jul 2026 (r = 4 search to max(a,b) <= 1e16, r >= 6 construction reproved),
three reader submissions: thealex9817 (25 Dec 2026, VERIFIED: census of coprime 3-powerful
triples up to 1e12); Javi Lopez (27 Dec 2026, PARTIAL: a report of OpenAI's r = 4 exclusion,
An's classification and Hong Haomiao's Lean proof that the FC statement `erdos_939` is false at
r = 4, plus an r = 5 census to 4e18 that is not new); David Balsa (27 Dec 2026, VERIFIED but not
new: r = 5 census to 1e19).  EPAD's reviews credit J. Manji-Jung (github.com/joaquimmj/erdos-939,
run dated 19 Nov 2026) with a complete r = 5 search to 1e22 that finds only the Cambie and
Kitamura sums.  So the r = 5 bound 1e16 (Cambie) quoted below is out of date.  None of these attempts looks at
curves or identities.

Question, per r >= 4: (Q1) can r-2 jointly coprime r-powerful numbers have an
r-powerful sum; (Q2) only finitely often?  "Coprime" = joint gcd 1 (FC uses
`Finset.Coprime`, distinct positive summands; 1 counts as r-powerful in FC).

* r = 4 (two summands, so pairwise coprime): OpenAI (Beal preprint, Cor. 7.3) and
  Xiru An (Dec 2026, Lean) claim no solution at all.  So Q1 = no, Q2 = yes at r = 4.
* r >= 6: binomial construction found by GPT-5.5 Pro prompted by Liam Price (forum, May 2026) (X+Y)^r = (X-Y)^r + sum_{j odd} 2C(r,j)X^{r-j}Y^j,
  X = q^r, Y = B^r, gives infinitely many.  It has ceil(r/2)+2 terms in total, which
  is <= r-1 exactly when r >= 6.
* r = 5: two sporadic examples (Cambie: 3^7 61^5 = 2^8 3^10 5^7 + 2^12 23^6 + 11^5 13^5;
  Kitamura: 3^7 13^7 = 2^5 17^6 + 7^11 + 2^5 3^6 7^8), both jointly but not pairwise
  coprime.  Cambie (forum, unverified) found nothing else with sum < 1e16 except
  possibly solutions whose summands are pairwise non-coprime.  Q2 at r = 5 is the only
  open piece; no FC statement isolates it.
* Plasma's lead: a 4-term identity A1+A2+A3 = A4 in Z[U,V] of 5-full forms
  (A1 = K^5 of a special shape, A2 a monomial, constants absorbed in V^5) transfers to
  infinitely many solutions.  Plasma proved: no 3-term coprime identity (Mason–Stothers);
  the only degree-10 identity of four 5th powers of quadratics found numerically is
  complex (Q(omega)), not real; no real identity of four 5th powers of cubics (deg 15)
  was found.  Mixed shapes and "free" factors were not searched.

Heuristic: #(5-full a,b,c <= X with 5-full sum) ~ X^{3/5} * X^{-4/5} -> finite, so an
infinite family needs algebraic structure (as Price's has for r >= 6).

## Attempts, results, dead ends (labels: a elementary-rigorous, b modulo named theorem,
## c plausible unverified, d computational only)

Note on scope: the independent referee (REVIEW.md) checked session 3 only (sections J-L).
Sessions 1 and 2 (sections A-H and the session-2 part) were not refereed; read their labels as
the first agent's own.

Files: `code/check_939.py` (exact checks, controls), `code/exact_minors.py` (exact
elimination per shape), `code/orbi_search.py` + `code/fast_search.py` (numerical search),
`code/polish.py` (60-digit polish: genuine vs spurious), `code/run_batch.sh`; outputs in `data/`.

### A. Reformulation: special curves (orbifold view)
Solutions are integral points of the plane H = {x1+x2+x3 = x4} = P^2 that are Campana
points of (P^2, D), D = (4/5)(L1+L2+L3+L4), L_i = {x_i = 0}.  K + D = O(1/5): general type.
Campana's orbifold conjecture (c) puts all but finitely many solutions on finitely many
curves, and a curve carries infinitely many only if it is *special*.  For a rational curve
given by binary forms A_1..A_4 of degree d with sum k_i A_i = 0, the induced orbifold on
P^1 has multiplicity m_p = max_i ceil(5/e_i(p)) at p (e = order of vanishing; m = 1 when
every e is 0 or >= 5), and special means chi = 2 - sum (1 - 1/m_p) >= 0 (c; Campana's
conjecture for curves, a consequence of abc by the usual Belyi argument — not checked).
Since m_p is in {1,2,3,5}, the chi >= 0 configurations are (a, enumeration):
* at most two orbifold points, any exponents: framework **F55** (substitute X = U^5,
  Y = V^5).  Price's r >= 6 family is exactly an identity of this type for exponent r.
* three points with exponents >= 3, >= 2, >= 1: **F235**.  It contains every 3-point
  spherical case (2,2,2), (2,2,3), (2,2,5), (2,3,3), (2,3,5); cover: polyhedral, and on
  the arithmetic side a generalized Fermat equation a x^2 + b y^3 + c z^5 = 0
  (infinitely many primitive solutions once there is one, Beukers/Edwards).
* Euclidean: **F333** (three points, exponents >= 2; cover = the j = 0 elliptic curve,
  arithmetic = a x^3 + b y^3 + c z^3 = 0, positive rank needed: the r = 3
  Nitaj/Cohn mechanism) and **F2222** (four points, exponents >= 3; two quadrics).
* genus-1 curves with no orbifold point at all = elliptic curves on a diagonal quintic
  surface (up to 5-isogeny).  Not treated.
Plasma's lead is the case with no orbifold point (pure fifth-power forms, d = 10, 15).
F235, F333 and F2222 do not appear in the sources opened.

### B. Degree bound: truncated SMT via the Wronskian (a)
If A_1..A_4 (degree d) span a 3-dimensional space and sum k_i A_i = 0, then
W = Wr(A_1, A_2, A_3) has degree 3d - 6, and at each point p, choosing a basis of the span
with distinct orders o1 < o2 < o3 gives ord_p W = o1 + o2 + o3 - 3
>= sum_i (e_i(p) - 2)_+ + g(p), with g(p) >= 1 if two forms vanish at p, both to order
>= 2 (g = 2 if the orders are equal).  Summing over p:
    d <= sum_i N2(A_i) - 6 - s2,   N2(A) = sum_p min(e_p(A), 2),  s2 = #{such p}.
Consequences: no orbifold points => d >= 10; F55 => d >= 6.  Shape counts after this
bound, coprimality and symmetry: F55 d = 6, 7, 8: 3, 9, 25; F235 d = 5..8: 13, 21, 90,
350; F333: 5, 3, 39, 79; F2222: d = 6: 3, d = 8: 19, none at d = 5, 7.  All expected
dimensions are <= -1, so any solution needs a symmetry "miracle".

### C. F55 in degree 6: complete classification (a, exact computer algebra included)
Three shapes survive B: {L^6, X L^5, Y L^5, X^4 Y^2}, {L^6, X L^5, Y L^5, X^3 Y^3} and
B = {X L1^5, X L2^5, Y L3^5, Y L4^5}.
* `exact_minors.py 55 6 i` (kappa eliminated through the 4x4 minors, lex Groebner basis
  over Q, every solution tested): the first two shapes have only the degenerate solution
  (all roots equal).  Shape B has degenerate components (two equal forms) and exactly one
  nondegenerate configuration: X-roots +-1, Y-roots +-1/sqrt5 (up to torus and X <-> Y).
* Conceptual proof for B: Y(k1 L1^5 + k2 L2^5) = -X(k3 L3^5 + k4 L4^5) forces both
  brackets to share a quartic G.  The roots of k1 L1^5 + k2 L2^5 are a Moebius image of
  mu5, so two mu5-configurations share 4 points.  The transition map lies in
  Stab(mu5 minus {1}) = V4 and must move 1; the two such elements are defined over
  Q(sqrt5) (`check_939.py`, exact in Q(zeta5)).
* The identity:  5 sqrt5 Y[(X+Y)^5 + (X-Y)^5] = X[(X + sqrt5 Y)^5 - (X - sqrt5 Y)^5]
  (both sides are 10 sqrt5 XY(X^4 + 10X^2Y^2 + 5Y^4)).  It works because
  C(5,1):C(5,3):C(5,5) against C(5,0):C(5,2):C(5,4) is geometric with ratio 1/5.  The
  exponent-3 analogue is rational, 9Y[(X+Y)^3 + (X-Y)^3] = X[(X+3Y)^3 - (X-3Y)^3];
  exponents 4, 6 and 7 have none (`check_939.py`).
* No rational version (a): in a rational identity of shape B each form is a multiple of a
  rational form, so its simple root and its 5-fold root are rational.  Then all 6 points
  are rational and so is every cross-ratio.  But CR(F1, F2; Y-root, X-root) has minimal
  polynomial w^2 - 5 (exact).  A conjugate pair of free points is impossible here,
  because each form contains exactly one free linear factor.
Hence F55 has no special curve over Q of degree <= 6, and over C only the sqrt5 curve
(d <= 5: none, by B).

### D. F55 in degree 7 (d)
`fast_search.py` (37 shapes, the weaker bound without g; 40 Levenberg–Marquardt starts
each, holomorphic Jacobian) found no genuine identity.  The one reported hit
{L^7, Y^2 L^5, XY L^5, X^2 L^5} is spurious: after torus rescaling, `polish.py` stalls at
relative residual 2e-11 while the roots collapse onto the free point.  Positive control:
the sqrt5 identity polishes to 1e-61.  Exact elimination of the 9 refined shapes:
`data/exact_55_d7.txt` (a section I summarising it was planned but never written; that file
is a raw log and is not part of any claim).

### H. F2222 in degree 6: a rational special curve, killed by the prime 2 (a)
Shapes surviving B: {L1^6, L2^6, q1^3, q2^3} (q_i quadratics; their 4 roots are the
special points, exponent 3, orbifold (2,2,2,2)), plus two all-monomial shapes that the
exact elimination shows empty (`data/exact_2222_d6.txt`).  For the first shape:
* Classification (hand proof): the roots of k1 L1^6 + k2 L2^6 are a regular hexagon H
  (z = L1/L2, z^6 = const); Stab(H) = D6.  k3 q1^3 + k4 q2^3 = k3 prod_j (q1 - s_j q2)
  with s_j a mu3-coset, so H splits into 3 orbits of the involution iota of the pencil
  <q1, q2>.  Hence iota is in D6 without fixed points on H: the half-turn z -> -z, or one
  of the three (conjugate) reflections z -> zeta^odd / z.  In the quotient line the 3 pairs
  give 3 points and q1, q2 must be their Hessian pair (the fixed points of the 3-cycle).
  For the half-turn the Hessian pair is the branch pair, so q1, q2 would be squares (excluded).
  For a reflection everything is determined.  Unique configuration up to PGL2(C).
* It is defined over Q:
      (X^2 - XY - Y^2)^3 + (X^2 + XY - Y^2)^3 = 2(X^6 - Y^6)
  (A^3 + B^3 = (A+B)(A^2 - AB + B^2) with A + B = 2(X^2 - Y^2), A - B = -2XY;
  special points +-phi, +-1/phi.)  Checked exactly in `check_939.py`.
  The first rational special curve we found for r = 5.  Along it, a point (u, v) gives a solution
  iff u^2 - uv - v^2 and u^2 + uv - v^2 are 2-full and 2u^6, 2v^6 are 5-full.
* Every rational model is (X, Y) -> (X, gamma Y), gamma in Q, up to the symmetries:
  the var points must be rational, and q1, q2 rational forces gamma in Q.  Clearing
  denominators returns the gamma = 1 model at a point (U, V), which must have gcd 1.  Then
  2U^6 and 2V^6 are 5-full only if U and V are both even.  An overall factor lam does
  not help: v2(lam) >= 5 makes all four values even, and v2(lam) <= 4 fails for the
  odd value q1(U, V)^3 or for 2U^6, 2V^6.  So the curve has no admissible point.
  Composing with covers (e.g. a conic parametrization making q1 o (P, Q) a square) keeps
  the form A^3 + B^3 = 2(C^6 - D^6) and the same 2-adic death.
Moral: the Euclidean frameworks contain rational curves; the obstruction can be purely
local.  So the classification must go on to higher degree, with a p-adic test of the
constants.

### E. Symmetric ansaetze (hand analysis, c; superseded where C applies)
* sigma-type Y(A + A^sigma) = cX(B - B^sigma), sigma: Y -> -Y: forces odd degree D of
  A, B.  D = 5 is shape B (only sqrt5).  D >= 7 is overdetermined by about D/10.
* V4-orbit ansatz: D = 6 gives t^4 = 5 (the same identity); D >= 10 is overdetermined.
* C3-trace with the Eisenstein free pair N = U^2 - UV + V^2, M(U,V) = (-V, U - V):
  quadratic Q gives only Plasma's octahedral identity over Q(omega).  The quartic shape
  sum_k (Q4 o M^k)^5 = c N G^6 (G an invariant cubic) is overdetermined by 1 and was not
  searched.
* Pencil-type M(F1^5 - F2^5) = M'(F3^5 - F4^5): the stabiliser of mu5 minus {1} is V4
  with only z -> 1/z rational, so no rational solution with f = 1; the psi = phi o iota
  ansatz fails for f = 2.
Pattern: every symmetric "miracle" found (octahedral over Q(omega), sqrt5 here) has one
Galois-conjugate pair of terms; the golden cross-ratio of mu5 forces sqrt5.

### F. Merging two terms of Price's quintic identity (b)
(X+Y)^5 - (X-Y)^5 = 10X^4Y + 20X^2Y^3 + 2Y^5 has one term too many for r = 5.  Every way
of merging two terms into one 5-full number leads to a generalized Fermat equation of
hyperbolic signature (e.g. x^6 + 2y^10, y^10 + 10x^4, 5x^12 + y^20 = 5-full,
10X^2Y(X^2 + 2Y^2) with X^2 + 2Y^2 5-full), so finitely many solutions per equation
type (Darmon–Granville).  Dead end.

### G. Diagnosis (what is missing)
* Unconditional finiteness at r = 5 is out of reach: it is a Campana–Mordell statement
  for a surface of general type (orbifold c1^2 = 1/25 < c2 = 11/25, so Bogomolov-type
  boundedness of curves does not even apply).
* Conditionally on Campana's conjecture, Q2 at r = 5 is decided by special curves:
  finitely many solutions <=> no special curve over Q (F55, F235, F333, F2222, or a
  genus-1 curve on the quintic surface) with infinitely many admissible points.
* The deciding computation is the classification of special curves degree by degree.
  Done here: F55 d <= 6 exactly (only sqrt5, irrational), F55 d = 7 numerically.  (The
  "section I" announced here was never written; the other `data/exact_*` and `data/orbi_*`
  files are raw logs, not claims.)

---------------------------------------------------------------------------------------------
# Session 2 (2026-12-28, later): symmetric special curves

## State of the problem, in my own words (sources re-opened this session)
Opened: FC `939.lean` (the r = 5 finiteness question has no FC statement; `erdos_939` asks
nonemptiness for every r >= 4, which the pending r = 4 nonexistence claims of OpenAI Cor. 7.3 and
An would refute); Plasma `E0939/_index.md`, the lead `quintic_powerful_identity_route` and the
connections page (transfer Lemma 1, Mason-Stothers Theorem 3, the Q(omega) identity
Q0^5+Q1^5+Q2^5=(3UV)^5); our triage entry; section A-H above.
What is open: whether x1+x2+x3 = x4 has infinitely many solutions in 5-full positive integers
with gcd(x1,x2,x3) = 1 (pairs may share primes).  Two sporadic solutions are known (Cambie,
Kitamura), both around 1e11-1e12; a forum search (Cambie, unverified) found no other with
x4 < 1e16 having a coprime pair.  A random-model count gives sum_X X^{-1/5} < oo, so an infinite
family needs structure.  Conditionally on Campana's orbifold conjecture (surface case) and the
abc-type orbifold Mordell for curves, infinitely many solutions <=> a *special curve*
(rational curve with orbifold Euler characteristic >= 0, or a genus-1 curve with no orbifold
point) over Q with infinitely many admissible points (section A).  Unconditional finiteness is
out of reach; the only way to settle the question unconditionally is to exhibit a family.
Every framework is overdetermined in every degree (expected dimension < 0), so special curves
are "miracles"; the ones known (sqrt5 in F55 d=6, the rational F2222 d=6 curve killed at 2,
the Q(omega) curve) all carry a finite symmetry group.

## New idea of this session
Impose a finite symmetry group G (subgroup of PGL2 permuting the four terms) on the special
curve.  With G, the identity lives in one isotypic component chi of the degree-d forms and the
count becomes  dim = #(free point orbits) - [G cyclic] - (D_chi - c_chi + 1),  which is >= 0 in
a finite list of cases (larger G = fewer equations).  This explains every known miracle:
 * sqrt5 curve: C2, orbits {A1,A2},{A3,A4}.
 * rational F2222 d=6 curve: V4 = <t->-t, t->1/t> acting as <(12),(12)(34)>; dim 0.
 * Q(omega) curve of Plasma: S3, dim 0.
 * F2222 d=8 shape l^3 M^5 (the "HIT 6" of orbi_2222_d8_dim3): C2 swapping (12)(34): dim 0.
For a rational identity G must lie in PGL2(Q) (it acts faithfully on the 4 rational terms and
is Galois-stable), so G is C2, C3, C4, V4, S3 or D4.

The results of session 2 were never written up here.  The search code is in `code/s2/` and its
raw logs in `data/s2/` (for example `data/s2/fastsolve_lowdeg.txt`); lines flagged "RATIONAL?"
there are unconfirmed numerical hits, not claims.  Nothing from session 2 is claimed.

---------------------------------------------------------------------------------------------
# Session 3 (2026-12-28, from 10:50): genus-1 special curves from rational torsion

## State of the problem in my own words (sources re-read this session)
Read again: FC `939.lean`; Plasma `E0939/_index.md`, the six claim pages (Nitaj, Cohn, Walsh,
Price, An, OpenAI), `research/erdos_939/connections.md` (Lemma 1 transfer, Mason-Stothers
Theorem 3, Proposition 4 = the Q(omega) conic, the r = 5 section), the Walsh paper text in the
library; EPAD ledger line (28 Jul 2026, PARTIAL: 4-powerful search to 1e16, r >= 6 reproved);
our triage entry; sections A-H and session 2 above.
* What is asked at r = 5: infinitely many (a,b,c) of distinct positive 5-full integers with
  gcd(a,b,c) = 1 and a+b+c 5-full?  Equivalently: infinitely many primitive integer points of
  the plane x1+x2+x3 = x4 with every x_i 5-full (primitive = joint coprimality; pairs may share
  primes).  The other r are claimed: r = 4 none (OpenAI Cor 7.3, An), r >= 6 infinitely many
  (Price; kernel-checked as `infinite_rpowerful_sums` in the Lean file verified by Conjectures.io,
  per the Plasma page).  So the r = 5 answer decides the
  second question of #939 for "every r >= 4".
* Known at r = 5: two sporadic solutions (Cambie, Kitamura), both jointly but not pairwise
  coprime.  No family.  Plasma reduced "infinitely many" to a 4-term identity of 5-full binary
  forms over Q (pure case) and found only a complex one (Q(omega)).
* Geometry (section A): (P^2, (4/5)(L1+..+L4)) is an orbifold of general type, so under
  Campana's conjecture all but finitely many solutions lie on special curves: rational curves
  of orbifold Euler characteristic >= 0 or genus-1 curves with NO orbifold point.  Sessions 1-2
  attacked the rational ones (F55/F235/F333/F2222) in low degree and found only irrational
  configurations, plus one rational F2222 curve killed 2-adically.  The genus-1 case was
  untouched.  A genus-1 special curve over Q with positive rank and no local obstruction would
  give infinitely many solutions (the r = 3 Nitaj/Walsh mechanism, transposed).

## New idea: genus-1 curves through rational torsion
A genus-1 curve without orbifold points is a map E -> P^2 by 4 sections s_1..s_4 of a line
bundle L (deg d) with s1+s2+s3 = s4 (constants absorbed) and every zero of every s_i of
multiplicity >= 5.  Over Q each divisor div(s_i) is Galois-stable.  If div(s_i) = d (P_i) with
P_i rational, then d(P_i - P_j) = 0: the P_i lie in a coset of E(Q)[d].  So: take E with a
rational point P of order N (Kubert/Tate families, one parameter t), and all sections of
O(dO) whose divisor is supported on <P> with multiplicities >= 5; look for 4 of them of rank
exactly 3.  Generic codimension is d - 3, but for an [-1]-symmetric quadruple {f1, f1 o [-1],
f2, f2 o [-1]} an antisymmetric relation needs only o1 || o2 in the odd part <w, xw> of L(dO)
(w = 2y + a1 x + a3), which is ONE condition when d = 5, 6.  So expected: finitely many
special curves for d = 5, 6, found by a resultant in t.
Arithmetic, if such E/Q has rank >= 1: for R in E(Q) the primitive integer vector
(s_i(R)) has v_p(s_i(R)) = d * (local intersection number) at every prime of good reduction
for the configuration, hence 5-full; at the finitely many bad primes take R = R0 + m M G with
M G deep in the kernel of reduction at those primes, so R is p-adically as close to R0 as
wanted (valuations frozen); real positivity is an open condition on E(R).  (c: this standard
argument still has to be written carefully if a candidate appears.)

## Results of session 3

Files: `code/s3/gprun.py` (runs GP scripts through cypari2; there is no gp binary),
`code/s3/torsfam.gp`, `code/s3/torsgen.gp` (torsion-family scans), `code/s3/verify_g1.gp`
(independent check by Miller functions), `code/s3/ell5.gp` (first d = 5 computation; `ell5.py` is
the abandoned, too slow sympy version),
`code/s3/d10.gp` + `code/s3/d10solve.py` (degree 10, numerical), `code/s3/verify_all.gp`
(second, independent run of the d <= 9 classification), `code/s3/extrapts.gp` (rational points of
the two rational special curves), `code/s3/d10exact.gp` + `code/s3/d10check.gp` (degree 10,
exact elimination); outputs in `data/s3/`.  All GP scripts run as
`cd code/s3; nice -n 19 timeout 900 <venv>/bin/python gprun.py <script> -e '<call>'` (d10.gp writes with
paths relative to code/s3), each in seconds
(the (1,4,2,3) elimination about 1.5 min).

### J. Reduction for genus-1 special curves of degree d <= 9 (a)
Let E/Q be a genus-1 curve and phi: E -> P^2 = {x1+x2+x3 = x4} a morphism over Q such that every
pull-back D_i = phi^* L_i has all multiplicities >= 5 (= genus-1 special curve, no orbifold
point; d = deg D_i).  If d <= 9, each D_i is a single point with multiplicity d, Galois-stable,
hence D_i = d (P_i) with P_i in E(Q); D_i ~ D_j gives d(P_i - P_j) = O.  Translating by P_1:
the P_i are 4 distinct points of E(Q)[d] and the s_i are sections of O(dO) with divisor d(P_i).
By Mazur, |E(Q)[d]| >= 4 leaves: d = 5: Z/5; d = 6: Z/6, Z/2xZ/2, Z/2xZ/6; d = 7: Z/7;
d = 8: Z/4, Z/8, Z/2xZ/2, Z/2xZ/4, Z/2xZ/8; d = 9: Z/9.  With E(Q)[d] = Z/2xZ/2 the sections
are 1, (x-e_i)^{d/2}: four distinct (d/2)-th powers of linear forms, independent for d/2 >= 3
(Vandermonde) -- no relation.
The other groups are one-parameter families (Kubert/Tate normal forms).  For every 4-subset
containing O (translation by rational torsion preserves the problem) the scan computes the gcd
of all 4x4 minors of the (d x 4) coefficient matrix over Q[t], exactly, and removes the factors
of the discriminant and of the parametrisation's denominators.

### K. Classification for d <= 9 (d: exact symbolic computation; independently re-checked)
| d | torsion | special parameter (all 4-subsets) | over Q? |
|---|---------|-----------------------------------|---------|
| 5 | Z/5   | b^2 - b - 1 = 0 (golden; every 4 of the 5 sections dependent) | no |
| 6 | Z/6   | t = -1/4 (curve 30a1, [1,0,1,1,2]) ; t = -1 singular | yes |
| 6 | Z/2xZ/6 | t^2-8t+31, t^2-4t+19, 3t^2-18t+47 | no |
| 7 | Z/7   | none | - |
| 8 | Z/4   | b = -1/2 (minimal model [0,0,0,1,2], conductor 56) | yes |
| 8 | Z/8   | 14t^4-28t^3+22t^2-8t+1 (irreducible) | no |
| 8 | Z/2xZ/4 | 16t^2+7, 112t^2+1 | no |
| 8 | Z/2xZ/8 | two irreducible octics | no |
| 9 | Z/9   | none | - |
Data: `data/s3/torsfam_dN.txt`, `torsgen_small.txt`, `torsgen_2x6.txt`, `torsgen_8.txt`,
`torsgen_2x8.txt`.  Both rational curves have Mordell-Weil rank 0 (PARI `ellrank` gives the
bounds [0,0]; analytic rank 0 too), E(Q) = Z/6 resp. Z/4.  On the conductor-56 curve every
rational point is one of the P_i (a zero of a coordinate); on 30a1 two rational points (O and 3P)
are not, and they map to (-1, 8, -8, 1) and (-8, 1, -1, 8) (convention x1+x2+x3+x4 = 0).
CORRECTION (referee): the plane image of 30a1 has three more rational points, singular points of
the image that come from pairs of conjugate quadratic points of E, not from E(Q):
(-1,-1,1,1), (-1,3,1,-3), (-3,1,3,-1).  So the rational points of the image are the six images of
E(Q) plus these three.  None is a positive solution: each has two coordinates of each sign, and
3 is not 5-full.  The octic image of the conductor-56 curve has no rational singular point
(`code/s3/referee_rank0.gp`, `data/s3/referee_rank0.txt`).
Independent check (`verify_g1.gp`, sections rebuilt by Miller's algorithm, not by the
derivation/linear algebra of the scan): on 30a1 the sections with divisors 6(P),6(2P),6(4P),6(5P)
satisfy  -f_P + 8 f_2P - 8 f_4P + f_5P = 0  (rank 3, all coefficients nonzero; a second relation
for 6(O),6(P),6(3P),6(4P)); on the conductor-56 curve  -1 + 8 f_P^2 - 16 (x-x_2P)^4 + 8 f_3P^2 = 0.
Negative control b = -1/3: rank 4, no relation.  The golden curve has j = -25/2 (rational j but
the kernel <T> carries a Galois character of order 4, so the 4 terms are permuted by Galois).
**Conclusion (d + a): no genus-1 special curve of degree <= 9 over Q has infinitely many
rational points.**  Why [-1]-symmetry explains the hits: for {f, f o [-1], g, g o [-1]} an
antisymmetric relation only needs the odd parts (in <w, xw>, w = 2y+a1x+a3) to be parallel, one
condition when d = 5, 6; the d = 8 hit has D4 symmetry (translation by the 4-torsion point).


Addenda to J/K (later in session 3):
* Rank exactly 3 is automatic: a relation with a zero coefficient is a 3-term relation, i.e. a
  degree-d map E -> P^1 totally ramified over three points; Riemann-Hurwitz gives
  0 >= -2d + 3(d-1) = d - 3, false for d >= 4 (a).  So "gcd of the 4x4 minors" is the right test.
* Second, independent run of the whole classification (`code/s3/verify_all.gp`, log
  `data/s3/verify_all.txt`): PARI's own ellinit/elladd over Q(t) for the group law, sections built
  as Miller functions raised to the power d/ord(P), coordinates read from the normal form
  A(x) + B(x) y, same nine families, all 4-subsets containing O.  Output identical to
  `data/s3/torsgen_all_d_le_9.txt` (same subsets, same special polynomials).  The special
  polynomials other than 4t+1 and 2t+1 are irreducible of degree >= 2 (PARI polisirreducible,
  nfroots; listed in K).
* The two rational configurations are one each up to translation and [-1] ({P,2P,4P,5P} - P =
  {O,P,3P,4P}).  The images of E(Q) in the plane (`code/s3/extrapts.gp`, log
  `data/s3/extrapts.txt`): on 30a1 the six points of E(Q) go to permutations of (0, 1, -9, 8) and
  to (-1, 8, -8, 1), (-8, 1, -1, 8), all built from 1 + 8 = 9; on the conductor-56 curve the four
  points go to vectors built from 1 + 1 = 2.  The image of 30a1 also has the three rational
  singular points listed above (referee correction); they are not images of E(Q).  None of these
  is a 5-full solution.  Rank 0: PARI's ellrank bounds [0,0] (a 2-descent), and independently
  L(E,1) = 0.5587 resp. 0.8745, nonzero, so rank 0 by Kolyvagin (b).

### L. Degree 10 (reduction a; [-1]-symmetric cases by exact elimination, d)
(a) Shape.  For d = 10 each D_i = 5 E_i with E_i effective of degree 2 (two points, equal, or
conjugate over a quadratic field), Galois-stable.  E_i - E_j is a rational class killed by 5, so it
lies in E(Q)[5].  If E(Q)[5] = 0 all E_i are linearly equivalent and s_i = l_i^5 with l_i in a
2-dimensional H^0(M): four fifth powers of distinct linear forms on P^1, independent
(Vandermonde).  So E(Q)[5] = <T> = Z/5 and E = E_b: y^2 + (1-b)xy - by = x^3 - bx^2, T = (0,0).
Over Q-bar a translation makes L = O(10 O) and E_i in C_{k_i} = |(O) + (k_i T)|, so
s_i = sigma_k (g_k - c_i)^5 (sigma_k: divisor 5(kT) - 5(O); g_k = (y - y(-kT))/(x - x(kT)) spans
L(O + kT) with 1; c = oo gives sigma_k).  Over Q this translation need not be rational: in
general E_i is in |(O) + (R0 + k_i T)| with R0 in E(Q)/2E(Q).  So the rationality test is on b alone
(b does not change under translation), and for a rational b one then looks at E(Q).  At least two
pencils occur (four fifth powers in one pencil are independent).  A relation has all four
coefficients nonzero and is unique: a 3-term relation would be a degree-10 map to P^1 with three
fibres with all multiplicities >= 5, ramification >= 24 > 20 (a).
(b) [-1]-symmetric configurations.  iota = [-1] maps C_k to C_-k, and an iota-stable divisor lies in
C_0.  iota permutes the four divisors:
  * all fixed: four (x - c_i)^5, independent;
  * one swap, pencils (0,0,k,-k): applying iota to the unique relation forces it to be
    iota-invariant, so the even part of f in C_k is a binary quintic of Waring rank 2
    (3x4 catalecticant of rank <= 2);
  * two swaps, pencils (1,4,2,3), (1,4,1,4), (2,3,2,3): the unique relation is iota-invariant or
    anti-invariant.  Anti-invariant <=> odd parts parallel (B_k1(c1) || B_k2(c2): 3 conditions on
    b, c1, c2; for one pencil, the pencil ker M_k(b) must contain a quintic of catalecticant rank
    <= 2); invariant <=> even parts equal (their x^5 coefficient is 1: 5 conditions).
(c) Exact elimination (`code/s3/d10exact.gp`, `code/s3/d10check.gp`; logs
`data/s3/d10exact_all.txt`, `data/s3/d10exact_12.txt`): gcd of pairwise resultants -> a polynomial
in b, factored over Q; members at infinity (c = oo), the sub-case B1_4 = B2_4 = 0 that is divided
out in (1,4,2,3), and the kernel bases (non-degenerate for every b) are checked separately; every
rational root is then tested on the full system.  Rational values of b off the discriminant
b(b^2-11b-1):
  * (0,0,1,-1): b = 3 (plus an irreducible quartic and sextic); (0,0,2,-2): b = -1/3 (mirror).
    At b = 3, E = [0,1,1,2,4] (conductor 75), E(Q) = Z/5, rank 0, and the solutions have c a root of
    2c^3 - 10c^2 + 10c - 5 (irreducible: Eisenstein at 5), so the four terms are not even defined
    over Q.  Why c would have to be rational (referee request): each E_i is a Galois-stable
    effective divisor of degree 2, so its sum in the group law is a point of E(Q) = <T>; hence
    E_i ~ (O) + (k_i T) with no translation needed (equivalently: E(Q) has odd order, so
    E(Q)/2E(Q) = 0 and R0 = O, so the normalisation of (a) is rational).  Then E_i is a member of the
    pencil spanned by 1 and g_k, with g_k in Q(E) because T is rational; a Galois-stable member has
    a Galois-fixed parameter, so c_i is in Q or c_i = oo.  An irrational c is therefore impossible.
    (In any case E(Q) is finite at b = 3, so this curve could carry only finitely many solutions.)
    b = -1/3 gives the same curve (conductor 75, rank 0); there c must be a root of the mirror cubic
    6c^3 + 16c^2 + 12c + 3 (`data/s3/d10exact_all.txt`), which has no rational root.  Check of these curves:
    `code/s3/check_d10_rational_b.py`, log `data/s3/check_d10_rational_b.txt`.
    c = oo: only b = 3, -1/3, where the quintic is z^4 * (linear), not a genuine rank-2 form.
  * (1,4,1,4), (2,3,2,3) anti-invariant: only b^2 + b - 1 = 0.
  * (1,4,2,3) anti-invariant: b = -2 and b = 1/2 (no solution (c1, c2) at all: artefacts of the
    elimination; the curve there is [1,1,1,-3,1], conductor 50, rank 0); otherwise b^2 - b - 1
    (the degenerate golden family), b^2 + 4b - 1 (b = -2 +- sqrt5), an irreducible sextic and an
    irreducible factor of degree 216.
  * invariant relations: (1,4,2,3): b = -2, 1/2 (no solution) + irreducible factors of degree 38, 46;
    (1,4,1,4): b = 3 (no solution) + a sextic; (2,3,2,3): b = -1/3 (no solution) + a sextic.
**So no [-1]-symmetric genus-1 special curve of degree 10 is defined over Q** (d: exact computer
algebra, on top of the reductions in (a), (b)).  The random-start Newton runs of `d10solve.py`
agree: every converged solution has b among these roots (b = 3, the quartic root
-1.6465 +- 2.9036i, the sextic roots 0.1249 +- 0.3747i, -2 +- sqrt5, 0.0659 +- 0.1824i,
-1.7507 +- 4.8498i); one unconverged point near the singular b = (11 - 5 sqrt5)/2 was an artefact.
(d) Not done: non-symmetric d = 10 configurations (unknowns b, c1..c4, 7 conditions: expected
dimension -2) and d >= 11.

### M. Diagnosis for r = 5 (where this leaves the problem)
* Unconditional finiteness looks out of reach: it is a Campana-type (orbifold Mordell / abc)
  statement for the surface (P^2, (4/5) sum L_i).  The claimed r = 4 exclusion rests on an
  effective height bound for THREE-term primitive sums of 3-full integers (OpenAI's Beal
  manuscript, Theorem 1.2 -> Corollary 7.3, as summarised by the Plasma library cards; the paper
  itself not read by us); nothing comparable is claimed for four-term sums x1 + x2 + x3 = x4,
  which is what r = 5 needs.  So the realistic unconditional resolution is an infinite family,
  and under Campana's conjecture every family lives on a special curve.
* Special curves now excluded over Q: genus 1 of degree <= 9 (all of them; the only two rational
  ones are rank 0 and carry no 5-full point), genus 1 of degree 10 with [-1]-symmetry, F55 of degree
  6 (session 1), the rational F2222 curve of degree 6 (killed at 2), the symmetric ansaetze of
  session 2.  Every configuration found is either defined only over a number field of degree
  >= 2 (Q(sqrt5) for the golden cases, Q(sqrt-15) for Z/2xZ/6, Q(sqrt-7) for Z/2xZ/4, quartic and
  octic fields for Z/8 and Z/2xZ/8, a cubic field for c at b = 3) or lies on a rank-0 curve
  (conductor 30, 56, 75; the conductor-50 values were artefacts).
  WITHDRAWN: an earlier line here said that the real solution of the session-2 "hit 5" (C2, d = 8,
  flagged "RATIONAL?" in `data/s2/fastsolve_lowdeg.txt`) is irrational.  The polishing script was
  not kept and the referee could not check it (six digits cannot certify the claimed quartic), so
  the claim is dropped.  The rationality of that hit is undecided.
* Missing step: a classification of special curves in all degrees (no absolute degree bound is
  known; the Wronskian bound of B depends on the configuration), or a structural reason why they
  cannot be rational.  The cheapest next computations: non-symmetric d = 10 and d = 11, 12 genus-1
  configurations (d = 12 also allows E(Q)[6], E(Q)[4] with divisors 6P+6Q); rational F2222 / F333
  curves of degree 8-12, which are the most valuable targets because their admissible points come
  from twists of a genus-1 curve and are infinite unless a local obstruction (as at 2 for the
  degree-6 curve) kills them.

### N. Referee pass on session 3 (2026-12-28; full report in REVIEW.md)
* (d) Classification d <= 9 reproduced over F_p by our own power-series code (`code/s3/referee_fp.py`,
  `data/s3/referee_fp.txt`): no mismatch at p in 61..160 (Z/5: 61..260). The Kubert maps cover every
  curve mod p (`referee_kubert_cover.py`).
* (b) Both rational curves have L(E,1) != 0, so rank 0 (`referee_rank0.gp`). CORRECTION to K: the plane
  image of 30a1 also has 3 rational singular points not coming from E(Q): (-1,-1,1,1), (-1,3,1,-3),
  (-3,1,3,-1). None is a positive 5-full solution (sign pattern 2+2; 3 is not 5-full).
  The conductor-56 octic has none.
* (d) d = 10 [-1]-symmetric: our own F_p construction (`referee_d10.py`, exact refinement
  `referee_d10_refine.py`) agrees with the claimed eliminations at p = 101 (all types) and p = 103
  (ii1, ii2, 12, kk1). b = -2 and 1/2 have no solution mod p.
* Hit 5 (M): could not be checked; the claim is withdrawn (see M).
* Fixes applied after the report (2026-12-29): the three singular points are added in K; the
  rationality of c at b = 3 is written out in L(c); hit 5 is withdrawn; the four rational b of L
  are re-checked by `code/s3/check_d10_rational_b.py` (all rank 0, conductors 75 and 50); the
  torsgen.gp run of K was repeated with the paths made relative and gave output identical to
  `data/s3/torsgen_all_d_le_9.txt`.
