# Erdős #1146 — is A = {2^m 3^n} an essential component?

## 0. State of the problem (own words, from the sources opened)

Statement (FC `erdos_1146`, corrected 10 Jun 2026): with σ the Schnirelmann density
(Mathlib: inf over n ≥ 1 of #(B ∩ (0,n]) / n) and A ⊕ B := (A ∪ {0}) + (B ∪ {0}),
prove σ(A ⊕ B) > σ(B) for every B ⊆ ℕ with 0 < σ(B) < 1, for A = {2^m 3^n : m,n ≥ 0}.
Note 1 ∈ A, and A ⊕ B ⊇ B ∪ (B+1) ∪ A.

Sources actually opened:
- FC file `ErdosProblems/1146.lean` (statement above).
- Plasma page E1146 + research note `smooth_essential_component_tests`: A(x) = O(log² x), so A is
  not a basis of any finite order; every eventually periodic B gains (argument uses only 1 ∈ A;
  the gain is positive but NOT uniform in the period).
- Plasma library card for Ruzsa, *Erdős and the integers*, JNT 79 (1999) pp.146–147: definition,
  "every basis is an essential component" (Erdős), Linnik's non-basis essential component, and
  Ruzsa (PLMS 54 (1987) 38–56): for every ε>0 there is an essential component with
  A(x) = O((log x)^{1+ε}), but none with A(x) = O((log x)^{1+o(1)}). Ruzsa: "I do not even have
  a plausible guess" for {2^m 3^n}. I could not open Ruzsa 1987 itself (paywalled); Ge–Lê
  (Moscow J. Comb. Number Theory 10 (2021) 149–165, abstract page opened) say Ruzsa's method,
  like theirs, is probabilistic.
- EPAD working report erdosproblemaday.com/report/1146 (29 Jul 2026, PARTIAL): boundary
  reformulation, periodic C excluded (non-uniformly), finite impact function
  F_α(N) = N·g_N(α), CP-SAT values for N ≤ 60 and α ∈ {1/4,1/3,1/2} (record lows 20/23, 52/57,
  21/22), "the missing object is an all-scale lemma".
- EPAD reader submissions on #1146 (added 2026-12-28, after the first draft of these notes and
  after the referee report; the first draft had missed them). All are linked from
  erdosproblemaday.com/problem/1146:
  - Víctor Gómez (repository github.com/machbel/erdos-1146), 20–22 Dec 2026, receipts pc3dr9,
    5z2cpt, v3v2tm, mgb9u4, rghuu9, qde39u, fdjqpt, bje3f8 (the last is a consent message).
    Fourier criterion (Theorem 1: a positive-proportion detection hypothesis (D) implies
    essential); prefix-gain rates for any counterexample c/log N (pc3dr9),
    log log N·log log log N/log N (5z2cpt), (log log N)^{3/2}/log N (v3v2tm, modulo Ford's
    explicit Vinogradov theorem); **Theorem 2 of notes/near_converse.md (v3v2tm, 21 Dec 2026):
    the finite reformulation "not essential iff liminf_N Φ_α(N) = 0 for some α", proved by
    gluing — this is Lemma G below**; a Gaussian level-set converse (Theorem 3); certified
    numerics for λ(2^K,1); a cyclic reformulation in Z/2^k (Theorem O1, fdjqpt, which the author
    says is probably known: an equivalent statement is announced in the GitHub research log
    1337isnot1337/solved-conjectures, issue 73); exact CP-SAT values Φ_{1/2}(N) for
    N = 16, 24, 32, 48, 64, 96 and an exact optimisation over periodic sets with 3-smooth
    period m ≤ 288 (notes/cyclic_reformulation.md §6.1: least boundary density ≈ 0.45 at r = 1/2).
    EPAD verdicts: PARTIAL for pc3dr9, 5z2cpt, v3v2tm, qde39u; UNVERIFIED for mgb9u4, rghuu9,
    fdjqpt.
  - Javi Lopez (github.com/Javilop/erdos-1146-digit-changes), 22 Dec 2026, receipt n5g6n5,
    VERIFIED by EPAD (26 Dec 2026): effective prefix gain ≥ α(1−α)G(log N) with
    G(t) = exp(−(log 2+δ) log t/log log log t), via the quantitative Subspace Theorem
    (Evertse–Ferretti); credits Cinna Davis for the triangle construction. The gain tends to 0.

What is known, in my words. Since A(x) ≍ (log x)², counting cannot decide: it sits inside
Ruzsa's window ((log x)^{1+ε} possible, (log x)^{1+o(1)} impossible). The set is not a finite-order
basis, so Erdős/Plünnecke do not apply directly. Before December 2026 the only results specific
to the set were the non-uniform exclusion of periodic test sets and the N ≤ 60 tables. The
December EPAD submissions above add: the exact finite reformulation (Gómez, Theorem 2), a
Fourier criterion and its near-converse, and prefix-gain lower bounds for a counterexample that
tend to 0, the best being Lopez's α(1−α)G(log N).

Structure of the question (my own reformulation, details below): a counterexample B must, at a
sequence of scales N, be Schnirelmann-tight (B(N) ≈ σN) and have vanishing boundary
|(A⊕B \ B) ∩ [1,N]| = o(N): B ∩ [1,N] must be almost invariant under *all* ≈ (log N)²/(2 log2 log3)
shifts in A ∩ [1,N] simultaneously, while being dense in every initial segment.

## Claims and attempts (labels: (a) elementary-rigorous, (b) rigorous modulo a named theorem,
## (c) plausible unverified, (d) computational only)

Notation. C(m) = #C ∩ [1,m]. For β ∈ (0,1) and N ≥ 1,
g_N(β) = min { |(A⊕C) ∩ [1,N]| / N : C ⊆ [1,N], C(m) ≥ βm for all m ≤ N }  (EPAD's F_β(N) = N·g_N(β)).
Always g_N(β) > β: C(1) ≥ β forces 1 ∈ C; if C ≠ [1,N] its least gap h ≥ 2 lies in (C+1) \ C.

### 1. Lemma G (shift-gluing), label (a) — NOT new

Correction (2026-12-28): this is Theorem 2 of Gómez, notes/near_converse.md in
github.com/machbel/erdos-1146 (EPAD receipt v3v2tm, 21 Dec 2026), with Φ_α(N) = g_N(α) − α.
Gómez builds B_j by filling an interval and then following A_j; the proof below translates
the blocks instead. Both are standard gluing arguments; Gómez also calls his "presumably
folklore". The proof is kept here only because it is short and was checked independently.

Let A(x) = o(x) and 1 ∈ A. Then A is NOT an essential component iff there is β ∈ (0,1) with
liminf_{N→∞} g_N(β) = β.

(⇒) Let 0 < β = σ(B) = σ(A⊕B) < 1. By the remark above, (A⊕B)(n) > βn for every n, so the
infimum defining σ(A⊕B) is approached along n_k → ∞; C_k = B ∩ [1,n_k] is admissible and
g_{n_k}(β) ≤ (A⊕B)(n_k)/n_k → β.
(⇐) Take ε_k ↓ 0, L_0 = 0, B_0 = ∅. Pick N_k with g_{N_k}(β) ≤ β + ε_k and
(L_{k-1}+2)(A(L_{k-1}+N_k)+1) ≤ ε_k N_k (possible because A(x) = o(x)); let C_k be a minimiser,
B_k = B_{k-1} ∪ (C_k + L_{k-1}), L_k = L_{k-1} + N_k, B = ∪ B_k. For m ∈ (L_{k-1}, L_k],
B(m) = B(L_{k-1}) + C_k(m − L_{k-1}) ≥ βm by induction, so σ(B) ≥ β. An element x ≤ L_k of
A⊕B is either ≤ L_{k-1}, or x − L_{k-1} ∈ A⊕C_k, or x = a + b with b ∈ B_{k-1} ∪ {0}, a ∈ A:
(A⊕B)(L_k) ≤ L_{k-1} + (β+ε_k)N_k + (L_{k-1}+1)A(L_k) ≤ (β+2ε_k)L_k. Hence σ(A⊕B) = σ(B) = β.
The EPAD working report (Prop. 4.1) has only the sufficient direction; Gómez's Theorem 2 has
both. The (⇐) half does not use 1 ∈ A.

Corollary (a). A is essential iff δ(β) := inf_N (g_N(β) − β) > 0 for every β ∈ (0,1)
(each term is > 0, so inf > 0 ⇔ liminf > β). Also δ(β') ≥ δ(β) − (β' − β) for β' ≥ β
(g_N is nondecreasing in β). If δ(β_i) → 0 along β_i ↓ β* with β* ∈ (0,1), then
δ(β*) ≤ δ(β_i) + (β_i − β*) → 0, so δ(β*) = 0 and Lemma G gives B with
σ(B) = σ(A⊕B) = β*. (The first draft said "gluing blocks of levels β_i"; the step above,
supplied by the referee, is what makes it rigorous.) NOT claimed: uniformity of δ on compacts. A left limit
β_i ↑ β* with δ(β_i) → 0 is not excluded; the refill blocks I tried create cross terms of size
(β*−β_i)·N·A(N) that the hypothesis does not control.

### 2. Lemma P (lower bound at every scale), label (b) modulo Tijdeman's gap theorem — superseded

Correction (2026-12-28): the rate log log N/log N obtained below is weaker than the rates
already on EPAD: Gómez (log log N)^{3/2}/log N (v3v2tm) and Lopez α(1−α)G(log N) (n5g6n5,
VERIFIED), both for the same quantity. Lemma P is kept as a record only and is not claimed.

Let ℓ_A(t) be the least number of elements of A summing to t, h(N) = max_{t ≤ N} ℓ_A(t). For any
admissible C ⊆ [1,N] with g = |(A⊕C) ∩ [1,N]|/N and E = (A⊕C) ∩ [1,N] \ C:
 (i) #{x ∈ C : x+t ≤ N, x+t ∉ C} ≤ ℓ_A(t)·|E| (walk from x to x+t by the summands of t; the first
     point outside C is in E and determines x given the step index);
 (ii) #{(x,y) : x < y ≤ N, x ∈ C, y ∉ C} = Σ_{y∉C} C(y−1) ≥ β Σ_{y∉C}(y−1) ≥ β(1−g)²N²/2 − O(N).
So N·h(N)·|E| ≥ β(1−g)²N²/2 − O(N), and g − β ≥ |E|/N gives
g_N(β) − β ≥ min( (1−β)/2 , β(1−β)²/(8 h(N)) ) − O(1/N).
For A = {2^m3^n}, h(N) = O(log N / log log N) by the greedy algorithm plus Tijdeman (Compositio
Math. 28 (1974)): consecutive 3-smooth numbers satisfy n_{i+1} − n_i < n_i/(log n_i)^c. The
greedy double-base bound is used e.g. by Dimitrov–Jullien–Miller (1998); I did not open those
sources, so the label is (b). Consequence: any counterexample has gain ≳ log log N / log N at
every scale, which is weak; the path argument loses the factor h(N) because it charges each
escape to one of ℓ_A(t) steps (the "accumulation" problem of §6).

### 3. Theorem S (uniform gain for 3-smooth periods), label (a)

Prior work (checked 2026-12-28): Gómez, notes/cyclic_reformulation.md §6.1, already notes that
for m = 2^i 3^j the residues of A mod m contain every multiple of 2^i (Fact 1 below), that
periodic sets have positive boundary density (not uniformly in m), and computes the least
boundary density at r = 1/2 for eleven 3-smooth periods 6 ≤ m ≤ 288 (1/2 down to ≈ 0.45;
optimal for m ≤ 108). The same section has a heuristic remark, labelled (c) by Gómez: for large
i, j a periodic set with small boundary would have to be nearly a union of cosets of 2^i Z/m
and nearly invariant under the residues 3^j 2^a 3^c, "which are about half of 3^j Z/m; large
moduli do not help". That is the mechanism of Theorem S (Facts 1 and 2), stated without proof
or constant (added at the final referee pass, 2026-12-28). No EPAD attempt, Plasma page or
working report proves a bound uniform in the period. That proved, explicit uniform bound is
the content of Theorem S.

Let q = 2^a 3^b, A_q^0 = {0} ∪ {2^m 3^n mod q}, R ⊆ Z/q, r = |R|/q ∈ (0,1). Then
|R + A_q^0|/q ≥ r + c(r), where c(r) = (−9r + sqrt(81r² + 32r(1−r)))/16 > 0
(c(r) ≈ sqrt(r/8) for small r, ≈ (1−r)/9 near 1, c(1/2) ≈ 0.0509). Hence every eventually
periodic B with 3-smooth period satisfies d(A⊕B) ≥ d(B) + c(d(B)), uniformly in the period
(d(A⊕B) = |R + A_q^0|/q exactly, since A has density 0).
Proof. CRT: Z/q = Z/2^a × Z/3^b.
 Fact 1: {0} × Z/3^b ⊆ A_q^0. For m ≥ a the first coordinate of 2^m3^n is 0, and since 2 is a
   primitive root mod 3^j for all j, 3^n·2^m (m over a full period ≥ a) gives every element of
   3-adic valuation exactly n < b. So R + A_q^0 ⊇ X × Z/3^b, X = π_1(R), ξ = |X|/2^a: gain ≥ ξ − r.
 Fact 2: for n ≥ b the second coordinate of 3^n is 0 and 3^n mod 2^a runs over ⟨3⟩ = {u ≡ 1,3
   mod 8} ⊇ 1 + H, H = 8Z/2^a. For nonempty T ⊆ Z/2^a, |T ∪ (T+1+H)| ≥ min(2^a, |T| + 2^{a−3}):
   if the set of H-cosets met by T is not all of Z/8, it is not invariant under +1, so a new full
   coset appears; otherwise T+1+H is everything. (For a ≤ 2 use the shift by 1.) Applying this
   in each fibre T_y, y ∈ Y = π_2(R), ψ = |Y|/3^b: |R + A_q^0| ≥ |R| + (|Y|2^a − |R|)/8, gain ≥ (ψ−r)/8.
 Since R ⊆ X × Y, r ≤ ξψ ≤ (r+g)(r+8g), i.e. 8g² + 9rg − r(1−r) ≥ 0. ∎
Finite form (a): Facts 1–2 only use elements of A below M_q = max(2^{a+2·3^{b−1}}3^b, 3^{b+2^{a−2}}).
If C ∩ [1,N] is q-periodic with residue set R, then |(A⊕C) ∩ [1,N]| ≥ (r + c(r))(N − M_q) − q.
So in the finite problem, blocks that are periodic with 3-smooth period with 2^a + 3^b ≤ c·log N
gain at least c(β) − o(1). Periods whose 3-part (or 2-part) exceeds ~log N are not covered.
Scope (added after review). Theorem S concerns asymptotic density. For Schnirelmann density,
eventually periodic B were already excluded (Plasma note, EPAD report Prop. 3.2), so the new
content is only the uniformity in the period, and that reaches the finite problem only through
the finite form, i.e. for 2^a + 3^b ≲ log N. Theorem S does not bear on Gómez's cyclic
reformulation (fdjqpt, Theorem O1): there the shifts are 2^a3^b < q, while Facts 1–2 use
elements up to M_q, which is exponentially larger than q.
Check (d): code/theoremS_check.py computes min_{|R|=s} |R + A_q^0| exactly (CP-SAT, witness
recounted) for q ∈ {6,8,9,12,16,18,24,27,32,36}, all s: the bound holds with positive slack
everywhere (data/theoremS_small.txt; the worst case is s = q−1). Negative control: with the
shift set {0,1} instead of A_q^0 the same checker reports violations (q = 16, 24;
data/theoremS_negative_control.txt). The exact minima are far above c(r) (e.g. q = 36, s = 18:
|R+A^0| = 35), so c(r) is far from sharp. The referee reproduced every row for q ≤ 32 by
exhaustive enumeration (code/ref_theoremS_brute.c, data/ref_theoremS_brute.txt); the q = 36 row
rests on CP-SAT alone. code/ref_theoremS_facts.py checks Facts 1–2 and the M_q bound for all
113 moduli q = 2^a3^b ≤ 2·10^5 (0 failures). Rerun on 2026-12-28 with arguments `200000 200`:
0 failures, worst random/structured slack +0.00091, about 100 s
(data/ref_theoremS_facts.txt; the referee's run reported +0.0024 with an unrecorded trial count).
Not extended: periods q = 2^a3^b·q' with q' > 1 coprime to 6 need uniform vertex expansion of
Cay(Z/q', ⟨2,3⟩ ∪ {0}); when ⟨2,3⟩ mod q' is a small subgroup (e.g. q' | gcd(2^s−1, 3^t−1),
q' = 455 for s = t = 12) I only get Fourier bounds of order 1/log q', which is the original
difficulty again.

### 4. Ruzsa's mechanism, read from a formalization, and why it does not transfer — (a)/(c)

Ruzsa 1987 is not available to me. The Plasma claim page for Problem 37 links a Lean development
(plby/lean-proofs, src/latest/ErdosProblems/Erdos37.lean, commit 8822f7d; read, not built) that
formalises "no lacunary set is an essential component". Its structure (section headers and
docstrings): niveau sets in Z/N, C = {x : Σ_{r∈R} (U_r cos + V_r sin)(2π r x/N) ≥ λ} with
Gaussian coefficients; a family R of k frequencies, bounded independently of N, such that every
a ∈ A ∩ [1,N] is "bad" (‖ra/N‖ > ρ) for at most one r ∈ R, built recursively by simultaneous
Dirichlet approximation; then cyclic prefix pinning and gluing (the same shift-gluing as
Lemma G). Lacunarity enters only through the shell bound #A ∩ (P, 2^j P] ≤ Kj + 1
(theorem exists_bounded_character_family_of_shell_bound).
(a) For A = {2^m3^n} the shell bound fails already at j = 1: #A ∩ (P,2P] = ⌊log_3 2P⌋ + 1. So the
formalised route does not apply verbatim. "Does not apply" means only that the hypothesis fails
as written; it is not an impossibility result. The shell bound does hold for {2^m} ∪ {3^n}
(K = 2), but the final theorem `not_erdos_37` also needs `IsLacunary`, which this set fails
(ratios such as 9/8 tend to 1). So the Lean file does NOT prove that {2^m} ∪ {3^n} is
non-essential (corrected after review). That fact follows instead from Ruzsa 1987's lower bound
(an essential component has A(x) ≥ (log x)^{1+c} eventually), since this set has ≍ log x
elements up to x: label (b), Ruzsa 1987 cited through the EPAD report and Plasma, not held.
The Lean file also uses the plain sumset A + B, not the zero-adjoined one.
(c) Heuristic: a niveau set with Gaussian-like score has small boundary only if
max_{a∈A_N} E_μ |sin(π a θ)| → 0 for the frequency distribution μ. For 3-smooth denominators
this fails as in Theorem S (2^m and 3^n near N are bad for complementary sets of frequencies).
(d) code/niveau_lp.py computes the game value V_N = min_μ max_{a<N} E_{r~μ}|sin(π a r/N)| by LP
(primal and dual certificates recomputed, agree to 1e-5; data/niveau_lp_abs.txt):
  N        64     256    1024   4096   16384  65536  131072
  pow2     .343   .269   .221   .188   —      —      —        (≈ 2.25/log2 N, as the binary niveau set)
  pow2or3  .506   .425   .385   .351   .323   .286   .282
  smooth23 .524   .475   .440   .407   .386   .370   .358
For pow2or3, V_N → 0 would follow from `exists_bounded_character_family_of_shell_bound`
(uniform μ on the k frequencies gives V_N ≤ 1/k + πρ), which rests on the unbuilt Lean file; at
these N it is still 0.28. smooth23 stays 20–30% above, but this cannot separate the two:
inconclusive (d). The referee re-solved the LP independently for N ≤ 4096 and N = 10007
(code/ref_niveau_primal.py, data/ref_niveau_primal.txt); the values for N ≥ 16384 were not
recomputed. Not new in substance: Gómez's detection-game LP (pc3dr9) and certified λ(2^K,1)
numerics (mgb9u4, rghuu9, qde39u) study the same kind of game, and fdjqpt already notes that
{2^m} ∪ {3^n} looks just as flat at accessible sizes.

### 5. Other computations, label (d)

- code/gN_cpsat.py: exact g_N(α) by CP-SAT; reproduces EPAD (F_{1/2}(22) = 21 with
  C = {1,2,3,5,7,8,9,11,12,15,17}; F_{1/4}(23) = 20 with C = {1,2,4,8,10,16}; F_{1/2}(60) = 58)
  and extends α = 1/2 to N = 78, all OPTIMAL with witnesses (data/gN_smooth23_a1_2.txt):
  N = 61..78 → F = 59,60,61,62,63,64,65,65,66,67,68,69,70,71,72,73,74,75. The gain
  F/N − 1/2 ≈ 0.46 says nothing about the asymptotic regime (which needs log-scale N). None of
  N = 61..78 gives a new record low: min_{N ≤ 78} F_{1/2}(N)/N is still 21/22. Gómez
  (near_converse.md §7.1) has the isolated values F_{1/2}(64) = 62, which agrees, and
  F_{1/2}(96) = 92. The referee reproduced N = 56..78 by an independent SAT encoding
  (code/ref_gN_sat.py, data/ref_gN_sat_a1_2.txt).
- code/wordlen2.c: distribution of ℓ_A on [1,N] up to 3·10^6 (data/wordlen_levels.txt). For
  smooth23 the largest level holds 0.53–0.72 of [1,N], with h(3·10^6) = 5; for pow2 the largest
  level decays like 1/sqrt(log N) (0.17 at 3·10^6); pow2or3 (non-essential by Ruzsa 1987, see
  §4(a)) stays at
  0.37–0.46. Calibration negative: concentration of word length does not separate {2^m3^n}
  from the non-essential {2^m}∪{3^n} at accessible N, so word-length balls (the natural
  analogue of Hamming balls) are not evidence either way.

### 6. Attempts that failed, and diagnosis — (c)

- Single-scale block/gap arguments and "merging superblocks": refuted by the Hamming-ball sets
  for {2^k}, whose density ramps are long, so no single-scale argument can prove YES.
- Multi-scale density profiles: chaining works if the gaps of A at scale x are x/(log x)^c with
  c > 2 (or c > 1 with non-accumulating errors). For 3-smooth numbers c is about 1 and the
  errors add up over ~ log N/log log N scales; this is the same loss as h(N) in Lemma P.
- Fourier/large spectrum: invariance of C under each shift a ∈ A_N individually gives only
  gain ≥ c/log² N; average invariance is far weaker than the union condition.
- Digit (Hamming-type) constructions for NO need a coordinate system in which every 2^m3^n is
  a bounded perturbation; 2 and 3 are multiplicatively independent, which blocks the obvious
  ones (not a proof).
Diagnosis (heuristic). One possible route to YES is a non-accumulating isoperimetric lemma:
for Schnirelmann-dense C ⊆ [1,N], #{x ∈ C : x+t ∉ C} ≤ K·|E| with K = O(1), instead of
K = ℓ_A(t). This route is sufficient if it holds for all t ≤ N; it is not shown to be necessary,
and it is not shown that a positive proportion of t would suffice, because the pair count in
Lemma P is not localised to those t (corrected after review). Periodic-with-3-smooth-period
blocks satisfy a uniform gain (Theorem S). NO needs a set almost invariant under all
≍ (log N)² shifts at once; this part is rigorous (EPAD report (3.4) with Lemma G).
The formalised niveau-set route (Erdos37.lean) needs bounded shell counts, which 3-smooth numbers violate by a factor log P, and §4(d) does not show that a
cleverer frequency choice could succeed or fail. No lean either way is justified by the data.
