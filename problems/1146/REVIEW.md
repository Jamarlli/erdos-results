# Referee report on the #1146 attempt (2026-12-28)

Verdict: the headline holds. #1146 is still open, and the attempt claims nothing that decides it.
I found no false statement among the claims. Every load-bearing number I recomputed by a different
method matches exactly. What the attempt adds is modest. Lemma G turns EPAD's sufficient finite
criterion into an exact equivalence, by a standard gluing argument that is probably folklore.
Theorem S is a correct uniform-in-period gain, but only for periodic test sets, and those were
already excluded for the Schnirelmann question. Lemma P is correct, but its gain tends to 0.

## Statement check
- FC `ErdosProblems/1146.lean`: `erdos_1146 : IsEssentialComponent {k | ∃ m n, k = 2^m*3^n}`.
  The sumset is `(A ∪ {0}) + (B ∪ {0})`, the density is Mathlib `schnirelmannDensity`, and the
  quantifier is ∀ B with 0 < σ(B) < 1. This matches the statement used in NOTES §0. The
  statement is a bare theorem, not `answer(sorry) ↔ …`, so only YES can be formalised against it
  as written. A NO proof would have to prove the negation.
- Plasma E1146 is open with `claim: none`. The research note `smooth_essential_component_tests`
  gives exclusion of eventually periodic B using only 1 ∈ A. Its margin is uniform over n but not
  over the period: the gain comes from |R ∪ (R+1)| ≥ |R|+1, which is 1/q. NOTES reads it correctly.
- EPAD report (erdosproblemaday.com/report/1146, opened read-only). Prop. 3.1 is the
  boundary-zero criterion. Prop. 3.2 is the periodic exclusion with gain 1/q. Prop. 4.1 is only
  the sufficient direction, inf_N F_α(N)/N > α ⇒ uniform gain, which §6 calls a "(c) stronger
  sufficient target". The table goes to N ≤ 60.

## Claim by claim

0. Lemma G (shift-gluing): HOLDS (a). I checked it line by line.
   (⇒) For every n, (A⊕B)(n) > βn: for n below the least gap h, the ratio is 1; for n ≥ h,
   h ∈ (B+1)\B. So the infimum is approached only as n → ∞, and the prefixes are admissible.
   (⇐) Admissibility is preserved block by block. The count
   (A⊕B)(L_k) ≤ L_{k-1} + (β+ε_k)N_k + (L_{k-1}+1)A(L_k) is correct: elements b > L_k cannot
   contribute, and a = 0 with b ≤ L_{k-1} gives x ≤ L_{k-1}. Also
   (L+2)(A+1) ≥ L + (L+1)A. The direction (⇐) does not use 1 ∈ A.
   New relative to EPAD and Plasma: EPAD has only Prop. 4.1. The gluing is the same device as in
   the Erdos37.lean formalisation, so I expect it to be folklore in the essential-component
   literature. Ruzsa 1987 was not available to check.
1. Corollary: HOLDS (a). The note's one-line argument for "δ(β_i) → 0 along β_i ↓ β* ⇒
   non-essential" leaves out a step, but the Lipschitz inequality closes it immediately:
   δ(β*) ≤ δ(β_i) + (β_i − β*) → 0, so δ(β*) = 0 and Lemma G applies. This needs β* ∈ (0,1),
   which is implicit in the note.
2. Lemma P: HOLDS as (b).
   (i) The walk x → x+t along a fixed minimal decomposition of t, followed by the injection
   x ↦ (step index, first exit point), is correct.
   (ii) Σ_{y∉C} C(y−1) ≥ β Σ(y−1) ≥ β(1−g)²N²/2 − O(N) is correct, because #{y ≤ N : y ∉ C}
   ≥ (1−g)N. The case split giving min((1−β)/2, β(1−β)²/(8h)) is correct.
   h(N) = O(log N/log log N) for double-base expansions is the known greedy-plus-Tijdeman
   bound (Dimitrov–Jullien–Miller). The citation was not opened, so the label (b) is appropriate.
   Random test (code/ref_lemmaP_check.py, 300 random admissible C with N ≤ 400): step (i) and the
   final inequality hold, with max(escapes − ℓ(t)|E|) = 0.
   Caveat: the bound tends to 0 as N → ∞, so it says nothing about the problem itself, as the
   note admits.
3. Theorem S: HOLDS (a). I checked it line by line.
   Fact 1: 2 is a primitive root mod 3^j, and m can be taken ≥ a.
   Fact 2: 1+8Z/2^a ⊆ ⟨3⟩ mod 2^a. The fibre lemma is right: if the set K of H-cosets met by T is
   a proper nonempty subset of Z/8, then K+1 contains a coset disjoint from T.
   The fibre sum gives |R+A| ≥ |R| + (|Y|2^a − |R|)/8. Combined with r ≤ ξψ ≤ (r+g)(r+8g),
   this gives exactly c(r).
   d(A⊕B) = |R + A_q^0|/q also holds. For ⊇, large x in a class of R + A_q^0 is a + b with
   b ∈ B. For ⊆, the finite prefix of B only contributes A + [0,M], which has density 0.
   Finite form and M_q: code/ref_theoremS_facts.py lists the exponents the proof uses and checks
   Facts 1–2 and the bound log(element) ≤ log M_q for all 113 moduli q = 2^a3^b ≤ 2·10^5, with
   0 failures. A random and structured test for 23 moduli q up to 1152 finds a worst slack of
   +0.0024 and no violation.
   Scope: the result concerns asymptotic density. For σ, periodic B were already excluded, so the
   only new content is uniformity in the period, which matters only through the finite form, and
   that covers only 2^a + 3^b ≲ log N.
4. Theorem S tables: HOLDS (d). I enumerated every R ∋ 0 exhaustively (bitmasks and
   rotations, code/ref_theoremS_brute.c) for q = 6, 8, 9, 12, 16, 18, 24, 27, 32. All m(s) match
   data/theoremS_small.txt entry for entry. The negative control with S = {0,1} reproduces the
   violations at q = 16 (s=3) and q = 24 (s=5), and q = 8 stays positive, as reported.
   q = 36 was NOT recomputed: that needs 2^35 subsets, about 16 times the q = 32 run, which took
   10 minutes.
5. Shell bound / Erdos37.lean: HOLDS (a). For every n with 3^n ≤ 2P there is exactly one m with
   2^m3^n ∈ (P,2P], so the 3-smooth numbers have ⌊log_3 2P⌋+1 elements in that interval. For
   {2^m}∪{3^n}: j + ⌊j log_3 2⌋ + 1 ≤ 2j + 1, so K = 2 works.
   I read the Lean file (not built). Every use of `IsLacunary` goes through
   `lacunary_shell_card_le` or `lacunary_shell_and_fattening_bounds`. The two other lacunary
   lemmas, the log-count ones, are unused. So "lacunarity enters only through the shell bound"
   is accurate.
   Caveats:
   - The final `not_erdos_37` needs `IsLacunary`, which {2^m}∪{3^n} fails, since ratios such as
     9/8 tend to 1. Its non-essentiality is better justified by Ruzsa's (log N)^{1+c} lower bound,
     as recorded on the Plasma E0037 claim page from the erdosproblems.com commentary; the paper
     itself is not held.
   - The Lean `IsEssentialComponent` uses the plain sumset A + B, not the zero-adjoined one.
   - "Does not apply" means only that the hypothesis fails verbatim. It is not an impossibility
     result.
6. Niveau LP: HOLDS (d). I re-solved the primal LP myself (min over μ, dual simplex, value
   re-evaluated from the returned μ; code/ref_niveau_primal.py). The values match to 5 decimals
   at N = 64, 256, 1024 and 4096 for pow2, pow2or3 and smooth23, and at N = 10007 for pow2or3
   and smooth23. N ≥ 16384 was not recomputed.
   "pow2or3 tends to 0" follows from `exists_bounded_character_family_of_shell_bound`: uniform μ
   on R gives V_N ≤ 1/k + πρ. That rests on the unbuilt Lean file.
7. g_N(1/2) for N = 61..78: HOLDS (d). I used a different method: SAT (CaDiCaL) with a
   hand-written sequential counter and a "missing points" formulation
   (code/ref_gN_sat.py), with F = N − K certified by SAT at K plus a recounted witness, and
   UNSAT at K+1.
   - Validated against brute force for N ≤ 15, α ∈ {1/4, 1/3, 1/2}, for smooth23 and for pow2
     (negative control, different values).
   - Reproduces EPAD: F_{1/2}(10, 20, 22, 30, 60) = 10, 20, 21, 29, 58; F_{1/4}(20) = 18;
     F_{1/4}(23) = 20; F_{1/3}(57) = 52; and the record lows 10/11 and 13/14.
   - N = 56..78 (data/ref_gN_sat_a1_2.txt) gives 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
     65, 65, 66, …, 75, identical to the claim.
   - All 19 author witnesses (N = 60..78) recount correctly and are admissible.
8. Word length: HOLDS (d). An independent plain DP (code/ref_wordlen.c) reproduces all 36 rows
   (smooth23, pow2 and pow2or3 at 12 checkpoints up to 3·10^6) of data/wordlen_levels.txt
   exactly. "Does not separate" is an interpretation, and a fair one.
9. Diagnosis: UNCLEAR (c), heuristic as labelled.
   - The NO half, "almost invariant under all shifts in A_N at once", is rigorous: it is EPAD
     (3.4) combined with Lemma G.
   - The YES half overstates. A non-accumulating isoperimetric lemma is one sufficient route; it
     is not shown to be necessary. It is also not shown that a positive proportion of t would be
     enough, because the pair count is not localised to those t.

## Novelty
- Not in Plasma or EPAD: the converse of the finite reduction (Lemma G), the uniform constant
  c(r) for 3-smooth periods (Theorem S), Lemma P, and the tables for N = 61..78. Lemma G is
  likely folklore. Lemma P is a standard path-counting argument.
- None of these bears on the decision YES/NO.

## Files added by the referee
- code/ref_gN_sat.py, code/ref_gN_brute.py, code/ref_theoremS_brute.c,
  code/ref_theoremS_facts.py, code/ref_niveau_primal.py, code/ref_wordlen.c,
  code/ref_lemmaP_check.py
- data/ref_gN_sat_a1_2.txt, data/ref_theoremS_brute.txt, data/ref_theoremS_facts.txt,
  data/ref_niveau_primal.txt, data/ref_wordlen.txt, data/ref_lemmaP_check.txt

## Note added after the review (2026-12-28, by the author, not the referee)
The referee checked novelty against Plasma and the EPAD working report only. The EPAD problem
page also lists reader submissions from 20–22 December 2026 that neither the notes nor this
report had seen. In particular, Lemma G is Theorem 2 of Víctor Gómez, notes/near_converse.md in
github.com/machbel/erdos-1146 (EPAD receipt v3v2tm, 21 Dec 2026), and Lemma P's rate is weaker
than the rates in Gómez's v3v2tm and Javi Lopez's n5g6n5. The "Novelty" section above is
therefore superseded for Lemma G and Lemma P; NOTES.md §0–2 give the details. The referee's
mathematical checks are unaffected.
