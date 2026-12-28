# Adversarial review of the #945 claim (28 Dec 2026)

Claim under review: "Typical short windows have pairwise distinct divisor counts
below the (log log X)^{1/4} scale" (NOTES.md §3–4). For 1 ≤ H ≤ L = log log X,

  E_H(X) = #{m ∈ [X,2X) : τ(m+i) = τ(m+j) for some 1 ≤ i < j ≤ H} ≤ C X (H² log L + 1)/√L.

**Overall: FIX.** I found no mathematical error. The proof holds as a label (b)
result, modulo Tenenbaum 2018, Théorème 1. I found no prior statement of it.
Two things must change before it is sent. The context about the worst-case
problem is out of date: a Zenodo preprint dated 21 Dec 2026 claims a full
solution. And the novelty claim has to credit the fact that Kiral's
Proposition 3.3 already runs the same union bound with the same Tenenbaum input
for his restricted class of collisions. The contribution is real but small.

## 1. Proof check, step by step

I re-derived every step. Verdict for each:

* **Lemma 5 against the source.** I extracted the arXiv PDF of 1710.04877 myself
  with my own extractor. Théorème 1 asks for irreducible, pairwise coprime Q_j
  with no fixed divisor, and holds uniformly for x ≥ c_0‖Q‖, x^δ ≤ y ≤ x and
  k_j ∈ [1, R log_2 x]. The bound is ≪ (D/φ_0(D))^K e^M y (log x)^{-r} Π (log_2 x + M_j)^{k_j−1}/(k_j−1)!.
  K, c_0 and the implied constant depend at most on δ, R, r and g, and D = disc(Q).
  NOTES quotes this correctly. Holds.
* **Prop. 6, h even.** Q = t(t+h), D = h², ρ_0(p) = 1 for p | h, and there is no
  fixed divisor at 2 because 2 | h. D/φ_0(D) = h/φ(h). Holds.
* **Prop. 6, h odd.** Case A has P_1 = 2u+1 and P_2 = 2^{e+1}u + 2^e + h. Case B
  is the mirror image. I checked symbolically that disc = 4h² in both cases. For
  every h ≤ 120 and e ≤ 8 I computed by brute force: ρ_0(p) for p | D, no prime
  p < 50 with ρ_0(p) = p, and D/φ_0(D) = h/φ(h) exactly. All matched, with 0
  failures (`code/review/rev_prop6.py`). The values of k_j are ≥ 1 because
  P_1(u), P_2(u) ≥ X^{2/3}. x ≥ c_0‖Q‖ holds since ‖Q‖ ≤ 2^{e+2} + 2h and
  x ≥ X^{2/3}/3. The ranges satisfy y ≥ x^{1/2} and y ≤ x. The M_j are absolute
  because ρ_j(2) = 0 and ρ_j(p) = 1 for odd p. log log x ≥ L − 0.41, so 3L ≤ 4 log log x.
  The leftover n with 2^{e*} | n or 2^{e*} | n+h number ≤ 7X^{2/3}. Holds.
* **Poisson step and Lemma 3.** 1/log x = e^{M_j} e^{−λ_j}, so the bound becomes
  e^{2M} y Π P_{λ_j}(k_j − 1). Fixing k_1 − k_2 and summing over k_1 gives
  ≤ max P_{λ_2} ≤ (πλ_2)^{-1/2}. The proof via Robbins and the monotone step for
  m < λ/2 is correct. Holds.
* **Lemmas 1, 2, 4.** The squarefull decomposition a = u²v³ and the bound
  Σ_{u>U} u^{-2} ≤ 2/U are correct. So is e^{ω} = Σ_{d|n} μ²(d)(e−1)^{ω(d)} with
  Mertens and Markov. So are the divisor-sum and Euler-product bounds for
  (h/φ(h))^K. Holds.
* **Reduction.** τ(n) = τ(a)·2^{ω(n)−ω(a)} with a the squarefull part of n. Hence
  v_2 τ(n) = ω(n) + δ(a), and |δ(a)| ≤ log_2 a. I also tested the identity on all
  5,154,702 pairs (n, n+h) with τ(n) = τ(n+h), h ≤ 40 and n ∈ (10^6, 2·10^6+24].
  There were 0 violations (`code/review/rev_hist.c`). Holds.
* **Bookkeeping (B1)–(B3).** (B1): H·2ζ(3/2)·3X·(H²L)^{-1/2} = 6ζ(3/2)X/√L.
  (B2): H X (log X)^{e−4} ≤ X/√L. (B3): each pair lies in at most H − h windows,
  there are ≤ 4 log_2 S_0 + 1 ≤ 18 log L values of k, and Lemma 4 applies. The
  error term L³X^{2/3} = O(X^{3/4}). The corollary H ≤ L^{1/4}/(ψ√log L) gives
  H² log L/√L ≤ ψ^{-2}. Holds.

No off-by-one errors and no hidden assumptions. The statement is no weaker than
it looks, but note its scale. L^{1/4} < 2 for X < e^{e^{16}}, so the theorem is
purely asymptotic: for H ≥ 2 it has no content at any computable X. NOTES §5
admits this implicitly; it should say so outright (fix 4).

## 2. Computation (label d)

Before reading the author's code I wrote my own checker,
`code/review/rev_hist.c`. It computes τ by trial division over primes ≤ √n,
with no sieve, and recomputes r(m) for every m ∈ [10^6, 2·10^6). I ran it
through calc.sh. Its output, `data/review_hist_X1000000.txt`, matches
`data/first_repeat_X1000000.txt` line for line (2:100379, …, 12:10). The derived
shares in NOTES §6 (0.900, 0.701, 0.471, 0.265, 0.125, 0.044, 0.010) are
correct. Holds. It is an illustration only and carries no weight in the claim.

## 3. Novelty

What I checked myself:

* erdosproblemaday.com/problem/945 lists 3 attempts: /report/945 (PARTIAL,
  computational plus an r-free reduction), /submission/gd2q3y and
  /submission/xxk996. None is about typical windows.
* EPAD ledger, line 1755. Plasma E0945 (no claims). teorth: open.
* Kiral, Zenodo 24622047. I read the full text. Remark 1.2 is as quoted. But
  **Proposition 3.3 already proves Σ_m C_m ≪ X H²/√L**, by the same union bound
  over pairs with Tenenbaum's Théorème 1. Here C_m counts squarefree pairs with
  equal ω, and the paper concludes that C_m = 0 for almost all m when H = o(L^{1/4}).
* Yu, Zenodo 24699901, 24699908, 24702185 and **24739790** (2 Dec 2026, which
  NOTES does not list). I read the tex sources. All go the "repeat" way
  (H ≥ A log log X). None says anything about the absence of repeats.
* Henriksson, Zenodo **25479876** (21 Dec 2026, revision of the record NOTES
  cites as 25250144). It claims **F(X) ≤ (660 log X/log log X)²**, "answering
  Erdős Problem 945 in the affirmative", with a computer-assisted proof
  "verified in Lean 4", not independently reviewed. It does not touch typical
  windows. I did not check it.
* Tao–Teräväinen, arXiv 2512.01739v2 (source). It has τ(n) = τ(n+1) for almost
  all x and a remark on fixed shifts h. No windows.
* Erdős–Pomerance–Sárközy I (scan, read). III is cited through T–T: shift 1
  only. Hildebrand and Hasanalizade are about limit points of d(n)/d(n+1).
* Zenodo searches ("Erdős Problem 945", "pairwise distinct divisor", "divisor
  counts short intervals") and a web search for "almost all n … d(n+1), …,
  d(n+k) distinct" found nothing.

Verdict: **new as far as can be checked.** No source states that almost all
windows below L^{1/4}/√log L have no τ-repeat at all. Residual risk, as the
author says: the erdosproblems.com forum thread, which agents cannot read.

## 4. Is it substantive?

It is a correct, new and clean theorem, and with Kiral's preprint it pins the
typical threshold at L^{1/4} up to √(log L). But a referee will see it as a
short extension. The pair-count step is Kiral's Proposition 3.3. The new part
is the elementary passage from "squarefree with equal ω" to every τ-collision,
via squarefull parts and v_2(τ), at a cost of log L. It says nothing about F(x),
which EPAD's problem is about, and if Henriksson's claim holds, the main
question is closed anyway. My judgment: a real but minor PARTIAL. Not filler,
but not worth more than that.

## 5. Required fixes before sending

1. **Update the worst-case context.** NOTES §1/§5 and the result statement say
   that F(x) ≤ (log x)^{O(1)} "stays open". Add that Henriksson, Zenodo
   25479876 (21 Dec 2026), claims an affirmative answer, F(X) ≤ (660 log X/log log X)²
   with a Lean-checked proof, unreviewed and not checked by us. Fix the record
   number in §2: 25250144 is not readable through the API, and 25479876 is the
   current one.
2. **Credit Kiral's Proposition 3.3.** In §2, §3 and `why_new`, say that the
   union bound over pairs with Tenenbaum's inequality is already in Kiral's
   Proposition 3.3, for squarefree pairs with equal ω. The new content is the
   extension to every τ-collision (squarefull part plus the v_2(τ) reduction,
   with a log L loss), and Proposition 6 in both parities of h. Drop wording
   such as "the new ingredients are … a bound … uniform in the shift": NOTES §5
   already concedes that the uniformity is not new.
3. Add Yu, Zenodo 24739790, to the sources checked.
4. Say plainly in §3 that the corollary is asymptotic only: L^{1/4} < 2 until
   X > e^{e^{16}}.
5. Optional, but a referee will ask: remove the log L by counting jointly over
   the squarefull parts (a, a'). NOTES §5, item 3, sketches this. It would make
   the bound X H²/√L, matching Kiral's Proposition 3.3 and the EPS heuristic.

## Files of this review

* `code/review/rev_hist.c`: independent histogram and reduction-identity checker.
* `code/review/rev_prop6.py`: discriminants, ρ_0, fixed divisors and D/φ_0(D).
* `data/review_hist_X1000000.txt`: output of rev_hist for X = 10^6.

---

# Second adversarial review, of NOTES v2 (28 Dec 2026)

Claim under review: for 1 ≤ H ≤ L = log log X, E_H(X) ≤ C X H²/√L for **all** τ-collisions
(NOTES v2, §3–4: Lemmas 1–7 and steps (B1)–(B3)), label (b) modulo Tenenbaum 2018, Théorème 1.

**Overall: FIX.** The theorem is true and the proof can be repaired in a few lines, but
as written it rests on a misquotation of Tenenbaum's theorem. The quoted Lemma 5 drops the
leading coefficient from the arithmetic factor. Nothing else broke. Novelty holds as far as I
can check. Value: a real but small PARTIAL.

## 1. The error: Lemma 5 misquotes Tenenbaum

I took the arXiv source of 1710.04877 (it is just the PDF) and extracted the text myself.
Théorème 1 reads

  Σ_{x<n≤x+y, ω(Q_j(n))=k_j} 1 ≪ (βD/φ_0(βD))^K e^M y/(log x)^r Π_j (log_2 x + M_j)^{k_j−1}/(k_j−1)!,

where Q(X) = Σ β_i X^i, **β := β_g is the leading coefficient of Q**, and D = disc(Q)
(the text defines "β := β_g; ‖Q‖ := max |β_i|". Remark (i) also writes βD/φ_0(βD)).
NOTES v2, Lemma 5, quotes the factor as (D/φ_0(D))^K. The claim evidence says "Q enters only
through D/φ_0(D), ‖Q‖ and the M_j". That is not what the theorem says. The first review's
"NOTES quotes this correctly" was wrong on this point too.

Why it matters: Step 3 of Lemma 6 bounds only D/φ_0(D) ≤ |Δ|/φ(|Δ|). With β = γ_1γ_2 the
true factor is often larger. My script `code/review/rev2_lemma6.py`, run on all 88,992 pairs of
forms with 1 ≤ α_j ≤ 12 and |β_j| ≤ 12, finds βD/φ_0(βD) > |Δ|/φ(|Δ|) in 76,328 of the derived
systems (ratio up to 3.75). So the inequality Step 3 needs does not follow from what is
written.

The repair works, and I checked it. For p | γ_j, S_j ≡ η_j ≢ 0 (mod p) (primitivity), so the
roots of S_1S_2 mod p come only from the other form, and ρ_0(p) ≤ 1. Together with
ρ_0(p) ≤ 1 for p | Δ_S (already in NOTES):

  βD/φ_0(βD) ≤ Π_{p | γ_1γ_2Δ_S} (1 − 1/p)^{−1}
             ≤ (γ_1/φ(γ_1))(γ_2/φ(γ_2))(|Δ|/φ(|Δ|)) ≤ 4 (α_1/φ(α_1))(α_2/φ(α_2))(|Δ|/φ(|Δ|)) ≤ 4 (m/φ(m))^3,

using γ_j | 2α_j. `rev2_lemma6.py` checks both inequalities on every system: 0 failures. So
Lemma 6 holds with K' = 3K + 4 in place of K + 4 (plus a constant 4^K). Lemmas 4 and 7 hold for
every fixed K, so the theorem and the bound C X H²/√L do not change.

## 2. Everything else, step by step

* **Lemma 5, other hypotheses.** Checked against the source: Q_j irreducible, pairwise
  coprime, Q without a fixed prime divisor, x ≥ c_0‖Q‖, x^α ≤ y ≤ x with α ∈ ]0,1[,
  k_j ∈ [1, R log_2 x], |Σ_{p≤x} ρ_j(p)/p − log_2 x| ≤ M_j for x ≥ 2, M = ΣM_j, and K, c_0 and
  the implied constant depend at most on α, R, r, g. These match NOTES. Holds.
* **Poisson step.** 1/(log x)² = e^{M_1+M_2} e^{−λ_1−λ_2} gives e^{2M} y Π P_{λ_j}(k_j−1).
  Summing over k_1 with k_1 − k_2 fixed gives at most max P_{λ_2} ≤ (πλ_2)^{−1/2}. Lemma 3
  (Robbins, then monotonicity for m < λ/2) is correct. Holds.
* **Lemma 6, Step 1 (contents).** ω(P_j) = ω(R_j) + e_j with 0 ≤ e_j ≤ ω(c_j), so
  ω(R_1) − ω(R_2) ∈ [k − ω(c_1), k + ω(c_2)]: 1 + ω(c_1) + ω(c_2) values. Holds.
* **Step 2 (fixed divisors, parity split).** A product of two primitive linear forms is a
  nonzero polynomial of degree ≤ 2 mod p, so p ≥ 3 is never a fixed divisor. If 2 is one, each
  R_j has exactly one root mod 2 and odd leading coefficient. T_i and T_{i'} are primitive,
  their determinant is A·R_{i'}(s) − A'·R_i(s) = ±Δ_R, T_{i'} is always odd and T_i takes both
  parities. I re-derived all of this by hand, and `rev2_lemma6.py` checks it by brute force,
  including the ω-window on sample u. Holds.
* **Step 3, other items.** D = Δ_S². ρ_j(p) ∈ {0,1}, so the M_j = B_0 + Σ_{p|γ_j} 1/p are valid
  and e^{M_j} ≤ 2e^{B_0} α_j/φ(α_j). The bounds on k_j (≥ 1 since S_j(t) ≥ 2; ≤ 3L ≤ 4 log_2 x)
  and ‖Q‖ ≤ 18X^{1/5} ≤ x/c_0 hold. The w-range ⊂ (V/3, 8V/3] needs V ≥ 3, which is fine.
  Holds, apart from the β factor above.
* **Lemma 7.** f(a) ≤ (3·2^K)^{ω(a)} ≤ C_ε a^ε. gcd ≤ Σ_{d|gcd} d. The least squarefull
  multiple is d* = s²q. The d-term d^{1+2ε}(d*)^{2ε−2} = s^{6ε−3} q^{4ε−1} = s^{−2.4} q^{−0.6}
  (ε = 1/10), and Σ_{q squarefull} q^{−0.6} < ∞. Holds. (1 counts as squarefull. That is
  needed, because a = 1 is the squarefree case, and the proof covers it.)
* **Lemmas 1, 2, 4** are unchanged from v1 and were re-checked. Holds.
* **(B3).** τ(n) = τ(a)2^{ω(b)}. gcd(a,a') | h. There is one CRT class mod M = lcm(a,a').
  P_1 = (M/a)u + n_0/a and P_2 = (M/a')u + (n_0+h)/a' have determinant Mh/(aa') = h/g. The range
  u ∈ (X/M − 1, 3X/M] ⊂ (V, 4V] holds since X/M ≥ 4. The coefficients are ≤ 2L. c_1 | a'/g and
  c_2 | a/g, so the contents bound holds (it could even be 1 + ω(a) + ω(a')). Every prime of
  m = (a'/g)(a/g)(h/g) divides aa'h, which gives the m/φ(m) bound. A pair lies in ≤ H − h
  windows. Holds.
* **(B1), (B2) and the final sum** with S_0 = L: 6ζ(3/2) < 16, H X (log X)^{e−4} ≤ X/√L, and
  Σ_{h<H}(H−h)(h/φ(h))^{K'} ≤ C H². Holds. No off-by-one errors: windows lie in (X, 3X], and
  H = 1 is trivial.
* **Statement vs. formal statement.** NOTES says plainly that the result concerns typical
  windows and does not touch `erdos_945` or `erdos_945.variants.constant`. The statement is not
  weaker than it looks, but it is purely asymptotic (L^{1/4} < 2 for X < e^{e^16}), as §3 now says.

## 3. Computation (label d), my own checker, written before reading the author's code

`code/review/rev2_check.c` computes τ, ω and the squarefull part with a cofactor sieve (it
divides each prime power out of a running cofactor). That is a fourth method, different from
the author's smallest-prime-factor sieve, the additive divisor sieve and the first review's
trial division. A sample is cross-checked by trial division. Run through calc.sh for
X = 10^6, output in `data/review2_check_X1000000.txt`:

* The histogram of r(m) matches `data/first_repeat_X1000000.txt` line by line. Holds.
* All 8,105,300 equal-τ pairs (n, n+h) with h < 64 in (X, 2X+64] satisfy the (B3) reduction:
  gcd(a,a') | h, b and b' squarefree and coprime to a and a', τ(a')/τ(a) = 2^κ with
  ω(b) − ω(b') = κ, the CRT class, P_1(u) = b, P_2(u) = b', and determinant h/g. 0 failures.
* The extension is not empty at finite X: 1,958,987 of these pairs (24%) involve a
  non-squarefree number. Among the 100,379 windows of length 2 that contain a repeat, 27,988
  (28%) contain only collisions outside Kiral's class (squarefree pair with equal ω). This is an
  illustration only.

## 4. Novelty (checked myself, 28 Dec 2026)

* erdosproblemaday.com/problem/945: still only /report/945, /submission/gd2q3y and
  /submission/xxk996. I opened all three. None mentions typical or almost-all windows.
* Ledger line 1755 (report only). Plasma E0945: `claim: none`, open. abiertos.txt: open.
* Kiral (Zenodo 24622047), full text extracted. Proposition 3.3 and Remark 1.2 cover
  squarefree pairs with equal ω only ("the natural scale for the mechanism used here"). There
  is no statement about other collisions.
* Henriksson (Zenodo 25479876), PDF extracted. It is about every block (D(I) ≥ H − 18H^{1/4} −
  650 L(X)√H for H ≥ log X). It cites Kiral and Yu for typical windows, but says nothing about
  the absence of repeats below L^{1/4}.
* Yu 24739790 metadata: about repeats for H ≥ A log log X only.
* Erdős–Pomerance–Sárközy I–IV (zbMATH reviews via the API, plus the text layers of I and IV).
  I: n + ν(n) = m + ν(m). II: |ν(n) − ν(n+1)| ≤ 3. III: d(n) = d(n+1) ≪ x/√(log log x), shift 1.
  **IV (Ramanujan J. 1 (1997) 227–241), not cited in NOTES**: worst-case lengths of runs with ω
  or Ω constant or all distinct. None of them is about typical windows or uniformity in h.
* Web searches (uniform-in-h bounds for d(n) = d(n+h); almost all short intervals with distinct
  divisor counts) and the primereboot mirror page for 945: nothing.

Verdict: **new as far as I can check.** The residual risk is still the erdosproblems.com forum
thread. There is a softer risk too: a uniform-in-h version of the EPS III bound for all n is
the kind of statement an expert might call routine. I found it stated nowhere.

## 5. Is it substantive?

It is a complete, correct (after fix 1) theorem that turns Kiral's "no squarefree equal-ω
pair" into "no τ-repeat of any kind" below L^{1/4}, with no loss. Section 3 shows the missing
collisions are about a quarter of all collisions, so it is not a cosmetic extension. But the
tools are standard (Tenenbaum, CRT over squarefull parts, a convergent Euler product). It is
asymptotic only, and it does not touch F(x). A referee would accept it as a short note, not as
a significant advance. It is a small PARTIAL, not filler.

## 6. Required fixes before sending

1. **(Required) Correct Lemma 5.** Quote Tenenbaum's factor as (βD/φ_0(βD))^K, with β the
   leading coefficient of Q. Delete "Q enters only through D/φ_0(D)" from NOTES §4 and from the
   claim evidence ("re-read the statement" is not accurate as written).
2. **(Required) Fix Step 3 of Lemma 6.** Bound βD/φ_0(βD) as in §1 above: ρ_0(p) ≤ 1 for
   p | γ_1γ_2Δ_S, so βD/φ_0(βD) ≤ 4(α_1/φ(α_1))(α_2/φ(α_2))(|Δ|/φ(|Δ|)) ≤ 4(m/φ(m))^3. Then
   K' = 3K + 4. Update §9 / how_to_check item 1 so that it lists β. The theorem statement does
   not change.
3. (Recommended) Make `code/check_lemma6.py` check βD/φ_0(βD), not only ρ_0(p) for p | det.
   Or cite `code/review/rev2_lemma6.py`, which does.
4. (Minor) Cite EPS IV (Ramanujan J. 1 (1997)) in §2. Optionally, add the finite-X share of
   non-squarefree collisions (§3 above) to `why_new` as an illustration, labelled (d).

Once fixes 1–2 are in, I would accept.

## Files of this review

* `code/review/rev2_check.c`: cofactor-sieve checker (histogram, (B3) identities, share of
  non-squarefree collisions). Output: `data/review2_check_X1000000.txt`.
* `code/review/rev2_lemma6.py`: Lemma 6 algebra against Tenenbaum's βD/φ_0(βD). Output:
  `data/review2_lemma6_A12.txt`.

---

# Author's note on the second review (NOTES v3, 28 Dec 2026)

Not part of either review. Fixes 1 and 2 are in NOTES v3: Lemma 5 quotes the factor
(βD/φ_0(βD))^K, and Lemma 6, Step 3 bounds it by 4(m/φ(m))^3, so K' = 3K + 4. Fix 3:
`code/check_lemma6.py` now checks this bound and ρ_0(p) ≤ 1 for p | βD, and it was rerun
(`data/check_lemma6_output.txt`). Fix 4: EPS IV is cited in NOTES §2, and the finite-X share of
non-squarefree collisions is in NOTES §6, labelled as an illustration.
