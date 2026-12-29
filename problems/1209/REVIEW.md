# Adversarial review of the #1209 claim (iii.b, iii.c, iii.d), 2026-12-28

Reviewer: a separate agent. I wrote my own checkers from the statement and the certificate
files before reading the author's search code. They are in `code/review/`, with output in
`data/review/`. Every run went through `herramientas/calc.sh`.

## Verdict: FIX

The mathematics and the computations hold. I found no error. The result looks new as far
as I could check. Its weight is modest, though. Theorem A is a routine CRT sieve plus a
computation. Theorem B is the one real idea, and it is conditional on a hypothesis about
Wieferich primes that nobody can prove. Theorem C and Remark D add little. Make the fixes
below before anything is submitted.

## Claim by claim

1. **Lemma 1 (CRT sieve): holds.** S_b is exactly the intersection over all p of
   {n : n mod p^2 is not in -R_p}, since every term n + 2^(2^k) is at least 2. A finite
   intersection is periodic mod prod p^2 with prod(p^2 - r_p) residues per period. The
   upper-density inequality follows.
2. **Lemma 2 (r_p = a + ord_T(2), r_2 = 2): holds.** I re-derived it. 2 is a unit mod p^2,
   and the map is 2^k mod 2^a combined with 2^k mod T by CRT. The case T = 1 is consistent.
   Including k = 0, the residue 2, matches the Formal Conjectures statement (k : N).
3. **Lemma 3: holds.** N is d or dp. N = d forces 2^(p-1) = 1 mod p^2. Then T = p*m with
   q | m, d | ord_T(2) and ord_q(2) | ord_T(2), and gcd(q, ord_q(2)) = 1.
4. **Theorem A (d̄(S_b) < 10^-727): holds.** I checked it independently with
   `code/review/rev_orbits.py`. It computes ord_{p^2}(2) by its own minimal-order routine
   over the factorisation of p(p-1) taken from an SPF sieve. ord_T(2) is the lcm of d and
   ord_m(2), with ord_m(2) taken from Carmichael lambda. It brute-forces orbits for
   p <= 1500. Results:
   - all 78,498 r_p in `data/orbits_p_le_1e6.txt` match, with 0 mismatches;
   - rigorous S_low = 1674.755 > 727 ln 10 = 1673.979, so the product is below 10^-727;
   - float estimate log10(product) = -734.06. Partial products: 10^-4.03, 10^-16.77 and
     10^-107.06 at 10^3, 10^4 and 10^5. These agree with the stated "< 10^-3, 10^-16,
     10^-106".
   - Note: the bound needs the x^2/2 term. With log(1-x) <= -x alone, S = 1573.1 only
     gives about 10^-683. The inequality log(1-x) <= -x - x^2/2 is valid on [0,1), so this
     is not an error, but say so in the write-up.
5. **Theorem B (Wieferich dichotomy, label b): the argument holds; the statement needs
   tightening.** I re-checked every exponent:
   - θ(1-ε) = 0.66803 >= θ' = 0.668;
   - #E1 < J^2 = x^0.6626, because the distinct prime factors of prod_{j<=J}(2^j - 1)
     number at most J(J+1)/2;
   - #E2 < y^2 * x^(1-θ') = x^0.999;
   - r_p >= x^1.0015 on G_x;
   - the sum is at least (κ/2) π(x) x^(-0.9985), which tends to infinity.
   The exponents force θ > 2/3, from η < θ/2 and θ + η > 1, so Fouvry or Baker–Harman is
   the right input. Fouvry's theorem has the form "P+(p-1) >= p^θ for >> x/log x primes
   p <= x". AKS quote it this way, and that is the form the proof uses. I did not read
   Fouvry's paper either.
   Problem: "c_F, Fouvry's constant" is not a well-defined number. Any smaller constant
   also satisfies Fouvry's theorem, so the hypothesis "liminf < c_F" is ambiguous. See
   fix 1.
6. **Theorem C (d̄(S_c) < 0.2394130): holds.** The covering lemma and the
   inclusion–exclusion are correct: the cycle values are distinct, n mod p is uniform and
   independent, and p = 2 covers every class.
   - Independent check: `code/review/rev_cycles.c` sieves to 10^7 and keeps the p with
     x_24 = x_36. This is valid because a_p <= v2(p-1) <= 23 for p <= 10^7. It finds 236
     odd primes plus p = 2, 237 in all. The data are in
     `data/review/rev_cycles_L12_1e7.txt`.
   - `code/review/rev_cover.py` does plain inclusion–exclusion over all 4096 subsets of
     Z/12, in integers. It reads the cycle values directly and does not use L_p. Its exact
     fraction equals the author's, 1 - P = 0.239412955806 < 0.2394130.
   - The classes with L = 1 alone (n even, or n = -1 mod a Fermat divisor) give 0.249606.
     So the twelve-class cover improves the trivial bound by only about 0.01.
7. **Remark D: holds, and is in fact stronger.** `code/review/rev_iiid.py` confirms
   M = 4 * prod p^2 and that n0 is odd. A p^2 witness exists for every k in [1, 400), and
   the period divides 24 from k >= 3. So the claim holds for every k >= 1, not only
   k >= 40. It is trivial in substance, since n = 0 mod 4 already gives a failing class of
   positive density.

## Formal statement

The claim matches FC 1209.lean: n : N, k : N, k = 0 included. Densities over N are
unaffected by n = 0. Nothing in it claims or touches the existence statements themselves.

## Novelty (checked independently)

- EPAD problem page https://erdosproblemaday.com/problem/1209 lists 2 attempts:
  - the working report /report/1209 (28 Jul 2026, PARTIAL): finite exclusion for
    |n| <= 10^4, n = ±1 tied to Fermat numbers, Wieferich necessity for p^2 | F_j. It has
    no density statement. It names "a finite covering of large indices" as a missing step,
    not a result.
  - submission /submission/hfrw4e (Martini, 24 Dec 2026, PARTIAL): exclusion for
    |n| <= 10^8, checked to 10^6. It has no density, covering or sieve product.
- Ledger `progress.txt` line 1603: only the July report.
- Plasma E1209: 3 claims (Bloom, Barschkis, Gurev–Korsky ELMO 2015), all on i, ii and
  iii.a. It states "nothing was found" on iii.b–d.
- teorth: open, with no extra notes.
- Web searches (2^{2^k} translates, squarefree, density, covering, Wieferich, Fouvry)
  found nothing on density over n. A related but different line of work does coverings
  for p + 2^{2^k} representations: Chen–Feng–Templier, and Romanoff-type papers such as
  arXiv:2312.04120. Theorem C's covering technique is standard there. The application to
  n + 2^{2^k} prime infinitely often and the number are not in those papers.
- Not checked by me: the Zenodo note by Yi Yu (zenodo.org was blocked here; I rely on
  the author's reading), MathSciNet and zbMATH.

Conclusion: not a replay of anything I could find. Theorem B looks new. Theorem A is new
as a statement, but it is the obvious density version of the existing finite exclusions.

## Substance

A referee would treat Theorem A as a routine observation: a CRT sieve and a number. Any
smaller number can be had with more primes, and none of it touches existence. Theorem B
is a genuine but conditional reduction. It shows that density zero of S_b fails only if
base-2 Wieferich primes have positive lower relative density, at least Fouvry's
proportion. That condition is far beyond current methods: not even infinitely many
non-Wieferich primes are known. Theorem C is mostly the trivial classes, and Remark D is
filler. As a package it is a fair PARTIAL for A plus B, not more.

## Required fixes

1. **Theorem B statement.** Replace "c_F (Fouvry's constant)" with an explicit quantity:
   for θ > 2/3, put c_θ := liminf_x #{p <= x : P+(p-1) >= p^θ}/π(x). This is > 0 for
   θ = 0.6687 by Fouvry, and for θ = 0.677 by Baker–Harman. Hypothesis:
   liminf_x #W(x)/π(x) < c_θ for some θ > 2/3. The proof is unchanged, using ε with
   θ(1-ε) > 2/3 and η in (1 - θ', θ'/2). Also cite Fouvry's exact theorem by number and
   page after checking it. It is still "quoted from memory".
2. **Drop Remark D**, or reduce it to one line noting that it holds for all k >= 1. It
   adds nothing beyond n = 0 mod 4.
3. **Demote or drop Theorem C.** If kept, state upfront that the trivial L = 1 classes
   already give 0.2496. Note that the covering method is standard from the p + 2^{2^k}
   literature, and cite Chen–Feng–Templier.
4. **Lead with Theorem B.** Present A as its unconditional numerical companion. Mention
   that the -x^2/2 term is used in the certified bound, and give the float value
   10^-734.06.
5. **Novelty caveat.** Say plainly that MathSciNet, zbMATH and (for this reviewer) the
   Yi Yu note were not checked independently.

Optional improvement, not required: the threshold θ > 2/3 comes only from the crude
bound on E2. A better bound on primes q with small ord_q(2), Erdős–Murty style, might
allow smaller θ and a larger proportion, using Goldfeld's 1/2 at θ = 1/2. That would
weaken the Wieferich hypothesis.

## Reproduce

```
cd .
PY=<data>/venv/bin/python
C=herramientas/calc.sh
$C -m 500 $PY -I code/review/rev_orbits.py data/orbits_p_le_1e6.txt 1000000
gcc -O2 -o /tmp/rc code/review/rev_cycles.c && $C -m 100 /tmp/rc 10000000 > data/review/rev_cycles_L12_1e7.txt
$C -m 300 $PY -I code/review/rev_cover.py data/review/rev_cycles_L12_1e7.txt data/cover_iiic_L12_B10000000.txt
$C -m 100 $PY -I code/review/rev_iiid.py
```
I did not rerun the author's own checkers. All the numbers above come from my
independent code.

---

# Second adversarial review (repaired version), 2026-12-28

Reviewer: a third agent, separate from the author and from the first reviewer. I wrote my
own checkers before reading the author's code (`code/review/rev2_*`, output in
`data/review/rev2_*`). Every run went through `herramientas/calc.sh`.

## Verdict: ACCEPT (Theorem B + Theorem A), with minor non-blocking edits

I tried to break every step and found no error. The repairs asked for in the first review
are all made. What remains is presentation, listed at the end.

## Checks

1. **Lemma 1 (CRT sieve): holds.** S_b ⊂ A_Π, A_Π periodic mod ∏p², exactly ∏(p² − r_p)
   residues per period. The excluded classes are n ≡ −x (mod p²), x ∈ R_p, r_p of them.
2. **Lemma 2: holds.** 2^(2^k) ≡ 2^(2^j) (mod p²) iff 2^k ≡ 2^j (mod N); CRT on 2^a·T gives
   tail a and cycle ord_T(2). k = 0 (residue 2) is included, as in FC (k : ℕ). r_2 = 2.
3. **Lemma 3: holds.** N ∈ {d, dp}; N = d forces p ∈ W; then T = p·m, d | ord_T(2),
   ord_q(2) | ord_T(2), gcd(q, ord_q 2) = 1.
4. **Theorem B: holds, every step re-derived.**
   - q_p ≥ p^θ > √p, so q_p ‖ p − 1, and q_p ∤ d_p gives d_p | (p−1)/q_p < p^(1−θ) ≤ x^(1−θ).
   - E1 ≤ Σ_{j≤J} ω(2^j−1) < J²; E2: fewer than y² primes q with ord_q 2 < y, each with
     fewer than x/q < x^(1−θ') primes p ≡ 1 (mod q), p ≤ x (p = 1 + tq, t ≥ 1).
   - On G_x: r_p ≥ ord_T(2) ≥ q_p·ord_{q_p}(2) ≥ x^(θ'+η) = x^(1+β).
   - #G_x ≥ 2κπ(x) − 3x^α along the unbounded set X; Σ r_p/p² ≥ κπ(x)x^(β−1) → ∞;
     r_p ≤ N < p² so every factor is in (0,1) and the product tends to 0.
   - Numbers of the instance: θ' = 0.6680313, 1−θ' = 0.3319687 < η = 0.3335 < θ'/2 =
     0.3340157, 2η+1−θ' = 0.9989687, β = 0.0015313. All correct.
   - The equivalence "liminf < c_θ for some θ > 2/3 ⇔ liminf < c*" holds because c_θ is
     non-increasing. The title ("density 0 unless W has positive lower relative density")
     is implied by the precise statement.
   - Fouvry: I could not read the scan myself. The form used (≫ x/log x primes p ≤ x with
     P⁺(p−1) ≥ x^0.6687) is the standard citation of Fouvry 1985 (it is the input of the
     Adleman–Heath-Brown–Fouvry first case of FLT), and the x^δ form implies the p^δ form.
   - The hypothesis cannot be verified today (it implies infinitely many non-Wieferich
     primes, which is open unconditionally). The theorem says so. Recent arXiv papers on
     non-Wieferich numbers (arXiv:2610.28685) and on Wieferich primes and abc
     (arXiv:2609.00039) do not change this; I read their abstracts.
5. **Theorem A: holds, recomputed from scratch.** `code/review/rev2_orbits.c` (C, own SPF
   sieve, N by minimal-order reduction from p(p−1), ord_T(2) by minimal-order reduction from
   lcm l^(e−1)(l−1), plus Brent cycle detection on x ↦ x² mod p² for all p ≤ 2000 and every
   p with r_p ≤ 2·10^5): the certificate list is complete and in order; all fields
   N, a, T, ord_T, r, W match for all 78 498 primes; 3987 brute-force orbit counts, 0
   mismatches; Wieferich primes found: 2 (1093, 3511). Log: `data/review/rev2_orbits.log`.
   `code/review/rev2_bound.py` (exact integers, rounded down at scale 10^40, ln 10 bounded
   above): S_lower = 1674.755324, product < 10^−727; with −x alone < 10^−683; float
   log10 = −734.0607; partial bounds < 10^−3, 10^−16, 10^−106 at 10^3, 10^4, 10^5. All as
   stated. Log: `data/review/rev2_bound.log`.
6. **Remark C: holds.** `code/review/rev2_cyc.c` (sieve to 10^7, iterate x ↦ x² mod p to
   k = 36, keep p with x_24 = x_36; the tail is ≤ v2(p−1) ≤ 23) finds 236 odd primes;
   `code/review/rev2_cover.py` (exact DP over primes on the covered subset of Z/12, grouping
   by the residue −x_p(j), no inclusion–exclusion) gives P_cover = 0.760587044193822, equal
   as a fraction to the author's file; 1 − P_cover < 0.2394130; trivial classes alone give
   0.249606. Log: `data/review/rev2_cover.log`.

## Formal statement

Matches FC 1209.lean (n : ℕ, k : ℕ, k = 0 included). Nothing is claimed about the existence
statements iii.b–d.

## Novelty (checked again today)

- https://erdosproblemaday.com/problem/1209 still lists only 2 attempts: /report/1209
  (finite exclusion, no density; mentions Wieferich only for p² | F_j) and
  /submission/hfrw4e (finite exclusion to 10^8; no density, Wieferich, Fouvry or covering).
- Ledger line 1603: only the July report. Plasma E1209: 3 claims, none on iii.b–d.
  teorth: open.
- Yi Yu, Zenodo 10.5281/zenodo.24718792: I reached the record page. Its abstract is a
  lower count for n making the first r translates squarefree; no density over all k, no
  upper bound, no Wieferich, no covering. Consistent with Theorem A (no tension).
- Web searches (2^{2^k} translates squarefree density, Wieferich sieve, Fermat numbers
  shifted) found nothing stating Theorem B or an upper density for S_b. MathSciNet and
  zbMATH: not searched (still).

Conclusion: not a replay of anything found.

## Substance

Theorem B is a genuine, short, conditional reduction: it identifies the Wieferich primes as
the only obstruction for the p²-sieve to give density zero, and uses Fouvry to make the
threshold explicit in form. Theorem A is a routine but correct certified number. A referee
would call the package a modest PARTIAL, not filler. Remark C is mostly the trivial classes.

## Minor edits (non-blocking)

1. Say in one sentence that density zero says nothing about existence: n = 1 is in S_b iff
   every Fermat number is squarefree, which is conjectured, so the expected answer to iii.b
   may well be yes. Theorem B is about the size of S_b only.
2. The Baker–Harman 0.677 citation is still uncertain: some recent papers (e.g.
   arXiv:2510.04026) attribute 0.677 to Baker–Harman 1998, "Shifted primes without large
   prime factors". Since it is not used, delete the sentence rather than risk a wrong
   attribution.
3. Leave Remark C out of the EPAD submission (it improves the trivial 0.2496 by 0.01).

## Reproduce

```
cd .
PY=<data>/venv/bin/python
C=herramientas/calc.sh
gcc -O2 -o /tmp/r2o code/review/rev2_orbits.c
$C -m 200 /tmp/r2o data/orbits_p_le_1e6.txt 1000000 2000 200000 data/review/rev2_r_p_le_1e6.txt
$C -m 300 $PY -I code/review/rev2_bound.py data/review/rev2_r_p_le_1e6.txt 1000,10000,100000,1000000
gcc -O2 -o /tmp/r2c code/review/rev2_cyc.c
$C -m 300 bash -c '/tmp/r2c 10000000 > data/review/rev2_cycles_L12_1e7.txt && '"$PY"' -I code/review/rev2_cover.py data/review/rev2_cycles_L12_1e7.txt data/cover_iiic_L12_B10000000.txt'
```
