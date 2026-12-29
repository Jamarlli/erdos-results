# Erdős #1209, part (iii.b): density of the always-squarefree shifts

## 0. Summary

Main result (Theorem B, rigorous modulo Fouvry 1985): the set S_b of shifts n with
n + 2^(2^k) squarefree for every k ≥ 0 has natural density 0, unless the base-2 Wieferich
primes have lower relative density at least c_θ among the primes, for every θ > 2/3. Here
c_θ is the liminf of the proportion of primes p with P⁺(p−1) ≥ p^θ, which is positive
for θ = 0.6687 by Fouvry's Théorème 1.

Unconditional companion (Theorem A, certified): d̄(S_b) < 10^(−727).

Secondary (Remark C, weak, standard method): d̄(S_c) < 0.2394130 for the shifts with
infinitely many prime terms. The trivial classes alone already give 0.2496.

None of this decides (iii.b), (iii.c) or (iii.d).

## 1. Statement

Formal Conjectures, `FormalConjectures/ErdosProblems/1209.lean`, verbatim:

```lean
theorem erdos_1209.parts.iii.b :
    ∃ n : ℕ, ∀ k : ℕ, Squarefree (n + 2 ^ (2 ^ k)) := by
  sorry

theorem erdos_1209.parts.iii.c :
    ∃ n : ℕ, {k | (n + 2 ^ (2 ^ k)).Prime}.Infinite := by
  sorry

theorem erdos_1209.parts.iii.d :
    ∃ n : ℕ, {k | Squarefree (n + 2 ^ (2 ^ k))}.Infinite := by
  sorry
```
(all three `research open`; parts i, ii, iii.a are `research solved`).

Comparison. The one-line summary in `abiertos.txt` and the Plasma page (E1209)
say the same thing. Plasma notes that in the source the shifts are
"integers". Formal Conjectures takes `n : ℕ` and `k : ℕ`, so k = 0 (the
term n + 2) is included. Everything below is over n ∈ ℕ and k ≥ 0, matching
Formal Conjectures. The arguments are CRT arguments and work the same for
negative n (density over [−X, 0]); I do not claim that separately.

Notation. S_b = {n ∈ ℕ : n + 2^(2^k) is squarefree for every k ≥ 0},
S_c = {n ∈ ℕ : n + 2^(2^k) is prime for infinitely many k}.
d̄ = upper natural density. W = {base-2 Wieferich primes} = {p : 2^(p−1) ≡ 1 (mod p²)},
#W(x) = #(W ∩ [1, x]). P⁺(m) = largest prime factor of m. d_p = ord_p(2).

## 2. What was known (checked 2026-12-28)

- EPAD working report, 28 Jul 2026 (https://erdosproblemaday.com/report/1209), PARTIAL:
  every |n| ≤ 10^4 except n = ±1 is excluded for (iii.b) by some p² with p ≤ 1423.
  n = 1 works iff all Fermat numbers are squarefree. A square factor p² of a Fermat number
  forces p ∈ W. The report contains no density statement over n. For (iii.c) it only
  says that "a finite covering of large indices" is a missing step.
- EPAD community submission hfrw4e (24 Dec 2026, PARTIAL;
  https://erdosproblemaday.com/submission/hfrw4e): the same exclusion for |n| ≤ 10^8
  with p ≤ 11497 (checked to 10^6). Finite in n; no density, no covering.
- EPAD ledger `progress.txt` (line 1603): only the July report.
- Yi Yu, Zenodo 10.5281/zenodo.24718792 (record 24718791, 1 Dec 2026): a *lower* bound.
  For every r, at least X·exp(−Cr/log²(r+2)) integers n ≤ X make the *first r*
  translates squarefree (X ≥ A^{1/4}e^{CH}). It says nothing about all k, and gives no
  upper bound or density statement for S_b. The tex source was read in full by the
  original author of these notes. The adversarial reviewer could not reach zenodo.org.
  The repair pass re-downloaded the tex (9.8 kB) and re-read the abstract, the theorem
  and the related-work section: no density, upper bound, Wieferich or covering statement
  (grep for "density", "Wieferich", "Fouvry", "upper bound", "covering": no hits).
- Plasma claims for E1209: only Bloom (i, ii), Barschkis (i, ii, iii.a) and the
  Gurev–Korsky ELMO 2015 solution (iii.a). Plasma says nothing about (iii.b–d).
- teorth/erdosproblems: open, no extra notes.
- van Doorn–Tao, arXiv:2512.01087 (Acta Arith.): squarefree translates of general sets
  (#1102/#1103). Nothing on 2^(2^k).
- Covering systems for 2^(2^k) are standard in the Romanoff-type literature on
  p + 2^(2^k) and Fermat numbers: Y.-G. Chen, R. Feng, N. Templier, "Fermat numbers and
  integers of the form a^k + a^l + p^α", Acta Arith. 135 (2008) 51–61 (keywords: Fermat
  numbers, covering systems); also arXiv:2312.04120 (found by the reviewer). Remark C uses
  this standard technique; those papers do not treat n + 2^(2^k) prime infinitely often.
- Web search ("2^{2^k}" translates, squarefree, density, covering, Wieferich, Fouvry):
  nothing else found, by the author and independently by the reviewer.
- **Not searched: MathSciNet, zbMATH.**

As far as we found, nobody has stated an upper density bound for S_b or S_c, or the
Wieferich dichotomy below.

## 3. Results

### 3.1 Lemmas (label (a), elementary, full proofs)

For a prime p put R_p = {2^(2^k) mod p² : k ≥ 0} and r_p = |R_p|.

**Lemma 1 (CRT sieve).** For every finite set Π of primes,
d̄(S_b) ≤ ∏_{p∈Π} (1 − r_p/p²).

*Proof.* If n ∈ S_b and n ≡ −x (mod p²) for some x ∈ R_p, say x ≡ 2^(2^k), then
p² | n + 2^(2^k), which is impossible. So S_b ⊂ A_Π = {n : (n mod p²) ∉ −R_p for all p ∈ Π}.
A_Π is periodic modulo M = ∏_{p∈Π} p². By CRT the residues mod M correspond to tuples
(n mod p²)_p, so a period contains exactly ∏(p² − r_p) elements of A_Π. Hence A_Π has
density ∏(1 − r_p/p²), and d̄(S_b) ≤ d(A_Π). ∎

**Lemma 2 (size of R_p).** R_2 = {2, 0} (mod 4), so r_2 = 2. For odd p let
N = ord_{p²}(2) = 2^a·T with T odd. Then r_p = a + ord_T(2) (with ord_1(2) := 1).
Equivalently r_p = max(a−1,0) + ord_T(2) + [N even], the form used in the code.

*Proof.* 2^(2^k) ≡ 2^(2^j) (mod p²) iff 2^k ≡ 2^j (mod N). By CRT,
2^k mod N ↔ (2^k mod 2^a, 2^k mod T). For k < a the first coordinate is 2^k ≠ 0, and these
are distinct for distinct k. For k ≥ a it is 0. So the indices 0 ≤ k < a give a pairwise
distinct values, all different from the values for k ≥ a. For k ≥ a the value is fixed by
2^k mod T, and since T is odd the sequence 2^k mod T is purely periodic with exact period
ord_T(2). So k ≥ a gives exactly ord_T(2) values. ∎

**Lemma 3.** Let p be odd, p ∉ W, d = ord_p(2), and let q be an odd prime dividing d.
Then q·ord_q(2) divides ord_T(2), so r_p ≥ q·ord_q(2).

*Proof.* d | N, since 2^N ≡ 1 mod p. Write 2^d = 1 + tp. Then 2^(dp) = (1+tp)^p ≡ 1 (mod p²),
so N | dp, hence N ∈ {d, dp}. If N = d then 2^d ≡ 1 (mod p²), and since d | p−1 this gives
2^(p−1) ≡ 1 (mod p²), i.e. p ∈ W. So N = dp. As p ∤ d (because d | p−1), T = p·m where m
is the odd part of d, so q | m and q | T. Reducing 2^(ord_T 2) ≡ 1 mod p gives d | ord_T(2),
so q | ord_T(2). Reducing mod q gives ord_q(2) | ord_T(2). Since ord_q(2) | q−1 is coprime
to q, q·ord_q(2) | ord_T(2) ≤ r_p. ∎

### 3.2 Theorem B (main result; label (b), rigorous modulo Fouvry's Théorème 1)

**The input, checked against the paper.** É. Fouvry, "Théorème de Brun-Titchmarsh;
application au théorème de Fermat", Invent. Math. 79 (1985) 383–407. On p. 383 he
defines, for a nonzero integer a, x ≥ 2 and δ ≥ 0,

  A_a(x, δ) = |{p : a+2 ≤ p ≤ x, P⁺(p−a) ≥ x^δ}|,
  A*_a(x, δ) = |{p : a+2 ≤ p ≤ x, p ≡ 2 [3], P⁺(p−a) ≥ x^δ}|,

and the assertion (1.1): there is c_0 = c_0(δ, a) > 0 such that A*_a(x, δ) ≥ c_0·x/log x
for x > x_0(δ, a). **Théorème 1: (1.1) holds for δ = δ_0 = 0.6687.** (Read from the scanned
first page of the paper, GDZ Göttingen, PPN356556735_0079, image 389, on 2026-12-28.)
We use only a = 1 and A_1 ≥ A*_1. The paper's condition is P⁺(p−1) ≥ x^δ. For p ≤ x
this implies P⁺(p−1) ≥ p^δ, which is the (weaker) form used below.
Improvements of δ_0 exist (Baker–Harman 1996, "The Brun–Titchmarsh theorem on average",
Progr. Math. 138, 39–103, usually quoted as 0.677; not re-checked here and not needed).

**Definition.** For θ ∈ (0, 1) put

  c_θ := liminf_{x→∞} #{p ≤ x : P⁺(p−1) ≥ p^θ} / π(x)  ∈ [0, 1].

c_θ is non-increasing in θ. By Fouvry's Théorème 1 with a = 1 and π(x) ~ x/log x,
c_{0.6687} ≥ c_0(0.6687, 1) > 0. Put c* := sup_{θ > 2/3} c_θ ≥ c_{0.6687} > 0.

**Theorem B.** If liminf_{x→∞} #W(x)/π(x) < c_θ for some θ > 2/3 (equivalently,
liminf #W(x)/π(x) < c*), then S_b has natural density 0.
Contrapositive: if d̄(S_b) > 0, then liminf_{x→∞} #W(x)/π(x) ≥ c* > 0, i.e. the base-2
Wieferich primes have positive lower relative density among the primes.

(Only 1093 and 3511 are known in W, and heuristically #W(x) ≍ log log x. So density 0 is
expected, but it is not proved unconditionally. It is not even known that infinitely many
primes are non-Wieferich.)

*Proof.* Fix θ > 2/3 with liminf #W(x)/π(x) < c_θ. Choose ε ∈ (0, 1) with
θ' := θ(1−ε) > 2/3, then η with 1 − θ' < η < θ'/2 (possible because θ' > 2/3 gives
1 − θ' < 1/3 < θ'/2). Put

  α := max(1−ε, 2(1−θ), 2η + 1 − θ') < 1,   β := θ' + η − 1 > 0.

Choose κ > 0 with liminf #W(x)/π(x) < c_θ − 3κ. Then #W(x) ≤ (c_θ − 3κ)π(x) for an
unbounded set X of values x, and by the definition of liminf,
#{p ≤ x : P⁺(p−1) ≥ p^θ} ≥ (c_θ − κ)π(x) for all large x.

For x ∈ X large let F_x = {p ∈ (x^(1−ε), x] : q_p := P⁺(p−1) ≥ p^θ}. Then
#F_x ≥ (c_θ − κ)π(x) − x^(1−ε), and for p ∈ F_x: q_p ≥ p^θ > x^(θ') and q_p is odd
(q_p > 2 since p is large).

- E1 = {p ∈ F_x : q_p ∤ d_p}. For such p, d_p | p − 1 and q_p ∤ d_p, so
  d_p ≤ (p−1)/q_p < p^(1−θ) ≤ x^(1−θ) =: J. So p divides 2^j − 1 for some j ≤ J. Each
  2^j − 1 has fewer than j distinct prime factors (all ≥ 3), so at most Σ_{j≤J} j ≤ J²
  primes arise. #E1 ≤ x^(2(1−θ)).
- E2 = {p ∈ F_x : ord_{q_p}(2) < y}, y := x^η. Every prime q with ord_q(2) < y divides
  some 2^j − 1 with j < y, so there are fewer than y² such q. Each q = q_p arising here is
  > x^(θ'), and at most x/q < x^(1−θ') primes p ≤ x satisfy p ≡ 1 (mod q).
  So #E2 < y²·x^(1−θ') = x^(2η+1−θ').
- G_x = F_x \ (E1 ∪ E2 ∪ W). For p ∈ G_x: p is odd, p ∉ W, and q_p is an odd prime
  dividing d_p. By Lemma 3, r_p ≥ q_p·ord_{q_p}(2) ≥ x^(θ')·x^η = x^(1+β), while p² ≤ x².

Hence #G_x ≥ (c_θ − κ)π(x) − (c_θ − 3κ)π(x) − 3x^α = 2κπ(x) − 3x^α ≥ κπ(x) for large
x ∈ X (α < 1 and π(x) ≫ x/log x, Chebyshev). So

  Σ_{p ≤ x} r_p/p² ≥ #G_x · x^(1+β)/x² ≥ κ·π(x)·x^(β−1) ≫ κ·x^β/log x → ∞

along x ∈ X. The terms are ≥ 0, so Σ_p r_p/p² = ∞. Since 0 < 1 − r_p/p² ≤ exp(−r_p/p²),
∏_{p≤P}(1 − r_p/p²) ≤ exp(−Σ_{p≤P} r_p/p²) → 0, and Lemma 1 gives d̄(S_b) = 0, i.e.
S_b has natural density 0. ∎

*Numerical instance* (θ = 0.6687, Fouvry): ε = 0.001, θ' = 0.6680313 > 0.668, η = 0.3335.
Then 1 − θ' < 0.332 < η < 0.334 < θ'/2, α = max(0.999, 0.6626, < 0.99897) = 0.999 and
β > 0.0015.

*Where 2/3 comes from.* E2 needs η < θ'/2 and Lemma 3 needs θ' + η > 1. Both hold iff
θ' > 2/3. A sharper bound on the primes q = P⁺(p−1) with small ord_q(2) could lower the
threshold and so weaken the Wieferich hypothesis; not attempted.

### 3.3 Theorem A (unconditional companion; label (a)+(d)): d̄(S_b) < 10^(−727)

By Lemma 1 with Π = {p ≤ 10^6} and the certified values r_p:

  ∏_{p ≤ 10^6} (1 − r_p/p²) < exp(−S_lower) = exp(−1674.755…) < 10^(−727).

Floating-point value of the product: 10^(−734.06). Partial products (rigorous):
< 10^(−3), 10^(−16), 10^(−106) at P = 10^3, 10^4, 10^5 (floats 10^(−4.03), 10^(−16.77),
10^(−107.06), from the reviewer's independent run).

The certified bound uses log(1 − x) ≤ −x − x²/2 on [0, 1) (valid: the Taylor series of
−log(1−x) has all coefficients positive). The x²/2 term matters here because the small
primes have r_p/p² large (p = 2: 1/2). With log(1 − x) ≤ −x alone the same computation
only gives < 10^(−683). Both figures are printed by the checker.

This does not decide (iii.b); more primes give smaller bounds, and Theorem B says when
the bound tends to 0.

Certificate: `data/orbits_p_le_1e6.txt` (78 498 lines `p N a T ordT r W`, sha256
d419be18cf4b78384fc29d6e9b30cba1dbae0721aedce08f0f2c317e020e7c42, re-checked
2026-12-28). It was produced by `code/gen_orbits.py` (PARI `znorder`). It contains the
two Wieferich primes 1093 and 3511; Lemma 2 does not need non-Wieferich.

Checks, each written separately from the generator:
1. `code/check_orbits.py` (standard-library Python, no PARI). It sieves the primes ≤ 10^6
   and checks that the list is complete and in order. For each p it factors N and ord_T(2)
   from scratch and checks both are exact orders (2^N ≡ 1 and 2^(N/s) ≢ 1 for every prime
   s | N). It recomputes r_p by Lemma 2 and the Wieferich flag. The bound uses
   log(1−x) ≤ −x − x²/2 on [0,1), with exact integer floors at scale 10^40 and
   ln 10 < 2.302585093.
2. `code/brute_orbits.c`: iterates x ↦ x² mod p² from x = 2 and counts the distinct
   values, with no group theory. Agrees with r_p for all 1229 primes p ≤ 10^4, including
   1093 and 3511. It also counts by direct evaluation the n mod 44100 = (2·3·5·7)² that
   avoid p² | n + 2^(2^k) for p ≤ 7 and k < 200: 9804, equal to ∏(p² − r_p).
3. The reviewer's `code/review/rev_orbits.py` (own order routine, Carmichael λ, brute
   force for p ≤ 1500): all 78 498 r_p match; S_lower = 1674.755 > 727·ln 10 = 1673.979.

### 3.4 Remark C (iii.c; secondary, weak; label (a)+(d)): d̄(S_c) < 0.2394130

Read this first: the bound is weak and the method is standard. n even already gives 1/2.
The classes with cycle length L_p = 1 (n ≡ −1 modulo a prime divisor of a Fermat number:
3, 5, 17, 257, 641, 65537, …) together with n even already give d̄(S_c) ≤ 0.249606. The
twelve-class cover below improves this by only about 0.01. Covering systems for 2^(2^k)
modulo primes are the standard tool of the Romanoff-type papers on p + 2^(2^k)
(Chen–Feng–Templier, Acta Arith. 135 (2008) 51–61). What is new here is only the
application to (iii.c) and the exact number. Heuristically S_c is empty or very sparse.

**Covering lemma.** Let d = ord_p(2) = 2^a·m (m odd) and L_p = ord_m(2) (1 if m = 1;
for p = 2 the residue is always 0 and L_2 = 1). For k ≥ a, c_p(k) := 2^(2^k) mod p
depends only on k mod L_p, and the L_p cycle values are distinct (as in Lemma 2, mod p).
Fix L and a finite set Π of primes with L_p | L. Call n *covered* if for every class
r ∈ Z/L there is p ∈ Π with n ≡ −c_p(r) (mod p). For covered n and every large k,
some p ∈ Π divides n + 2^(2^k) > p, so the term is composite. Hence S_c ∩ {covered} = ∅.

*Exact density of the covered set.* By CRT the residues n mod p (p ∈ Π) are independent
and uniform. For R ⊂ Z/L, P(p covers no class of R) = 1 − h_{L_p}(R)/p, where
h_l(R) = |{r mod l : r ∈ R}|, because the cycle values are distinct. By inclusion–exclusion,

  P(cover) = Σ_{R ⊂ Z/L} (−1)^|R| ∏_{p∈Π} (1 − h_{L_p}(R)/p).

With L = 12 and Π = {2} ∪ {odd p ≤ 10^7 : L_p | 12} (237 primes), the exact rational
value is P(cover) = 0.76058704419382… (full fraction in `data/cover_iiic_L12_B10000000.txt`).
So d̄(S_c) ≤ 1 − P(cover) = 0.23941295580… < 0.2394130 (exact rational comparison).

Data and checks:
- `code/gen_cycles_modp.py` → `data/cycles_modp_1e7.txt` (p a m L_p for odd p ≤ 10^7
  with L_p ≤ 60; PARI). `code/cover_iiic.py` → the exact fraction (inclusion–exclusion
  grouped by (|R|, h_l(R))).
- Independent: `code/check_cover_iiic.py`. Primes come from a sieve, and cycles from direct
  iteration x ↦ x² mod p, using p iff x_60 = x_{60+L}. Then a dynamic programme over
  primes on the exact distribution of the covered subset of Z/L, with no
  inclusion–exclusion and no use of L_p or of distinctness. Output: same 237 primes,
  "MATCH (exact rational equality)".
- Reviewer: `code/review/rev_cycles.c` + `code/review/rev_cover.py` (own sieve, plain
  inclusion–exclusion over all 4096 subsets): same 237 primes, same fraction.
- Exhaustive: `code/exhaust_iiic.py` counts covered n in [0, M), M = product of the
  primes used, by direct evaluation, for (L, B) = (6, 19) and (12, 19), and compares with
  cover_iiic.py for the same (L, B). Result: (6, 19): primes 2,3,5,7,13,17,19,
  M = 881790, covered 665342, MATCH; (12, 19): primes 2,3,5,7,11,13,17,19,
  M = 9699690, covered 7318762, MATCH.

### 3.5 One-line note on (iii.d) (not claimed as a result)

Besides the trivial failing class n ≡ 0 (mod 4), a covering of Z/24 gives odd failing
classes, e.g. n ≡ 103937290805729 (mod 125099974736100): for every k ≥ 1 some p² with
p ∈ {3, 5, 7, 13, 17, 241} divides n + 2^(2^k) (`code/iiid_cover.py`, checked by the
reviewer for k < 400). It adds nothing beyond n ≡ 0 (mod 4) and is not part of the claim.

## 4. How to check

```
# run from this folder; C is an optional wrapper that caps memory and time (empty = none)
PY=python3
C=
# Theorem A
$C $PY -I code/check_orbits.py data/orbits_p_le_1e6.txt 1000000
#   -> "primes checked: 78498  Wieferich: [1093, 3511]"
#   -> "info: with log(1-x) <= -x alone the same method gives only < 10^(-683)"
#   -> "info: float log10 prod = -734.06"
#   -> "VERIFIED: prod_(p<=1000000) (1 - r_p/p^2) < exp(-S_lower) < 10^(-727)"   (~25 s CPU)
gcc -O2 -o /tmp/bo code/brute_orbits.c && $C /tmp/bo data/orbits_p_le_1e6.txt 10000
#   -> "orbit sizes: 1229 primes <= 10000 checked, 0 mismatches"
#   -> "CRT count mod 44100: direct=9804 predicted=9804 OK"
# Remark C
cd data && $C $PY -I ../code/check_cover_iiic.py 12 10000000 cover_iiic_L12_B10000000.txt
#   -> "L=12 B=10000000 primes used=237" ... "MATCH (exact rational equality)"  (~45 s)
cd small && $C $PY -I ../../code/exhaust_iiic.py 6 19 cover_iiic_L6_B19.txt \
  && $C $PY -I ../../code/exhaust_iiic.py 12 19 cover_iiic_L12_B19.txt     # -> MATCH, MATCH
# note 3.5
cd ../.. && $C $PY -I code/iiid_cover.py   # -> "VERIFIED (stronger): the same holds for every k >= 1"
```
Proofs to read: §3.1 (Lemmas 1–3) and §3.2 (Theorem B). Fouvry's Théorème 1 is on the
first page of the paper (p. 383).
Regenerate (optional): `$PY code/gen_orbits.py 1000000 out.txt` (PARI, ~1 min) should
reproduce the certificate byte for byte.

## 5. What is NOT claimed

- Not (iii.b), (iii.c) or (iii.d) themselves; no shift is shown to work or to fail beyond
  the classes above.
- Not unconditional density zero for S_b: Theorem B needs liminf #W(x)/π(x) < c_θ for some
  θ > 2/3. c_θ is positive (Fouvry) but not explicit.
- Remark C is weak (most of it is the trivial classes) and uses a standard method.
- Nothing about negative n beyond the remark in §1.

## 6. Repair log (2026-12-28, after the adversarial review in REVIEW.md)

1. Theorem B: the ill-defined "c_F (Fouvry's constant)" is replaced by c_θ (liminf of a
   proportion) and the hypothesis "liminf #W/π < c_θ for some θ > 2/3". The proof is
   written for general θ > 2/3 (ε, η, α, β), with the old numbers as an instance.
   Fouvry's Théorème 1 was read on the scanned paper and is quoted exactly: the condition
   there is P⁺(p−1) ≥ x^δ, which implies the p^δ form used. The old citation
   "Baker–Harman, Acta Arith. 83 (1998)" for 0.677 was wrong (that paper is about small
   prime factors); replaced by Baker–Harman 1996 (Progr. Math. 138), marked as not
   re-checked and not used.
2. Remark D (iii.d) cut to one line (§3.5), with the range k ≥ 1; dropped from the claim.
3. Theorem C demoted to Remark C, with the trivial 0.2496 stated first and
   Chen–Feng–Templier cited for the method.
4. Theorem B now leads; Theorem A is its numerical companion; the −x²/2 term (10^(−683)
   without it) and the float value 10^(−734.06) are stated. `code/check_orbits.py`
   prints both; rerun through calc.sh, same output, certificate sha256 unchanged.
5. Novelty: MathSciNet and zbMATH not searched; Yi Yu's note was read in full by the
   author only, and partly re-read in the repair pass.

## Appendix: scout notes (original, 2026-12-28)

(kept unchanged below)

> # Erdős #1209: scout notes (2026-12-28)
> 
> Open parts (Formal Conjectures, n : ℕ, k ≥ 0):
> - iii.b ∃ n, ∀ k, Squarefree (n + 2^(2^k))
> - iii.c ∃ n, {k | Prime (n + 2^(2^k))} infinite
> - iii.d ∃ n, {k | Squarefree (n + 2^(2^k))} infinite
> 
> Already done (do not replay):
> - EPAD working report 28 Jul 2026 (/report/1209): every |n| ≤ 10^4 except ±1 killed for iii.b by p² with p ≤ 1423; n = ±1 ⟺ all Fermat numbers squarefree; Wieferich condition for p² | F_j.
> - Reader submission (rolottr, 24 Dec 2026, PARTIAL): same exclusion to |n| ≤ 10^8, p ≤ 11497.
> - Barschkis (Apr 2026): iii.a (never always prime). Bloom: parts i, ii.
> - Yi Yu, Zenodo 24718791 (1 Dec 2026): "about any finite number of terms". NOT READ YET (zenodo timed out). Read it before claiming anything.
> - van Doorn–Tao arXiv:2512.01087: translates of squarefree numbers (#1102/#1103), not 2^(2^k).
> None of these states a density result over n.
> 
> Scout idea (not yet a result):
> O_p = set of residues 2^(2^k) mod p², k ≥ 1. With N = ord_{p²}(2) = 2^a·T (T odd),
> |O_p| = max(a,1) − 1 + ord_T(2) (checked against brute force for p < 200 in code/orbit_density_sanity.py).
> By CRT the n surviving all p ≤ P form residue classes of density ∏_{p≤P}(1 − |O_p|/p²).
> Sanity numbers (floating point, NOT a certificate): product ≈ 1.8e-4 at P=10^3, 2.4e-17 at 10^4, 1.6e-107 at 10^5.
> So the iii.b set has upper density < 10^-100 once certified.
> 
> Lemma sketch: if p is not base-2 Wieferich and q is an odd prime dividing ord_p(2), then q·ord_q(2) divides the cycle length, so |O_p| ≥ q·ord_q(2).
> With Fouvry (P⁺(p−1) ≥ p^0.6687 for a positive proportion of p), this gives |O_p| ≥ p for a positive proportion of the non-Wieferich primes. Density zero would follow from "Wieferich primes have relative density < Fouvry's constant", which is unproved (even infinitely many non-Wieferich primes is open). So density zero stays conditional.
> 
> iii.c analogue: the cycle of 2^(2^k) mod p (length L_p = ord of 2 mod the odd part of ord_p(2)) lets one cover all large k by classes mod L; exact inclusion–exclusion over subsets of Z/L gives a lower bound for the density of n whose terms are eventually all composite (even n and n ≡ 2 mod 3, n ≡ −1 mod any Fermat-number divisor are trivial cases).

PARTIAL: (iii.b) S_b has density 0 unless the base-2 Wieferich primes have lower relative density >= c_theta for every theta > 2/3 (c_theta > 0 by Fouvry 1985, Thm 1); unconditionally, certified, upper density of S_b < 10^(-727) (p <= 10^6). Secondary, weak: (iii.c) upper density of shifts with infinitely many prime terms < 0.2394130. The existence questions stay open.
