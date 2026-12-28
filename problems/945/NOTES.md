# Erdős Problem 945: typical short windows have pairwise distinct divisor counts

Notation: τ(n) is the number of divisors of n, ω(n) the number of distinct prime
factors, L = log log X, and log_2 is the logarithm to base 2. Here a *window of
length H* is a block {m+1, ..., m+H}. sqf(n) denotes the *squarefull part* of n
(the product of the p^e ∥ n with e ≥ 2).

Version 3 (28 Dec 2026), after the two reviews in `REVIEW.md`. The second
review found that v2 misquoted Tenenbaum's theorem: the arithmetic factor is
(βD/φ_0(βD))^K, with β the leading coefficient of Q, not (D/φ_0(D))^K. v3
quotes it correctly and bounds the extra factor in Lemma 6, Step 3 (the
exponent K + 4 becomes 3K + 4). The theorem does not change. See §8.

## 1. Statement

Formal statement (formal-conjectures, `FormalConjectures/ErdosProblems/945.lean`):

```lean
abbrev τ  := fun (n : ℕ) => n.divisors.card

noncomputable def F (x : ℝ) : ℕ :=
  sSup {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ}

def Erdos945Prop : Prop := ∃ O : ℝ → ℝ, O =O[atTop] (1 : ℝ → ℝ) ∧ ∀ᶠ x in atTop, F x ≤ log x ^ O x

theorem erdos_945 : Erdos945Prop

def Erdos945Constant : Prop :=
  ∃ C > (0 : ℝ),  ∀ᶠ x : ℝ in atTop,
    ∃ a b : ℕ, a ≠ b ∧
    ↑a ∈ Set.Icc x (x + log x ^ C) ∧
    ↑b ∈ Set.Icc x (x + log x ^ C) ∧
    τ a = τ b

theorem erdos_945.variants.constant : Erdos945Constant
```

This matches the EPAD problem page and the Plasma wiki page E0945:
"estimate F(x); is F(x) ≤ (log x)^{O(1)}, i.e. is there C with a repeated
divisor count in every [x, x+(log x)^C]?". One small mismatch: the Lean
docstring of the `constant` variant prints "(log x)C" where it means (log x)^C.
The Lean code itself is correct. Both forms are worst-case statements: they
quantify over every x. **Nothing below settles either of them.** Status of the
worst case: an unrefereed Zenodo preprint of 21 Dec 2026 (A. Henriksson, §2)
claims F(X) ≤ (660 log X/log log X)², which would answer both in the
affirmative. We have not checked it; the theorem below does not depend on it.

## 2. What was already known (checked 28 Dec 2026)

* Erdős–Mirsky 1952 (Proc. LMS (3) 2, 257–271):
  (log x)^{1/2}/log log x ≪ F(x) ≪ exp(O((log x)^{1/2}/log log x)).
* A. Beker, note of 3 Oct 2025: F(x) ≤ exp((log x)^{1/3+o(1)}).
* Cambie (as reported in the Plasma wiki page E0945 and the EPAD report):
  Cramér's conjecture, or a squarefree number in every interval of length
  ≫ log x, gives F(x) ≪ (log x)^2.
* EPAD working report https://erdosproblemaday.com/report/945 (28 Jul 2026,
  PARTIAL): elementary r-free gap reduction, exact a(k) for k ≤ 13, F(x) for
  x ≤ 2·10^7. It says explicitly that typical-interval results do not control
  F(x), and it contains no almost-all or typical-window statement.
* EPAD submission https://erdosproblemaday.com/submission/gd2q3y (thealex9817,
  26 Dec 2026, VERIFIED): exhaustive sieve to 3.13·10^10, certifying a(k) for
  k ≤ 15; EPAD noted that a(15) was already in OEIS.
* EPAD submission https://erdosproblemaday.com/submission/xxk996 (David Balsa,
  24 Dec 2026, VERIFIED): F(10^9) = 13, F(2·10^9) = 14; EPAD noted that the
  numbers were already in OEIS.
* OEIS A048892 (first runs up to length 18).
* Erdős–Pomerance–Sárközy, *On locally repeated values of certain arithmetic
  functions* I (JNT 1985), II (Acta Math. Hungar. 49 (1987)) and III (Proc. AMS
  101 (1987)): #{n ≤ x : d(n) = d(n+1)} ≪ x/√(log log x) (shift 1 only).
  Part IV (Ramanujan J. 1 (1997), 227–241) is about worst-case runs with ω or Ω
  constant or all distinct; none of I–IV is about typical windows.
* Tao–Teräväinen, arXiv:2512.01739: asymptotic for #{n ≤ x : τ(n) = τ(n+1)}
  for almost all x (log density). They remark that the method adapts to a
  fixed shift h.
* **Worst case, claimed:** A. Henriksson, *On Erdős Problem 945 – A
  polylogarithmic upper bound for runs of distinct divisor counts*, Zenodo
  doi:10.5281/zenodo.25479876 (version of 21 Dec 2026; 25250144, cited in v1,
  is the concept record that groups all versions). Claims
  F(X) ≤ (660 log X/log log X)² for large X, "answering Erdős Problem 945 in
  the affirmative", with a computer-assisted proof said to be verified in
  Lean 4 and "not independently reviewed". Not checked by us. It concerns
  every window, not typical ones.
* **Typical-window preprints, all unrefereed, AI-assisted, on Zenodo:**
  * B. C. Kiral, *Repeated Divisor Counts in Short Intervals*, 28 Nov 2026,
    doi:10.5281/zenodo.24622046 (version record 24622047). Theorem 1.1: for
    H = ⌊A L^{1/4}⌋ and X outside a set of logarithmic density zero, a
    proportion ≥ κ(A) > 0 of the windows m ∈ [X, 2X) contain two integers with
    equal τ. **Proposition 3.1** applies Tenenbaum's Théorème 1 to pairs
    (n + h_1, n + h_2) that are both squarefree, after a reduction modulo 36,
    and gets #{X ≤ n < 3X : both squarefree, equal ω} ≪ 𝔖(h) X/√L.
    **Proposition 3.3** sums this over pairs in a window and proves
    Σ_m C_m ≪ X H²/√L, where C_m counts pairs in W(m) that are squarefree with
    equal ω. **Remark 1.2** concludes that C_m = 0 for almost all m when
    H = o(L^{1/4}) ("L^{1/4} is the natural scale for the mechanism used
    here"), and sketches the pigeonhole argument that almost all windows
    contain a repeat once H/√L → ∞.
  * Yi Yu, Zenodo 24699901, 24699908, 24702185, 24702222 (30 Nov – 1 Dec
    2026) and 24739790 (2 Dec 2026, *Almost all long blocks have linearly many
    disjoint equal-divisor-count pairs*): almost all windows contain many
    τ-repeats once H ≥ A log log X, with very small exceptional sets.

**A first target was already covered.** We first aimed at almost all windows
of length h·log X containing a repeat, via Matomäki's P_2 theorem. Kiral's
Remark 1.2 gives the much shorter length ψ·√(log log X), and Yu gives
log log X with tiny exceptional sets. So that route was dropped.

**What is missing, and what this note adds.** Kiral's Proposition 3.3 shows
that almost no window of length o(L^{1/4}) contains a *squarefree pair with
equal ω*. It does not exclude other τ-collisions, for example τ(n) = τ(n+h)
with n = 4b, n + h = 9b' and ω(b) = ω(b'), or with n = 8b, n + h = b'
squarefree and ω(b') = ω(b) + 2 (b, b' squarefree and coprime to the
squarefull parts; v2 wrote "+ 1" here, which was a slip). No source I found shows that almost all short windows have
no τ-repeat of any kind.

## 3. New result

**Theorem.** There are absolute constants C, X_0 such that for all X ≥ X_0 and
all integers 1 ≤ H ≤ L = log log X,

  E_H(X) := #{ m ∈ ℤ ∩ [X, 2X) : τ(m+i) = τ(m+j) for some 1 ≤ i < j ≤ H }
          ≤ C · X · H² / √L.

**Corollary.** If H = H(X) = o(L^{1/4}), then for all but o(X) integers
m ∈ [X, 2X) the numbers τ(m+1), ..., τ(m+H) are pairwise distinct. In
particular this holds for every fixed H, with E_H(X) = O_H(X/√L).

Label: **(b)**, rigorous modulo one named published theorem: Tenenbaum's
joint Hardy–Ramanujan inequality (Lemma 5 below), plus textbook facts
(Mertens' theorem Σ_{p≤x} 1/p = log log x + O(1), Robbins' form of Stirling's
inequality, and convergence of Σ_{q squarefull} q^{-σ} for σ > 1/2).

**Scale: the statement is purely asymptotic.** L^{1/4} < 2 as long as
log log X < 16, i.e. X < e^{e^{16}} ≈ 10^{3.85·10^6}. So for H ≥ 2 the corollary
says nothing at any computable X; also C is not explicit. It is a statement
about the limit only.

**What is new, and what is not.**
* Not new: the pair-count union bound with Tenenbaum's Théorème 1 (Kiral,
  Propositions 3.1 and 3.3, for squarefree pairs with equal ω, with the same
  bound X H²/√L), and the uniformity in the shift h, which comes straight out
  of Tenenbaum's theorem.
* New: the extension from squarefree pairs with equal ω to **every**
  τ-collision, at no loss. An arbitrary collision τ(n) = τ(n+h) is reduced,
  through the squarefull parts a = sqf(n), a' = sqf(n+h), to the linear-form
  condition ω(n/a) − ω((n+h)/a') = κ(a, a') on the residue class
  n ≡ 0 (mod a), n ≡ −h (mod a'). Each pair (a, a') is handled by a general
  lemma for two linear forms (Lemma 6, which removes contents and the fixed
  divisor at 2), and the sum over (a, a') converges (Lemma 7). So the bound for
  all collisions equals Kiral's bound for his subclass.

Context, not part of the claim: the Erdős–Pomerance–Sárközy heuristic
P(τ(n) = τ(n+h)) ≍ 1/√L predicts E_H(X) ≍ X·H²/√L for H ≤ L^{1/4}; the theorem
gives the upper half of that. If Kiral's unrefereed Theorem 1.1 is right, a
positive proportion of windows of length A·L^{1/4} contain a repeat (for X
outside a log-density-zero set). Then L^{1/4} is exactly the threshold scale
for typical windows: below it almost no window repeats, at it a positive
proportion do, and above √L almost all do (Kiral, Remark 1.2).

## 4. Proof

Throughout, n = sqf(n)·b with b squarefree and coprime to sqf(n).

### Lemma 1 (squarefull tail)
For S ≥ 1, Σ_{a squarefull, a > S} 1/a ≤ 2ζ(3/2) S^{-1/2}. Hence, for Y ≥ 1,
#{n ≤ Y : sqf(n) > S} ≤ 2ζ(3/2) Y S^{-1/2}.

*Proof.* Every squarefull a can be written as a = u²v³ with u, v ≥ 1 (take v to
be the product of the primes with odd exponent). For U > 0,
Σ_{u > U} u^{-2} ≤ 2/U: if U < 1 the sum is ζ(2) < 2 < 2/U; if U ≥ 1 it is
at most Σ_{u ≥ ⌊U⌋+1} u^{-2} ≤ 1/⌊U⌋ ≤ 2/U. So
Σ_{a > S} 1/a ≤ Σ_v v^{-3} Σ_{u > (S/v³)^{1/2}} u^{-2} ≤ Σ_v v^{-3}·2 v^{3/2} S^{-1/2}
= 2ζ(3/2) S^{-1/2}. For the count: #{n ≤ Y : sqf(n) = a} ≤ #{n ≤ Y : a | n} ≤ Y/a.
Then sum over a > S. ∎

### Lemma 2 (many prime factors are rare)
There is an absolute B such that for Y ≥ 3 and T > 0,
#{n ≤ Y : ω(n) > T} ≤ B · Y (log Y)^{e−1} e^{−T}.

*Proof.* e^{ω(n)} = (1 + (e−1))^{ω(n)} = Σ_{d | n} μ²(d)(e−1)^{ω(d)}, so
Σ_{n≤Y} e^{ω(n)} ≤ Y Σ_{d≤Y} μ²(d)(e−1)^{ω(d)}/d ≤ Y Π_{p≤Y}(1 + (e−1)/p)
≤ Y exp((e−1) Σ_{p≤Y} 1/p) ≤ Y exp((e−1)(log log Y + B_0)), using Mertens'
theorem. Then apply Markov's inequality to e^{ω(n)}. ∎

### Lemma 3 (Poisson maximum)
For λ ≥ 2, max_{m ≥ 0} P_λ(m) ≤ (πλ)^{-1/2}, where P_λ(m) = e^{−λ}λ^m/m!.

*Proof.* For m ≥ 1 Robbins' inequality m! ≥ √(2πm)(m/e)^m gives
P_λ(m) ≤ (2πm)^{-1/2} exp(m − λ + m log(λ/m)) ≤ (2πm)^{-1/2}, since
m log(λ/m) ≤ λ − m. If m ≥ λ/2 this is ≤ (πλ)^{-1/2}. If m < λ/2, put
m' = ⌈λ/2⌉. Then 1 ≤ m' ≤ ⌊λ⌋, and P_λ(j)/P_λ(j−1) = λ/j ≥ 1 for j ≤ λ, so
P_λ(m) ≤ P_λ(m') ≤ (2πm')^{-1/2} ≤ (πλ)^{-1/2}. ∎

### Lemma 4 (average of (h/φ(h))^K)
For every K ≥ 1 there is C_K with Σ_{h ≤ H} (h/φ(h))^K ≤ C_K H for all H ≥ 1.

*Proof.* (h/φ(h))^K = Π_{p|h} (1 − 1/p)^{−K} = Σ_{d | h} f(d), where f is
multiplicative, supported on squarefree d, and f(p) = (1 − 1/p)^{−K} − 1. By the
mean value theorem f(p) ≤ (K/p)(1 − 1/p)^{−K−1} ≤ K 2^{K+1}/p. Hence
Σ_{h≤H} Σ_{d|h} f(d) ≤ H Σ_d f(d)/d ≤ H Π_p (1 + K2^{K+1}/p²) =: C_K H. ∎

### Lemma 5 (Tenenbaum's joint Hardy–Ramanujan inequality; quoted)
G. Tenenbaum, *Note sur les lois locales conjointes de la fonction nombre de
facteurs premiers*, J. Number Theory 188 (2018), 88–95, arXiv:1710.04877,
Théorème 1. Let Q_1, ..., Q_r ∈ ℤ[X] be irreducible, pairwise coprime and
without fixed prime divisor. Put Q = Π Q_j, g = deg Q, ‖Q‖ = max |coefficient|,
β = the leading coefficient of Q, and D = disc(Q). Let ρ_j(m), ρ_0(m) be the
number of roots of Q_j, Q modulo m, φ_0(n) = n Π_{p|n}(1 − ρ_0(p)/p), and let
M_j be constants with |Σ_{p≤x} ρ_j(p)/p − log log x| ≤ M_j for x ≥ 2,
M = Σ M_j. Let R > 0, r ≥ 1, δ ∈ (0,1). Then, uniformly for x ≥ c_0‖Q‖,
x^δ ≤ y ≤ x and k_j ∈ [1, R log log x] (1 ≤ j ≤ r),

  #{x < n ≤ x+y : ω(Q_j(n)) = k_j (1 ≤ j ≤ r)}
     ≪ (βD/φ_0(βD))^K e^M · y/(log x)^r · Π_j (log log x + M_j)^{k_j−1}/(k_j−1)!,

where K, c_0 and the implied constant depend at most on δ, R, r, g. (Version
2 of these notes dropped the factor β; the second review caught it.) Below,
r = 2, g = 2, R = 4 and δ = 1/2 always, so K, c_0 and the implied constant are
absolute. The dependence on Q is through βD/φ_0(βD), ‖Q‖ and the M_j.

How it is used. Put λ_j = log log x + M_j. Since 1/log x = e^{M_j}e^{−λ_j},
the right side equals (const)·(βD/φ_0(βD))^K e^{2M} y Π_j P_{λ_j}(k_j − 1). If
k_1 − k_2 = c is fixed and we sum over k_1, the sum is at most
max_m P_{λ_2}(m) ≤ (πλ_2)^{-1/2} by Lemma 3, because Σ_m P_{λ_1}(m) = 1.

### Lemma 6 (two linear forms; local bound for the ω-difference)
There are absolute constants K', C_6, X_6 with the following property. Let
X ≥ X_6, L = log log X, and let P_j(u) = α_j u + β_j (j = 1, 2) with integers
1 ≤ α_j ≤ X^{1/10}, |β_j| ≤ X^{1/10} and Δ := α_1β_2 − α_2β_1 ≠ 0. Put
c_j = gcd(α_j, β_j) and m = α_1α_2|Δ|. Let X^{1/2} ≤ V. Then for every k ∈ ℤ,

  N := #{ u ∈ ℤ ∩ (V, 4V] : ω(P_1(u)) ≤ 3L, ω(P_2(u)) ≤ 3L, ω(P_1(u)) − ω(P_2(u)) = k }
     ≤ C_6 (1 + ω(c_1) + ω(c_2)) (m/φ(m))^{K'} V/√L.

*Proof.* For u > V we have P_j(u) ≥ X^{1/2} − X^{1/10} > 0.

*Step 1 (contents).* R_j := P_j/c_j is primitive and linear, so irreducible in
ℤ[t], with leading coefficient α_j/c_j ≥ 1. Its determinant is
Δ_R = Δ/(c_1c_2) ≠ 0, so R_1, R_2 are not proportional, hence coprime in ℤ[t].
Since ω(cR) ∈ [ω(R), ω(R) + ω(c)], the condition ω(P_1(u)) − ω(P_2(u)) = k
implies ω(R_1(u)) − ω(R_2(u)) = k' for one of the 1 + ω(c_1) + ω(c_2) integers
k' ∈ [k − ω(c_1), k + ω(c_2)]. Also ω(R_j(u)) ≤ ω(P_j(u)) ≤ 3L.

*Step 2 (fixed divisors).* R_j is primitive, so R_j mod p is a nonzero
polynomial over 𝔽_p, and R_1R_2 mod p is nonzero of degree ≤ 2. It has at most
2 roots, so a fixed prime divisor of R_1R_2 must be p = 2.

Case (i): 2 is not a fixed divisor of R_1R_2. Put S_j = R_j, t = u, and cover
(V, 4V] by (V, 2V] and (2V, 4V].

Case (ii): 2 is a fixed divisor. Each R_j mod 2 is nonzero of degree ≤ 1, so it
has at most one root mod 2, and R_1R_2 vanishes at 0 and at 1. Hence each R_j
has exactly one root mod 2, the two roots differ, and every α_j/c_j is odd
(a linear form with even leading coefficient and odd constant has no root
mod 2). For s ∈ {0, 1} let i be the index with R_i(s) even and i' the other.
Put u = 2w + s. Then R_i(2w+s) = 2T_i(w) with
T_i(w) = (α_i/c_i) w + (R_i(s))/2, and T_{i'}(w) := R_{i'}(2w+s), whose leading
coefficient 2α_{i'}/c_{i'} is even and whose constant R_{i'}(s) is odd. Both are
primitive: an odd prime dividing both coefficients of T_i or T_{i'} would divide
both coefficients of R_i or R_{i'}, and T_{i'} has odd constant. Their
determinant is (α_i/c_i)R_{i'}(s) − 2(α_{i'}/c_{i'})R_i(s)/2 = ±Δ_R ≠ 0 (expand
R(s) = (α/c)s + β/c), so they are coprime. T_{i'} is always odd, and T_i has
exactly one root mod 2, so T_1T_2 has no fixed divisor at 2, nor at any odd
prime (Step 2's argument). Since ω(2T) ∈ {ω(T), ω(T) + 1}, the condition becomes
ω(T_1(w)) − ω(T_2(w)) = k'' for one of 2 values k''. Put S_j = T_j, t = w.
w runs over ((V−s)/2, (4V−s)/2] ⊂ (V/3, 8V/3], covered by (x, 2x] with
x ∈ {V/3, 2V/3, 4V/3}.

*Step 3 (Tenenbaum).* In both cases we have two primitive, coprime linear forms
S_j(t) = γ_j t + η_j with γ_j ≥ 1, product without fixed prime divisor,
determinant Δ_S = ±Δ_R (so Δ_S | Δ), coefficients at most 3X^{1/10}, and
γ_j | α_j (case (i)) or γ_j | 2α_j (case (ii)). Apply Lemma 5 with r = 2,
Q_j = S_j, y = x, δ = 1/2, R = 4, on each piece (x, 2x], x ≥ V/3 ≥ X^{1/2}/3.
Hypotheses:
* ‖S_1S_2‖ ≤ 2·(3X^{1/10})² = 18 X^{1/5} ≤ x/c_0 for X large.
* For t > x, S_j(t) ≥ x − 3X^{1/10} ≥ 2, so k_j = ω(S_j(t)) ≥ 1.
* log x ≥ (1/2) log X − log 3 ≥ (1/3) log X, so log log x ≥ L − log 3 ≥ (3/4)L
  for L ≥ 4 log 3. Hence k_j ≤ 3L ≤ 4 log log x, and λ_2 ≥ log log x ≥ 2.
* The leading coefficient of Q = S_1S_2 is β = γ_1γ_2, and
  D = disc(S_1S_2) = (γ_1η_2 + γ_2η_1)² − 4γ_1γ_2η_1η_2 = Δ_S². If p | Δ_S,
  the coefficient vectors of S_1, S_2 are proportional mod p and both nonzero
  mod p (primitivity), so S_1S_2 has the roots of S_1 mod p only: ρ_0(p) ≤ 1.
  If p | γ_j, then S_j ≡ η_j ≢ 0 (mod p) by primitivity, so S_j has no root
  mod p and the roots of S_1S_2 come from the other form only: ρ_0(p) ≤ 1.
  Every prime of Δ_S divides Δ, and γ_j | 2α_j gives
  γ_j/φ(γ_j) ≤ 2α_j/φ(α_j). Hence
  βD/φ_0(βD) = Π_{p | γ_1γ_2Δ_S}(1 − ρ_0(p)/p)^{−1}
             ≤ (γ_1/φ(γ_1))(γ_2/φ(γ_2))(|Δ|/φ(|Δ|))
             ≤ 4 (α_1/φ(α_1))(α_2/φ(α_2))(|Δ|/φ(|Δ|)) ≤ 4 (m/φ(m))^3.
* ρ_j(p) = 1 if p ∤ γ_j and ρ_j(p) = 0 if p | γ_j (then S_j ≡ η_j ≢ 0 mod p).
  With Mertens' constant B_0 (|Σ_{p≤x} 1/p − log log x| ≤ B_0 for x ≥ 2) we may
  take M_j = B_0 + Σ_{p | γ_j} 1/p. Since e^{1/p} ≤ (1 − 1/p)^{−1},
  e^{M_j} ≤ e^{B_0} γ_j/φ(γ_j) ≤ 2e^{B_0} α_j/φ(α_j).
So by Lemma 5 and the summation after it, each piece and each k'' contribute
≪ (βD/φ_0(βD))^K e^{2M} x (πλ_2)^{−1/2}
≪ 4^K (m/φ(m))^{3K} (α_1/φ(α_1))^2 (α_2/φ(α_2))^2 x/√L ≪ (m/φ(m))^{3K+4} x/√L,
because n/φ(n) = Π_{p|n}(1 − 1/p)^{−1} and each of |Δ|, α_1, α_2 divides m.
There are at most 2(1 + ω(c_1) + ω(c_2)) values of k'' (or k'), at most two
values of s, and the pieces have Σ x ≤ 7V/3 per s, ≤ 3V in case (i). With
K' = 3K + 4 this gives the claim. ∎

### Lemma 7 (sum over pairs of squarefull parts)
For every K ≥ 1, with f(a) := (1 + 2ω(a))(a/φ(a))^K,

  Σ* := Σ_{a, a' squarefull} f(a) f(a') · gcd(a, a')/(a a') < ∞.

*Proof.* Put ε = 1/10 and c = 3·2^K. Since 1 + 2ω(a) ≤ 3^{ω(a)} and
a/φ(a) ≤ 2^{ω(a)}, f(a) ≤ c^{ω(a)} = Π_{p | a} c ≤ C_ε a^ε with
C_ε = Π_{p < c^{1/ε}} c (for p ≥ c^{1/ε}, c ≤ p^ε). Use
gcd(a, a') ≤ Σ_{d | a, d | a'} d. Then
Σ* ≤ C_ε² Σ_{d ≥ 1} d (Σ_{a squarefull, d | a} a^{ε−1})².
Write d = s·q with s = Π_{p ∥ d} p and q = d/s (squarefull, coprime to s), and
d* = s²q, the least squarefull multiple of d. A squarefull multiple of d is
a = d*·t, where v_p(t) ≥ 0 is arbitrary for p | d and v_p(t) ∈ {0} ∪ [2, ∞)
for p ∤ d. So
Σ_{a squarefull, d | a} a^{ε−1} ≤ (d*)^{ε−1} Π_{p | d}(1 − p^{ε−1})^{−1}
Σ_{t squarefull} t^{ε−1} ≤ C'(d*)^{ε−1} d^ε,
because (1 − p^{−0.9})^{−1} ≤ 2.2, 2.2^{ω(d)} ≪ d^ε as above, and
Σ_{t squarefull} t^{−0.9} = Π_p (1 + p^{−1.8}/(1 − p^{−0.9})) < ∞. Hence the
d-term is ≤ C'² d^{1+2ε}(d*)^{2ε−2} = C'² s^{6ε−3} q^{4ε−1} = C'² s^{−2.4} q^{−0.6}.
Summing over squarefree s and squarefull q gives a finite product of
Σ_s s^{−2.4} < ∞ and Σ_{q squarefull} q^{−0.6} < ∞ (squarefull numbers have
counting function O(√y), so their Dirichlet series converges for σ > 1/2). ∎

### Proof of the Theorem
Let X be large, 1 ≤ H ≤ L and W(m) = {m+1, ..., m+H} for m ∈ [X, 2X). Every
W(m) lies in (X, 3X], and every n lies in at most H windows. Fix S_0 = L.

(B1) Windows containing some n with sqf(n) > L. By Lemma 1 with Y = 3X there
are at most H · 2ζ(3/2) · 3X · L^{-1/2} ≤ 16 H X/√L of them.

(B2) Windows containing some n with ω(n) > 3L. By Lemma 2 with Y = 3X and
T = 3L there are at most H · B · 3X (log 3X)^{e−1} (log X)^{−3} ≪ H X (log X)^{e−4}
≤ X/√L of them, for large X (e − 4 < −1.28 and H ≤ L).

(B3) Other windows that contain a repeat τ(n) = τ(n+h) with n, n+h ∈ W(m) and
1 ≤ h < H. Put a = sqf(n), a' = sqf(n+h), so a, a' ≤ L, and write n = ab,
n + h = a'b' with b, b' squarefree, gcd(a, b) = gcd(a', b') = 1. Then
τ(n) = τ(a)·2^{ω(b)} and τ(n+h) = τ(a')·2^{ω(b')}, so the repeat forces
τ(a')/τ(a) = 2^{κ} for an integer κ = κ(a, a') and

  ω(b) − ω(b') = κ(a, a'),     ω(b) ≤ ω(n) ≤ 3L,  ω(b') ≤ 3L.

Moreover g := gcd(a, a') divides (n + h) − n = h. Let M = lcm(a, a') ≤ L². By
the Chinese remainder theorem the conditions a | n, a' | n + h define one
class n ≡ n_0 (mod M), 0 ≤ n_0 < M. Writing n = n_0 + Mu, n ∈ (X, 3X] gives
u ∈ (X/M − 1, 3X/M] ⊂ (V, 4V] with V := X/M − 1 ≥ X^{1/2} (as X/M ≥ 4), and

  b = P_1(u) := (M/a) u + n_0/a,     b' = P_2(u) := (M/a') u + (n_0 + h)/a',

with coefficients ≤ L² + L ≤ X^{1/10} and
Δ = (M/a)(n_0+h)/a' − (M/a')(n_0/a) = Mh/(aa') = h/g ≠ 0. So, for fixed
(h, a, a'), the pairs in question number at most the N of Lemma 6 with
k = κ(a, a'). In Lemma 6, c_j | α_j | M, so 1 + ω(c_1) + ω(c_2) ≤
1 + 2ω(a) + 2ω(a') ≤ (1 + 2ω(a))(1 + 2ω(a')); and every prime factor of
m = (M/a)(M/a')(h/g) divides aa'h, so m/φ(m) ≤ (a/φ(a))(a'/φ(a'))(h/φ(h)).
With V ≤ X/M = X gcd(a, a')/(aa'), the number of pairs is at most

  C_6 f(a) f(a') (h/φ(h))^{K'} · X gcd(a, a')/(aa') / √L,

with f as in Lemma 7 (for K = K'). A pair (n, n+h) lies in at most H − h
windows. Summing over squarefull a, a' (Lemma 7) and over h < H (Lemma 4),

  #(B3) ≤ Σ_{1≤h<H} (H − h) C_6 Σ* (h/φ(h))^{K'} X/√L ≤ C_6 Σ* C_{K'} H² X/√L.

Every m outside (B1)–(B3) has τ(m+1), ..., τ(m+H) pairwise distinct. Adding up,
E_H(X) ≤ (16H + 1 + C_6Σ*C_{K'}H²) X/√L ≤ C H² X/√L. ∎

Corollary: if H = o(L^{1/4}), then H²/√L → 0 and E_H(X) = o(X).

## 5. What is NOT claimed

* Nothing about F(x) or the worst-case questions `erdos_945` and
  `erdos_945.variants.constant`. We do not resolve them. Henriksson's preprint
  (Zenodo 25479876, 21 Dec 2026) claims an affirmative answer with
  F(X) ≤ (660 log X/log log X)²; it is unrefereed and unchecked by us, so we
  say only that we know of no refereed resolution. Our theorem is about typical
  windows and is logically independent of that claim.
* Nothing about the upper side (typical windows that do contain a repeat):
  that is Kiral's Theorem 1.1 and Remark 1.2 and Yu's preprints. Not reproved
  or claimed here.
* The Tenenbaum-based pair count and its uniformity in h are not claimed as
  new (Kiral, Propositions 3.1 and 3.3; Tenenbaum's theorem itself). Lemma 6 is
  a routine generalisation of Kiral's reduction modulo 36 to arbitrary pairs
  of linear forms.
* No explicit constants, and no content at computable scales (§3).
* Novelty risk: I could not read the erdosproblems.com forum thread, which is
  excluded for agents. In the sources I did read (EPAD page and report, the two
  EPAD submissions, Plasma, Kiral's full text, the Yu records, Henriksson's
  record, Tao–Teräväinen, EPS I–III, OpenAlex and Zenodo searches), no
  statement that typical windows below L^{1/4} have no τ-repeat of any kind
  appears.

## 6. Illustration (computational, label (d); not used in the proof)

For X = 10^6, r(m) is the least H such that τ(m+1), ..., τ(m+H) are **not**
pairwise distinct, for each m ∈ [X, 2X). Its histogram is in
`data/first_repeat_X1000000.txt`, written by `code/first_repeat.c`
(smallest-prime-factor sieve). The independent checker
`code/check_first_repeat.py` recomputes τ with an additive divisor sieve, with
no factorisation, and compares the whole histogram. The reviewer's own
trial-division program `code/review/rev_hist.c` reproduces it line for line
(`data/review_hist_X1000000.txt`). At X = 10^6, L ≈ 2.6, so the asymptotics
say nothing quantitative here. The table only shows that the definitions and
code agree.

Result (all programs agree): r(m) = 2, 3, ..., 12 for 100379, 198451, 230020,
206024, 140450, 80768, 33678, 8437, 1638, 145 and 10 values of m, which sums to
10^6. So the share of windows of length H with no repeat is 0.900 (H=2),
0.701 (H=3), 0.471 (H=4), 0.265 (H=5), 0.125 (H=6), 0.044 (H=7), 0.010 (H=8),
and 0 from H = 12 on. That is consistent with a(12) = 16023339 > 2·10^6 from
the EPAD report.

The second reviewer's checker `code/review/rev2_check.c` (a fourth method, a
cofactor sieve) also reproduces the histogram and finds that the extension
beyond Kiral's class is not empty at this X: of the 8,105,300 equal-τ pairs
(n, n+h) with h < 64 in (X, 2X+64], 1,958,987 (24%) involve a non-squarefree
number, and 27,988 of the 100,379 windows of length 2 with a repeat contain only
such collisions (`data/review2_check_X1000000.txt`). Illustration only.

Commands (from this folder; numpy is needed for the checker):

```
gcc -O2 -o first_repeat code/first_repeat.c
./first_repeat 1000000 > data/first_repeat_X1000000.txt
python3 code/check_first_repeat.py data/first_repeat_X1000000.txt
```
Expected last line of the checker: `CERTIFICATE OK` (checked 28 Dec 2026, about
1 minute, under 400 MB).

## 7. Sanity check of the algebra in Lemma 6 and (B3) (not a proof)

`code/check_lemma6.py AMAX X NR HMAX` does two things.
1. For every pair of forms α_j u + β_j with 1 ≤ α_j ≤ AMAX, |β_j| ≤ AMAX,
   Δ ≠ 0, it builds S_1, S_2 exactly as in Lemma 6 and checks: primitivity,
   det = ±Δ/(c_1c_2), disc(S_1S_2) = det², no fixed divisor at 2 or 3,
   ρ_0(p) ≤ 1 for every p | det, γ_j | 2α_j, ρ_0(p) ≤ 1 for every p | βD,
   Tenenbaum's factor βD/φ_0(βD) ≤ 4(α_1/φ(α_1))(α_2/φ(α_2))(|Δ|/φ(|Δ|))
   (Step 3), and (on sample u) that the ω-difference moves only inside the
   window allowed by Steps 1–2. As a control it counts the systems where
   βD/φ_0(βD) > |Δ|/φ(|Δ|), i.e. where the v2 misquotation would have mattered.
2. For every n ∈ (X, X+NR] and 1 ≤ h < HMAX with τ(n) = τ(n+h), it checks
   gcd(a, a') | h, the CRT parametrisation P_1(u) = n/a, P_2(u) = (n+h)/a',
   Δ = h/gcd(a, a'), and ω(n/a) − ω((n+h)/a') = log_2(τ(a')/τ(a)).

Run (sympy needed): `python3 code/check_lemma6.py 16 1000000 100000 20 > data/check_lemma6_output.txt`.
Output in `data/check_lemma6_output.txt`; expected last line `CHECK OK`. Rerun on
28 Dec 2026 after the v3 change (about 2 minutes of CPU): 276,864 pairs of forms,
340,848 derived systems, 239,479 equal-τ pairs, 0 failures; the control count is
247,544.
The second reviewer's independent script `code/review/rev2_lemma6.py 12`
checks the same Step 3 inequalities on all 88,992 pairs of forms with
α_j ≤ 12, |β_j| ≤ 12 (`data/review2_lemma6_A12.txt`, 0 failures; the β factor
exceeds |Δ|/φ(|Δ|) in 76,328 derived systems, by a ratio up to 3.75).

## 8. Version history

* v1 (28 Dec 2026): bound C X (H² log L + 1)/√L. The log L came from a union
  bound over the ≈ 2 log_2 S_0 possible values of δ(a') − δ(a), where
  δ(a) = v_2(τ(a)) − ω(a), with S_0 = H²L. Its Proposition 6 handled the
  shift-h pair (n, n+h) with a 2-adic split by v_2(n) or v_2(n+h).
* v2: counts jointly over the squarefull parts (a, a') (first review, fix 5),
  which removes the log L; Lemma 6 replaces Proposition 6; context and credits
  updated (first review, fixes 1–4): Kiral's Proposition 3.3, Henriksson's
  claim, Yu's record 24739790, and the asymptotic-only scale.
* v3 (this file), after the second review: Lemma 5 now quotes Tenenbaum's
  factor (βD/φ_0(βD))^K with β the leading coefficient (v2 dropped β); Lemma 6,
  Step 3 bounds it by 4(m/φ(m))^3, so K' = 3K + 4; `code/check_lemma6.py` now
  checks this bound; EPS IV, the EPAD attempt dates and verdicts, and the
  finite-X share of non-squarefree collisions are added; the example
  "n = 8b, ω(b') = ω(b) + 1" in §2 is corrected to "+ 2"; absolute paths in
  the commands are replaced by paths relative to this folder. The theorem is
  unchanged.

## 9. How to check the proof

1. Compare Lemma 5 with Tenenbaum's Théorème 1 (arXiv:1710.04877): irreducible,
   pairwise coprime, no fixed prime divisor of Q, x ≥ c_0‖Q‖, x^{1/2} ≤ y ≤ x,
   1 ≤ k_j ≤ 4 log log x, the factor (βD/φ_0(βD))^K with β the leading
   coefficient of Q, constants depending only on δ, R, r, g.
2. Lemma 6: the content step (1 + ω(c_1) + ω(c_2) values), the parity split
   when 2 is a fixed divisor (primitivity of T_i, T_{i'}, determinant ±Δ_R),
   ρ_0(p) ≤ 1 for p | γ_1γ_2Δ_S, the bound βD/φ_0(βD) ≤ 4(m/φ(m))^3, the
   choice of M_j and the bound on e^{M}.
3. (B3): τ(n) = τ(a)2^{ω(b)}, gcd(a, a') | h, the CRT class mod lcm(a, a'),
   Δ = h/gcd(a, a'), and the bounds on contents and m/φ(m).
4. Lemma 7: the convergence of Σ* (exponents s^{−2.4} q^{−0.6} with ε = 1/10).
5. Bookkeeping (B1)–(B3) with S_0 = L.

PARTIAL: for all large X and 1 ≤ H ≤ log log X, all but O(X·H²/√L) integers m ∈ [X,2X) (L = log log X) have τ(m+1),…,τ(m+H) pairwise distinct; hence typical windows of length o(L^{1/4}) contain no repeated divisor count of any kind (label (b), modulo Tenenbaum 2018, Théorème 1). This extends Kiral's Proposition 3.3 (squarefree pairs with equal ω) to all τ-collisions at no loss. Purely asymptotic (L^{1/4} < 2 for X < e^{e^16}). Says nothing about the worst-case F(x).
