# Erdős #388 — scout notes (batch 2, 2026-12-28)

## Already done (do not replay)
- EPAD write-up (Jul 27, 2026, /day/388-consecutive-product-equality): finiteness for fixed unequal pairs, fixed ratio; uniformity open.
- by69ks (Martini, Lean): exact solution sets for (6,3),(6,4),(8,4),(9,3),(10,5),(12,4),(12,6),(14,7),(8,6),(12,8) — all from literature.
- pe4p8w (backlands420): search to product 1e55; 63bbxp (Beltran): search to 1e80. Only 8..14 = 63..66.
- Pintér, arXiv 2612.14525 (5,4) and 2612.14536 (7,4): solved completely.
- Saradha–Shorey 1990: P_k = P_{2k} never (covers (8,4)).
- Abe, Proc. Japan Acad. 76 (2000) 16–17: x(x+1)...(x+n)+1 = y^2 solved for odd n <= 15,
  i.e. P_k(x)+1 = square for even k <= 16.

## Opportunity
(k1,4) with k1 even is exactly "P_{k1}(x)+1 is a square" because P_4(y)+1 = (y^2+3y+1)^2.
With X = 2x+k-1, F(X) = prod_{j<=k/2}(X^2-(2j-1)^2) + 2^k must be a square; Runge (polynomial part G of sqrt F,
F = G^2 + R, deg R < k/2) bounds X, then exhaustive check. New range: k1 = 18..32 (and beyond if bounds allow).

## Probe (code/runge_probe.py, < 1 min)
Rough Runge bound log10 X0: k=20: 6.1, 24: 7.8, 28: 9.5, 32: 11.3, 36: 13.2 (k = 0 mod 4, deg R = k/2-2);
k = 2 mod 4 has deg R = k/2-1 and much worse bounds (k=18: 15.7, k=22: 19.8) -> needs the j-trick
(j(2DG+j) = D^2 R, enumerate j for large X, brute force small X).
These are estimates from the leading coefficient only, not proofs.

---------------------------------------------------------------------------------------------------

# Attack (2026-12-28): the pairs (32,4), (36,4), (40,4)

## 1. Statement

Formal Conjectures, `FormalConjectures/ErdosProblems/388.lean` (verbatim):

```lean
theorem erdos_388 :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite
```
plus `erdos_388.variants.classification` (determine that set exactly) and `erdos_388.variants.general`
(a·P = b·P', lengths > 2). The project's problem summary ("finitely often, and can all cases be classified")
and the Plasma page (statement, status open, no claims, "Progress: not yet compiled") say the same thing.
No mismatch. Note m₁, m₂ ≥ 0, so every factor is ≥ 1; the k₁-block is the lower one.

Notation: P_k(x) = x(x+1)...(x+k-1). A solution of the formal set with k₂ = 4 and k₁ = k is
P_k(x) = P_4(y) with x = m₁+1 ≥ 1, y = m₂+1.

## 2. What was known (checked 2026-12-28)

- **Abe**, Proc. Japan Acad. Ser. A 76 (2000) 16–17, doi:10.3792/pjaa.76.16: x(x+1)...(x+n)+1 = y² for odd n ≤ 15,
  i.e. P_k(x)+1 = square for even k ≤ 16. Only k = 4 (always) and k = 6 (x = 2, 71²) have positive solutions.
- **Wada**, Proc. Japan Acad. Ser. A 79 (2003) 99–100, doi:10.3792/pjaa.79.99: the same equation for odd
  17 ≤ n ≤ 27 (even k = 18,...,28): "no integer solution" (abstract, via Crossref).
  **This already covers the scout's targets k = 18..28; they are NOT new.**
- **Pintér**, arXiv 2612.14525 (Dec 2026), Proposition "even lengths": for s ∈ {2,4} and even 2m > s, the equation
  P_s(b) = P_{2m}(a) "can be determined by an elementary finite search" (Runge / consecutive squares). He tabulates
  the cutoffs a₀ for ℓ = 10, 14, 18, 22 only (20 277; 20 606 984; 153 119 304 152; 452 420 485 347 121) and
  redoes P_4 = P_6. He does not carry out the search for any ℓ ≥ 30. (Source saved in data/refs/.)
  Pintér arXiv 2612.14536 solves (7,4) and (7,2) by genus-3 curves.
- **Hughes**, Zenodo 10.5281/zenodo.24999794 (Dec 2026, unrefereed, AI-assisted, Lean): denominators of the
  truncated square root of F_{2r}, and a re-classification of k = 2,...,16, 20, 24 (all inside Abe/Wada).
- Bilu–Kulkarni–Sury, Acta Arith. 113 (2004): effective finiteness for P_m(x)+r = y^n; no explicit k ≥ 30.
- OpenAlex lists only Guy's UPINT and Hughes as citing Wada; Abe is cited by Wada, Bilu–Kulkarni–Sury, Hughes.
  arXiv API searches found nothing newer on this equation.
- EPAD page for #388: the site's own write-up (Jul 27 2026: fixed-pair finiteness, uniformity open) and three
  PARTIAL submissions: by69ks (Martini; Lean; ten small pairs, none with k ≥ 18 against 4), pe4p8w (backlands420;
  all lengths, common product ≤ 1e55), 63bbxp (Beltran; product ≤ 1e80). For (40,4), product ≤ 1e80 means
  only x ≲ 80, so these searches do not settle any (k,4) with k ≥ 30. Yi Yu (Zenodo 25014745, 25108161):
  search m₂ ≤ 1e7, k₂ ≤ 60; ratios 3:2, 4:3, 5:3, 5:4 excluded — not (k,4) for k ≥ 30.
  (Submission pages saved in data/refs/epad/.)
- Plasma wiki: no claims.

So the first open cases of P_k(x)+1 = □ (even k) are k = 30, 32, 34, ...

## 3. New result

**Theorem.** For k ∈ {32, 36, 40}, P_k(x)+1 is not a perfect square for any integer x ≥ 1.

**Corollary (#388).** For k ∈ {32, 36, 40} the equation x(x+1)...(x+k-1) = y(y+1)(y+2)(y+3) has no solution in
positive integers. Hence the formal set of #388 contains no element with (k₁,k₂) = (32,4), (36,4) or (40,4)
(disjoint or not).

Labels: Lemma 1 and Lemma 2 below are (a); the Theorem is (d) (Lemma 2 + computation with certificates and
independent checkers); the Corollary follows from the Theorem by Lemma 1, (a).

### Lemma 1 (a). If x, y ≥ 1 and P_k(x) = P_4(y), then P_k(x)+1 = (y²+3y+1)².
Proof: y(y+1)(y+2)(y+3) = (y²+3y)(y²+3y+2) = (y²+3y+1)² − 1. ∎
(Only this direction is used; the converse would also need 4z+5 to be a square.)

### Setup. Let k = 2m, X = 2x+k−1. Then
P_k(x) = 2^{−k} ∏_{i=1}^{m} (X² − (2i−1)²), so F(X) := ∏_{i=1}^{m}(X²−(2i−1)²) + 2^k = 4^m (P_k(x)+1).
P_k(x)+1 is a square iff F(X) is a square; if F(X) = W² (W ≥ 0) then W = 2^m z is an integer.
Let G ∈ Q[X] be the polynomial part of √F at infinity (monic, degree m; coefficients fixed by making F − G²
have degree < m), D the least common denominator of G, Q = D·G ∈ Z[X], S = D²F − Q² ∈ Z[X], deg S < m.
For k = 32, 36, 40 one finds D = 1, deg S = m − 2, and S < 0 for large X (σ = −1).

### Lemma 2 (a). Let X₁ be an integer and σ ∈ {±1} such that on [X₁, ∞):
Q > 0, Q' > 0, F > 0, σS > 0, and
  (σ = +1) 4Q(Q'S − QS') − SS' > 0,   resp.   (σ = −1) QS' − SQ' > 0.
Let φ(X) = √(Q² + S) − Q and H_j(X) = j² + 2jQ(X) − S(X). Then:
1. φ is strictly monotone on [X₁, ∞) and σφ > 0 there (so |φ(X)| ≤ |φ(X₁)| for X ≥ X₁).
2. If an integer X ≥ X₁ has F(X) a square, then j := φ(X) is a nonzero integer with H_j(X) = 0 and |j| ≤ |φ(X₁)|.
3. If Q(X) + j > 0, then H_j(X) < 0 ⟺ φ(X) > j.

Proof. (2) If F(X) = W², V := DW is a nonnegative integer with V² = Q² + S, so φ(X) = V − Q ∈ Z, and
(Q+j)² = V² gives H_j(X) = 0. j ≠ 0 because S(X) ≠ 0. (3) Q+j > 0 and √(Q²+S) ≥ 0, so
φ > j ⟺ √(Q²+S) > Q+j ⟺ Q²+S > (Q+j)² ⟺ H_j < 0.
(1) t = φ(X) satisfies t² + 2Qt − S = 0, so t' = (S' − 2Q't) / (2(t+Q)) with t+Q = √(Q²+S) > 0.
σ = +1: S > 0 gives φ > 0, and √(Q²+S) < Q + S/(2Q), hence φ = S/(Q+√(Q²+S)) > 2QS/(4Q²+S). With Q' > 0,
S' − 2Q'φ < S' − 4QQ'S/(4Q²+S) = −[4Q(Q'S − QS') − SS'] / (4Q²+S) < 0, so φ' < 0.
σ = −1: S < 0 gives φ < 0 and Q + √(Q²+S) < 2Q, hence |φ| > |S|/(2Q). Then
S' − 2Q'φ = S' + 2Q'|φ| > S' + Q'|S|/Q = (QS' − SQ')/Q > 0, so φ' > 0. ∎

**Consequence.** Put J = ⌊|φ(X₁)|⌋ + 1 (any integer with |φ(X₁)| < J and Q(X₁) > J works; the code uses a slightly
larger J and checks both inequalities exactly via the sign of H_{σJ}(X₁)). By Lemma 2, no integer X ≥ X₁ makes
F(X) a square as soon as, for every t = 1, ..., J−1 and j = σt, either
(i) H_j(X₁) has the sign meaning φ(X₁) is already on the 0-side of j (σ = −1: H_j(X₁) < 0), or
(ii) there is an integer n ≥ X₁ with H_j(n), H_j(n+1) nonzero and of opposite signs.
In case (ii) φ(n) and φ(n+1) lie strictly on opposite sides of j, and by monotonicity no integer X ≥ X₁ has
φ(X) = j. Case (i) is the same with the root to the left of X₁. Q(X) + j > 0 holds since Q(X) ≥ Q(X₁) > J.
The range x ≤ xmax (i.e. odd X < X₁ = 2·xmax + k + 1) is done by direct search.

### Computation (d)

| k | D | deg S | Runge cutoff X₀ (exact, for comparison) | xmax (search) | X₁ | J |
|---|---|---|---|---|---|---|
| 32 | 1 | 14 | 203 405 976 083 | 10⁹ | 2 000 000 033 | 10 346 |
| 36 | 1 | 16 | 14 357 472 036 797 | 2·10¹⁰ | 40 000 000 037 | 128 838 |
| 40 | 1 | 18 | 1 127 835 104 179 071 | 4·10¹¹ | 800 000 000 041 | 1 987 521 |

(X₀ is the classical Runge cutoff: for X ≥ X₀, 0 < |S| < 2Q − 1, so D²F lies strictly between consecutive
squares; computed by code/runge.py with PARI roots and exact Sturm checks. The method above avoids searching up
to X₀: the j-side replaces [X₁, X₀] by J − 1 exact bracket checks. For k = 32 the bracket of j = −1 is at
n = 203 405 976 082 = X₀ − 1, as it should be.)

Certificates and logs, all in `data/`:
- `k<k>_jside.txt.gz`: header (k, D, xmax, X₁, σ, J, coefficient lists of Q and S, low → high), then one line
  per t = 1..J−1: `j n` (bracket n) or `j L` (case (i)).
- `k<k>_solve.log`, `k<k>_check.log`: primary run and independent check of the j-side.
- `k<k>_sieve.log`, `k<k>_checksieve.log`, `k<k>_surv.log`: the two independent searches of 1 ≤ x ≤ xmax and the
  exact test of every survivor.

Programs (`code/`):
- `runge.py` — Q, S, D by coefficient recursion (sympy), Runge cutoff X₀ (PARI polrootsreal + polsturm).
- `solve.py` — j-side: checks the five sign conditions with PARI `polsturm`, finds each bracket from a float
  guess plus exact (gmpy2) signs and galloping/bisection, writes the certificate.
- `check.py` — **independent checker**, plain Python integers only (no sympy/PARI/gmpy2): rebuilds F, Q, S, D
  by a different method (power-series square root of t^{2m}F(1/t)), compares with the certificate, proves the
  five conditions on [X₁, ∞) with its own Sturm-sequence code, re-checks J, and re-evaluates every bracket
  exactly. It requires line i to carry j = σ(i+1), so it also checks completeness.
- `sieve.c` — search of x ∈ [1, xmax]: P_k(x)+1 must be a square mod 56 primes p > 10k (8 bitset patterns of
  two primes each + 40 primes); survivors printed.
- `check_sieve.c` — **independent search**, written separately: works with F(X) over odd X, 64 other primes
  (3001..3533), one prime per bitset pattern, squares from a table of t² mod p instead of Euler's criterion.
- `verify_surv.py` — exact `isqrt` test of every survivor of either search.
- `run_k.sh k xmax [chunks]` — whole pipeline for one k.

**Controls** (same pipeline, all reproduced): k = 4: every x survives both searches (P_4(x)+1 is always a
square). k = 6, xmax = 100: both searches return exactly x = 2 and `verify_surv` confirms P_6(2)+1 = 71²;
the j-side, if started below that point (`solve.py 6 0` or `6 1`), stops with `('SOLUTION?', -7, 9)`, i.e. it
detects X = 9 (x = 2) with j = −7 (this run overwrites data/k6_jside.txt.gz; restore it afterwards with
`solve.py 6 100`). k = 8, 10, 12, 14, 16, 20, 24, 28: complete runs, no solution
(Abe and Wada's results for those k). Logs: data/k6_*, ..., data/k28_*.

## 4. How to check

```
cd code
PY=python3   # solve.py needs gmpy2, numpy, sympy, cypari2; check.py needs plain Python only
gcc -O2 -march=native -o sieve sieve.c; gcc -O2 -march=native -o check_sieve check_sieve.c
$PY check.py 32            # expect "k=32: certificate OK. D=1, X1=2000000033, sigma=-1, J=10346, ..."
$PY check.py 36            # expect "k=36: certificate OK. D=1, X1=40000000037, sigma=-1, J=128838, ..."
for p in 0 1 2 3; do $PY check.py 40 $p 4; done   # expect 4 lines "part p/4 OK", ~5 min each here
./check_sieve 32 1 1000000000            # expect "... survivors=0"
./check_sieve 36 1 20000000000           # expect "... survivors=0" (~1-2 min)
for c in 0 1 2 3 4 5 6 7; do ./check_sieve 40 $((c*50000000000+1)) $(((c+1)*50000000000)); done  # 8 x survivors=0, ~2-4 min each
```
Survivor counts: every run of `sieve` and `check_sieve` for k = 32, 36, 40 reported `survivors=0`
(see the logs), so `verify_surv.py` had nothing to test there.

## 5. What is not claimed

- Nothing about #388 as a whole: finiteness and the classification stay open. This settles three more infinite
  families (k,4) completely.
- k = 30, 34, 38 (k ≡ 2 mod 4): there deg S = m − 1 and |φ| decays only like 1/X; the cutoffs are
  X₀ ≈ 4.6·10²², 2.9·10²⁷, 2.8·10³¹, and this method would need ≈ √X₀ work on each side. Not done.
- k = 44, 48 (X₀ ≈ 9.8·10¹⁶, 9.2·10¹⁸): same method works but needs ≈ 10¹² search + 10⁸ exact brackets. Not done.
- No claim about (k,2) (MacLeod–Barrodale), though the same code with c = 4 would apply.

## 6. Run record (2026-12-28, jetway, heavily loaded machine, all through herramientas/calc.sh)

- k = 32: solve + check + both searches, 17 s. J − 1 = 10 345 brackets, all certified; searches: 0 survivors.
- k = 36: 2 min 49 s. J − 1 = 128 837 brackets certified; searches (4 chunks each): 0 survivors.
- k = 40: solve.py 9 min; check.py in 4 parts (~5 min each), all "OK"; searches 8 chunks of 5·10¹⁰ each
  (≈ 3–4 min per chunk for both programs): 0 survivors in all 16 runs.
- Sturm routine of check.py unit-tested on small polynomials with roots inside/outside the interval and a double root.

## 7. Compute requests (not run)

- k = 44 and 48 (k ≡ 0 mod 4): same pipeline. k = 44: xmax = 5·10¹² (both searches ≈ 2·5·10¹² x at ~1 ns/x,
  ≈ 3 h, embarrassingly parallel in x-chunks) and then J ≈ 10⁸ exact brackets (solve.py ≈ 8 h single core here,
  check.py the same; both split by j-range). k = 48: X₀ ≈ 9.2·10¹⁸, xmax = 10¹⁴ gives J ≈ 2·10⁹: needs a C
  bracket finder with certified floating-point signs.
- k = 30 (first open case): deg S = m − 1, X₀ ≈ 4.6·10²². Balanced split X₁ ≈ 2·10¹¹ leaves J ≈ 2·10¹¹ brackets:
  out of reach of exact Python; needs a C bracket finder (long double / __float128 with a rigorous error bound,
  exact fallback) — on the order of 10⁵ core-seconds.

PARTIAL: for k = 32, 36, 40, P_k(x)+1 is never a square (x ≥ 1), so x(x+1)...(x+k-1) = y(y+1)(y+2)(y+3) has no positive solution and the pairs (32,4), (36,4), (40,4) contribute nothing to Erdős #388 (label (d): Runge/j-bracket certificate checked by an independent exact checker, plus two independent sieves; Abe 2000 and Wada 2003 had k ≤ 28).
