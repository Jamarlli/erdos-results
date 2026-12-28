# Erdős #388 — adversarial review (2026-12-28)

Claim reviewed: for k ∈ {32, 36, 40} and every integer x ≥ 1, P_k(x)+1 = x(x+1)…(x+k−1)+1 is not a square;
hence P_k(x) = y(y+1)(y+2)(y+3) has no positive solution and the Formal Conjectures set of #388 has no
element with (k₁,k₂) = (32,4), (36,4), (40,4).

Overall verdict: **accept**. Two small fixes to the write-up are listed at the end. Neither changes the mathematics.

## 1. Independent re-computation (written before reading the author's code)

All runs went through `herramientas/calc.sh`. The code is in `code/review/` and the logs are `data/review_*`.

- `code/review/rcheck.py` (Python, gmpy2 + sympy; it shares no code with `solve.py` or `check.py`):
  - It rebuilds F(X) = ∏_{i≤m}(X²−(2i−1)²) + 2^k and checks F(2x+k−1) = 4^m(P_k(x)+1) at sample x.
  - It recomputes G, D, Q, S by a top-down coefficient recursion over Fractions and asserts that they equal the certificate header (D = 1, deg S = m−2).
  - It checks X₁ = 2·xmax + k + 1, so the j-side starts exactly at x = xmax+1, with no gap and no overlap.
  - It proves the five conditions Q, Q′, F, σS = −S and QS′−SQ′ > 0 on [X₁,∞) by a different method from the author's Sturm sequences: after the Taylor shift X = X₁+u, every coefficient is positive. This held for all five polynomials, for every k tested.
  - It checks Q(X₁) > J and H_{−J}(X₁) < 0, i.e. |φ(X₁)| < J.
  - It checks that line t carries j = −t for t = 1..J−1, with nothing missing and no trailing data.
  - For each line it checks either H_j(X₁) < 0 (an "L" line) or that H_j(n) and H_j(n+1) are nonzero with opposite signs and n ≥ X₁.
  - Results: k=32: 10 343 brackets + 2 L, OK. k=36: 128 835 + 2, OK. k=40: 1 987 518 + 2, OK (78 s). Controls k=6, 8, 28 also OK. Logs: `data/review_rcheck_small.log`, `data/review_rcheck_k36.log`, `data/review_rcheck_k40.log`.
  - Mutation test (k=28): shifting the j=−1 bracket by 5, deleting the j=−100 line, or lowering J by 200 is rejected each time.
- `code/review/rsieve.c` (own C search, 64 primes 6007..6553, which differ from both of the author's prime sets; 0 counts as a square):
  - k=6 on [1,10⁵] returns exactly x = 2. k=4 returns every x. k=8 on [1,10⁷] returns nothing.
  - k=32 on [1,10⁹], k=36 on [1,2·10¹⁰] and k=40 on [1,4·10¹¹] (4 chunks): **survivors = 0** everywhere. Logs: `data/review_rsieve_controls.log`, `data/review_rsieve_k36.log`, `data/review_rsieve_k40.log`.
- `code/review/rrunge.py`: Runge cutoffs in both variables. Pintér's a₀ for ℓ = 10, 14, 18, 22 (20 277; 20 606 984; 153 119 304 152; 452 420 485 347 121) is reproduced exactly in his variable a, and equals ⌈(X₀−k+1)/2⌉ for the author's X₀. For k = 32, 36, 40 the stated X₀ is confirmed indirectly: the j = −1 bracket is n = X₀−1, H_{−1} = −(2Q−1+S), and rcheck verifies the sign change. sympy root isolation for k ≥ 32 was too slow and was stopped.

## 2. Proof check

- Lemma 1: the identity y(y+1)(y+2)(y+3) = (y²+3y+1)² − 1 is correct. In the formal set, x = m₁+1 ≥ 1 and y = m₂+1 ≥ 1. The orientation (the k₁-block is the lower one) does not matter, because the claim excludes every positive solution.
- Setup: pairing x+i with x+k−1−i gives P_k = 4^{−m}∏(X²−(2i−1)²). Correct.
- Lemma 2, σ = −1 (the only case used):
  - The implicit derivative t′ = (S′−2Q′t)/(2(t+Q)) is correct.
  - From √(Q²+S) < Q we get |φ| > |S|/(2Q), and with Q′ > 0 this gives S′−2Q′φ > (QS′−SQ′)/Q > 0. So φ is increasing and negative.
  - φ(X) ∈ [φ(X₁), 0), so j ∈ {−1,…,−(J−1)}. j ≠ 0 because S ≠ 0.
  - Q(X)+j ≥ Q(X₁)−J > 0 by Q′ > 0, so part 3 applies.
  - A bracket (n, n+1) puts φ(n) < j < φ(n+1) strictly, so no integer X ≥ X₁ has φ(X) = j. An L line gives φ(X₁) > j and so φ > j throughout.
  - No gap found. The σ = +1 branch is not used for k = 32, 36, 40 and was not checked in detail.
- Search side: X < X₁ ⟺ x ≤ xmax. Three searches that share no code (the author's two and mine), with disjoint prime sets, find no survivors.

Nothing broke. Labels: Lemmas 1 and 2 are (a); the Theorem is (d) and is now confirmed by a third, independent checker and search.

## 3. Novelty

- EPAD /problem/388 lists four attempts: the site's own write-up (Jul 27 2026; general finiteness, no (k,4) classification, cites neither Abe nor Wada), 63bbxp (Beltran, search with product ≤ 10⁸⁰), pe4p8w (backlands420, product ≤ 10⁵⁵), and by69ks (Martini, Lean; ten small pairs). All of them were re-fetched today. None treats P_k+1 = □ or any (k,4) with k ≥ 30, and a search to 10⁸⁰ reaches only x ≲ 80 for k = 40.
- The EPAD ledger has only the Jul 27 entry. The Plasma page shows `claim: none`, and teorth lists the problem as open.
- Literature: Abe 2000 covers even k ≤ 16 and Wada 2003 covers even k = 18..28 (Project Euclid / KAKEN records). Pintér's Dec 2026 preprint gives the method and the cutoffs for ℓ ≤ 22 but no search for ℓ ≥ 30. Tengely–Ulas 1809.04304 treats a different equation. arXiv API and web searches (author Pintér/Hajdu, "consecutive integers" with square/Runge, x(x+1)…(x+n)+1 = y² with n = 29..39) found nothing for k ≥ 30.
- I found no prior or pending result for k = 32, 36, 40. The proviso stands: Pintér is publishing on this right now, so arXiv must be rechecked on the day of submission.

## 4. Is it substantive?

Yes, but modest. It settles three infinite families (k,4) completely, extending the Abe/Wada range from k ≤ 28 to k = 32, 36, 40, with a rigorous, checkable certificate. The method itself is classical: Runge's argument plus a monotone "j-bracket" refinement that avoids searching up to X₀ ≈ 10¹⁵. A referee will see it as a correct but incremental partial result, and will note that k = 30, 34, 38 (k ≡ 2 mod 4) are skipped. The write-up says so openly (NOTES §5). It does not touch the finiteness question.

## 5. Required fixes (presentation only)

1. Claim 5 says the X₀ values "match Pintér's table". State the conversion: Pintér's a₀ = ⌈(X₀ − k + 1)/2⌉ (checked for ℓ = 10, 14, 18, 22, `data/review_runge.log`). Otherwise a reader comparing X₀ = 40 563 with a₀ = 20 277 sees a mismatch.
2. In the submission text, say plainly that k = 30, 34, 38 remain open for (k,4), so the gap between 28 and 40 is not mistaken for a complete range. Also mention that Wada 2003 was checked only through its abstract (Crossref/Project Euclid), not the full text.
