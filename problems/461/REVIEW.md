# Erdős #461 — referee report (adversarial review of the 2026-12-28 PARTIAL)

Referee code: `code/review/` (rcheck.py, rbonf.py, rstruct.py, rallm.py, rfull.py, rshift.py, rbase.py, rkak.c).
I wrote all of it from scratch and reused none of the attacker's search or check code.
All outputs: `data/review_checks.txt`.

## Statement check (FC `ErdosProblems/461.lean`)
- `smoothComponent t n = (n.primeFactorsList.filter (· < t)).prod`: strict `p < t`, with multiplicity. `f n t` = card of the image over `Icc (n+1) (n+t)`. Theorem: `∃ c > 0, ∀ n t : ℕ, c·t ≤ f n t`.
- The attacker's checkers and mine both use primes `< t` and the window `[n+1, n+t]`. A certificate at t=2000 bounds c as stated. Edge cases t=0 and t=1 are trivial. n=0 is allowed and causes no problem.
- Plasma E0461: open, no claims, only the period reduction mod `M_t`. The local EPAD ledger has only the July report (f(n,500)=218). Web (read-only): seven submissions. The best ratios are Martini 6113/16000 = 0.3820625 and 771/2000, then Balsa 816/2000. Javi Lopez and DotCSV give conditional/structured `f ≫ t`.

## Verdicts

| # | claim | verdict |
|---|---|---|
| 0 | f(n,2000)=763 certificate | **holds** |
| 1 | c ≤ 0.3815, beats 0.3820625 | **holds** (as far as the opened sources go) |
| 2 | L1 | holds |
| 3 | L2 exact reduction | holds (elementary; the capacity half is also used by DotCSV) |
| 4 | L3 mass identity | holds |
| 5 | L4 averaging | holds (b) |
| 6 | L5 large sieve | holds (b); wording caveat |
| 7 | L6 asymptotic | holds (b) |
| 8 | L6' explicit tables | holds (all 11 numbers recomputed, including 10^7, which is absent from the data file) |
| 9 | t/√log t sketch | unclear (my heuristic count agrees on the order) |
| 10 | dead end 1 | holds after a repair (see below) |
| 11 | counting-LP dead end | unclear (no LP written) |
| 12 | optimised f/t and random means | holds (numbers); the fits mean little |
| 13 | annealed upper bounds | unclear: B_4, B_8 and √t recounts hold; the Problem K values have no saved configuration |
| 14 | structure of the t=2000 optimiser | **broken** (the random-n comparison is not like-for-like) |

## Details

**Certificate (0, 1).** rcheck.py takes n straight from `data/a2000_s5_n.txt`. It computes every p-adic valuation by sieving the residues `-(n+1) mod p^k` taken from the big integer, and compares exponent profiles, not products.
- Result: f = 763.
- Exact check at all 2000 positions: `s | m` and `gcd(m/s, primorial(<2000)) = 1`.
- My CRT (sympy) on `a2000_s5.txt` gives the same n.
- Negative controls: n±1 gives 764; n+7919 gives 1273; n+2000 gives 1260.
- Positive controls: f(55433,13)=7, f(360351,16)=9, f(2162151,17)=9, f(12252230,18)=10, f(0,13)=12. Brute force over a full period gives m(t) for t=3..7.
- Also confirmed: 87/200, 168/400 and 1617/4000.
- 763/2000 = 0.3815 < 0.3820625 is a 0.14 % improvement in the upper bound on c. It is a real certificate but says nothing about the open question.

**L1–L4.** I checked them line by line; all correct.
- L2 is the trivial two-sided capacity argument. Its negation ("for every K, inf B_K/t = 0") is the exact logical complement.
- L3: `∏_{p<t} p^{v_p(t!)} = t!/t^{[t prime]}`. The consequence follows with good positions bounded by `log(t/K)`.

**L5.** It is correct as an upper-bound sieve: Montgomery–Vaughan with `Q = √N/log N` gives `(2+o(1))N/log N` uniformly, and summing over d gives `2t·log(1/(1−θ))`.
- Wording caveat: "linearly many m have s ≥ t^θ only for θ < 0.393" means only that the method stops there. Nothing is proved for larger θ.
- `f ≥ t^{0.393}` is weaker than the Erdős–Graham `t/log t`.

**L6, L6'.** Bonferroni with `|S_d| ≥ ⌊t/d⌋` and `|S_d∩S_d'| ≤ ⌈t/lcm⌉` is valid for every n, and `d < t` gives `d | s_t(m)`.
- rbonf.py rebuilds a greedy family and recomputes the bound over all pairs. It reproduces 99, 367, 1348, 20135 and 186717, and the Problem K values 57, 256, 873, 12254, 112979 and 1043939.
- Consistency: the bounds lie below the annealed counts (164 ≥ 99 and 697 ≥ 367).

**Sketch (9).** I did a rough count: z-rough d in `[√t, A√t]`, average gcd ≈ `√log t/(2μ)`. Main term and pair term are both of order `t/√log t`. So the order is plausible, but the constant 0.24 and the sieve error terms are unchecked.

**Dead end 1 (10).** As written, `Σ_bad log s ≤ log M_t + C(B,2) log t` is **false** for s.
- Counterexample: one position can have `v_2(m) = 10^6`, so lcm(s) is not bounded by `M_t`.
- Repair: replace s by `g = gcd(m, M_t)`. L3 still holds for g, because terms with `p^k > t` vanish, and `B^g ≤ B^s`. After the repair the stated bound `√(2t(log K−3)/log t)` follows.

**Structure (14).** The counts are right: 602 positions with s ≥ t, 350 stacked, and unstacked bad rates of 34.2 % and 43.8 %. The comparison is wrong. In `subwin.py` the "random-bad%" column (70 %, 76 %) is averaged over **all** multiples, including stacked ones (`rnd += rb` runs before the `continue`). The optimiser column counts only unstacked multiples. Measured on 20 random n:

| p range | optimiser, unstacked | random, unstacked | optimiser, all multiples | random, all multiples |
|---|---|---|---|---|
| (44.7, 95.6] | 34.2 % | 44.8 % | 73.8 % | 70.5 % |
| (95.6, 204.5] | 43.8 % | 55.3 % | 83.8 % | 76.4 % |

So the like-for-like gain is about 10 points, not 35. Counting all multiples, the optimiser is worse than random. The phrase "far better than random" in NOTES §4 and §6.3 must be corrected.

**Problem K annealing (13).** `kakeya_long.txt` holds only summary lines. No residues were saved, and there is no t=400 line at all. My own 1–2 minute local search found 91 (0.2275t) at t=400 and 437 (0.2731t) at t=1600. That is consistent with the claimed 0.2125 and 0.2494 but does not confirm them. To make these bounds checkable, kakeya.c should write out the best residues.

## Novelty
- New: the certificate, the explicit Bonferroni tables, and the threshold/Problem K data.
- Not new, or nearly not new:
  - L2's capacity argument ("labels ≥ c0·t/4 occur ≤ 1+4/c0 times") is in DotCSV's submission.
  - Javi Lopez reduces to "≫ t integers with squarefree part ≫ t".
  - DotCSV already cites Green–Ruzsa arithmetic Kakeya, so the Kakeya diagnosis is not entirely new either.
- None of this moves #461: it stays open. The value is a PARTIAL worth at most the small-bound points.

## Fixes required before submission
1. NOTES §4 and §6.3, and claim 14: replace "34 % vs 70 %" and "44 % vs 76 %" with like-for-like numbers (34 vs 45, 44 vs 55), or fix `subwin.py` to average `rb` over unstacked multiples only.
2. Dead end 1: state it with `g(m) = gcd(m, M_t)`, not s(m).
3. L5: reword "only for θ < 0.393" as "the method gives linear counts only for θ < 0.393".
4. Make kakeya.c dump its configuration, and add the t=400 and 10^7 lines to the data files.

*(Added by the author after this review: all four fixes are applied; see NOTES.md §7.)*
