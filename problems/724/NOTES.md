# Erdős #724 — new lower bounds on N(n) for 119 orders 566 <= n <= 9805

## 1. Statement

Formal Conjectures, `FormalConjectures/ErdosProblems/724.lean`:

```lean
noncomputable def maxMOLS (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (LatinSquare n), #S = k ∧
    (S : Set (LatinSquare n)).Pairwise IsOrthogonal}

theorem erdos_724 :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * Real.sqrt (n : ℝ) ≤ (maxMOLS n : ℝ)
```

where `IsOrthogonal L M` means `(i,j) ↦ (L i j, M i j)` is injective. The file also records the
solved variants (Bose–Parker–Shrikhande f(n) >= 2 for n >= 7, Chowla–Erdős–Straus n^{1/91},
Wilson n^{1/17}, Beth n^{1/14.8}) and the textbook bound f(n) <= n-1.

Summary line (`abiertos.txt`): "Asks whether the largest number of mutually orthogonal Latin squares of
order n is >> n^{1/2}." Plasma E0724: same statement, status open, no claims. No mismatch. The only
convention difference: FC gives maxMOLS(n) = 1 for n <= 1, OEIS A001438 uses infinity; irrelevant here
(we only use N(0), N(1) through the trivial designs TD(k,0), TD(k,1), which exist for every k).
For n >= 2, maxMOLS(n) = N(n), the usual maximum number of MOLS of order n.

**What this note does not do.** It does not touch the asymptotic question f(n) >> n^{1/2}. It gives
improved explicit lower bounds f(n) >= k for specific orders n — the "values of f(n)" side of the problem,
the same kind of result as Balsa's N(478) >= 7 that EPAD verified.

## 2. What was known (checked 2026-12-28)

* EPAD page https://erdosproblemaday.com/problem/724: (i) EPAD working report (27 Jul 2026,
  /report/724): Lu's n^{10/143} bound, nine MOLS(108) re-verified, eleventh-row exclusion; no table of
  orders. (ii) David Balsa, submission iv7zuy (26 Dec 2026, VERIFIED): N(478) >= 7 from Wilson's
  construction with N(54) >= 8; claims only order 478.
* Plasma wiki E0724: no claims, "Known results: not yet compiled".
* teorth database: open; only a Lean formalization of an orthogonal pair of order 10.
* Tables and papers used as the published baseline:
  - Handbook of Combinatorial Designs, 2nd ed. (2007), Table 3.87, N(n) for n < 10000
    (SageMath transcription `MOLS_handbook_data.py`, which includes Dinitz's web updates N(60) >= 5,
    N(7968) >= 31). Copy: `data/sources/sage_MOLS_handbook_data.py.txt`.
  - Dukes–Ling, arXiv:1401.1466 (2014), Table 1: N(936), N(1144), N(1224) >= 8, N(5168), N(6800),
    N(9424) >= 16, N(7429), N(9367) >= 17 (three-factor product N(abc) >= min(N(a)+1, N(b), N(c))).
  - Janiszczak–Staszewski, J. Combin. Des. 27 (2019) (arXiv:1812.06886): N(35) >= 6, N(48) >= 10,
    N(63) >= 8, N(96) >= 8; they remark that Wilson's theorems give "more than 700 new improvements for
    N(n) where 100 <= n <= 10000" but **do not list them**.
  - Miller–Abel–Valkov–Fraser, Symmetry 16 (2024) 1678: Table 1 for n < 500 (we use it verbatim),
    and Theorem 4: N(567), N(936) >= 8, N(n) >= 10 for 16 orders in [622, 920]. They say "We include a
    few such improvements" — i.e. they did not propagate systematically above 500.
  - Abel–Janiszczak–Staszewski, arXiv:2412.00480 = Des. Codes Cryptogr. (2025),
    doi:10.1007/s10623-025-01629-5: N(54) >= 8, N(96) >= 10, N(108) >= 9. Both versions read; no
    consequences for other orders are stated.
  - Rosin, arXiv:2611.16299 (Nov 2026): 33 orders 22..494 improved (Table 1), plus N(n) >= 4 for
    n > 10 and N(n) >= 6 for n > 68. Only these; it does not propagate to larger orders (read the full
    LaTeX source). The Lean repo `innov8ion/mols-lower-bounds` formalizes the same 33 values only.
* Also checked, with nothing relevant: Abel, Australas. J. Combin. 40 (2008) (V(12,t) vectors: they
  give ITDs with holes of size t, so at most min(12, N(t)) <= 8 at orders 13t+1; none of our orders is
  affected), Bereg et al. arXiv:2612.06826 (permutation arrays up to n = 600, uses Rosin's MOLS only
  for M(n, n-1)), Dinitz's "New results" pages, arXiv/web searches for a post-2024 MOLS table.

## 3. Constructions used (all published)

TD(k, n) exists iff N(n) >= k-2. Statements as quoted in Miller et al. 2024, Section 4:

* **P (MacNeish product).** TD(k,a) and TD(k,b) give TD(k,ab): N(ab) >= min(N(a), N(b)).
* **C1 (Wilson 1974, Thm 2.3; "Construction 1").** If 0 <= r <= q and there exist TD(k+1, q),
  TD(k, r), TD(k, m), TD(k, m+1), then a TD(k, mq+r) exists:
  N(mq+r) >= min(N(q)-1, N(m), N(m+1), N(r)).
* **C2 (Wilson 1974, Thm 2.4; "Construction 2").** If 0 <= r, s <= q and there exist TD(k+2, q),
  TD(k, r), TD(k, s), TD(k, m+x) for x = 0, 1, 2, then a TD(k, mq+r+s) exists.
* **T (Dukes–Ling 2014, Thm 2.2).** For a <= b <= c: N(abc) >= min(N(a)+1, N(b), N(c)).
  Used only to strengthen the baseline (Section 5); no claim below needs it.

The search also ran Constructions 3, 4, 6 of Miller et al. ("mode 1", with a conservative sufficient
condition for the required disjoint blocks). They give 90 further improvements that are **not claimed**,
because their hole conditions were not checked by hand.

## 4. The new result

**Theorem (label b).** For each of the 119 orders n in the table below, N(n) >= "new", which is larger
than the best published lower bound "published" that we could find. Each bound follows from one
application of P, C1 or C2 (witness given) to published inputs.

Rigorous modulo: Wilson 1974 Thms 2.3/2.4 and MacNeish's product (textbook, Handbook III.3), and the
input values: prime powers q (N(q) = q-1); Handbook 2007 / Miller et al. 2024 table values; N(48) >= 10
(Janiszczak–Staszewski 2019); N(108) >= 9 (Abel–Janiszczak–Staszewski; independently re-verified by the
EPAD July report); and the Rosin 2026 values N(54) >= 9, N(72) >= 8, N(80) >= 10, N(90) >= 8,
N(96) >= 11, N(144) >= 14, N(192) >= 9, N(288) >= 17, N(324) >= 11, N(442) >= 11.

**The Rosin inputs were re-verified by us (label d):** `code/verify_rosin_mols.py` (own code, not the
repository's `checkmols.py`) loads the ten MOLS files from github.com/Constructive-Codes/MOLS (SHA256
sums in `data/sources/rosin_mols_SHA256SUMS`; the files themselves are not in this folder) and checks Latin property and
pairwise orthogonality: all ten pass.

Tiers (novelty bookkeeping only, Section 5). **Correctness of every line rests solely on its
P/C1/C2 witness**; the tiers only record which inputs are needed, to argue that nobody could have
listed the value before. An independent P/C1/C2 closure (reviewer, `code/review/closure.c`) reproduces
all 119 values from the 2026 inputs.
* **tier 1 (100 orders):** the witness needs Rosin's Nov 2026 MOLS, and no P/C1/C2/T witness from the
  2024-era inputs reaches the value. For 99 of them, even C3/C4/C6 from the 2024-era inputs do not reach
  it. The exception is n = 3140: the 2024-era inputs give 9 only through `C4 107 29 14 23 14`, whose hole
  conditions we did not check, so we treat 3140 as needing Rosin's N(54) >= 9 (its witness
  `C1 53 59 13` gives min(57, 52, N(54), 12) = 8 with N(54) >= 8 and 9 with N(54) >= 9).
* **tier 2 (19 orders):** the witness uses only 2024-era inputs (N(54) >= 8, N(108) >= 9, ...), and the
  value is not reachable from the 2019-era inputs; nobody listed them (same situation as Balsa's 478).
  `code/check_tiers.py` evaluates each witness on 2024-era and 2026-era inputs and confirms both tiers.

Gains: +1 at 91 orders, +2 at 26, +3 at 1 (N(1248): 8 -> 11), +4 at 1 (N(2365): 9 -> 13).

### Worked examples (each one line of a published theorem)

* **N(584) >= 9** (published 7). 584 = 53·11 + 1. C1 with k = 11: TD(12, 11) (11 prime), TD(11, 1)
  trivial, TD(11, 53) (53 prime), TD(11, 54) (N(54) >= 9, Rosin). Hence TD(11, 584).
* **N(1248) >= 11** (published 8). 1248 = 13·96, N(13) = 12, N(96) >= 11 (Rosin): product.
* **N(2365) >= 13** (published 9). 2365 = 16·144 + 61, r = 61 <= q = 144. C1 with k = 15:
  TD(16, 144) (N(144) >= 14, Rosin), TD(15, 61) (61 prime), TD(15, 16), TD(15, 17) (prime powers).
* **N(6643) >= 17** (published 15). 6643 = 288·23 + 19. C1 with q = 23, m = 288, r = 19, k = 19:
  TD(20, 23), TD(19, 19) (N(19) = 18), TD(19, 288) (N(288) >= 17, Rosin), TD(19, 289) (289 = 17^2).
* **N(566) >= 7** (published 6, tier 2). 566 = 8·64 + 54. C1 with k = 9: TD(10, 64), TD(9, 54)
  (N(54) >= 8 suffices), TD(9, 8), TD(9, 9).

### Full list

Witness format: `P a b` (n = ab); `C1 m q r` (n = mq + r); `C2 m q r s` (n = mq + r + s).
Inputs of each line, with sources, are in `data/check2_report.tsv`.

| n | published | new | tier | witness |
|---|---|---|---|---|
| 566 | 6 | 7 | 2 (2024 inputs) | C1 8 64 54 |
| 584 | 7 | 9 | 1 (Rosin 2026) | C1 53 11 1 |
| 594 | 8 | 9 | 1 (Rosin 2026) | P 11 54 |
| 690 | 7 | 9 | 1 (Rosin 2026) | C1 53 13 1 |
| 698 | 7 | 8 | 2 (2024 inputs) | C1 53 13 9 |
| 700 | 8 | 9 | 1 (Rosin 2026) | C1 53 13 11 |
| 702 | 7 | 9 | 1 (Rosin 2026) | P 13 54 |
| 782 | 7 | 8 | 1 (Rosin 2026) | C1 71 11 1 |
| 790 | 7 | 8 | 1 (Rosin 2026) | C1 71 11 9 |
| 932 | 7 | 8 | 1 (Rosin 2026) | C1 71 13 9 |
| 933 | 7 | 8 | 1 (Rosin 2026) | C2 71 13 1 9 |
| 934 | 7 | 8 | 1 (Rosin 2026) | C1 71 13 11 |
| 1016 | 7 | 8 | 2 (2024 inputs) | C1 53 19 9 |
| 1018 | 7 | 9 | 1 (Rosin 2026) | C1 53 19 11 |
| 1020 | 7 | 9 | 1 (Rosin 2026) | C1 53 19 13 |
| 1026 | 7 | 9 | 1 (Rosin 2026) | P 19 54 |
| 1028 | 9 | 10 | 1 (Rosin 2026) | C1 79 13 1 |
| 1038 | 9 | 10 | 1 (Rosin 2026) | C1 79 13 11 |
| 1078 | 8 | 9 | 1 (Rosin 2026) | C1 16 64 54 |
| 1126 | 7 | 9 | 1 (Rosin 2026) | C1 16 67 54 |
| 1138 | 7 | 8 | 1 (Rosin 2026) | C2 71 16 1 1 |
| 1146 | 7 | 8 | 1 (Rosin 2026) | C2 71 16 1 9 |
| 1150 | 7 | 8 | 1 (Rosin 2026) | C2 71 16 1 13 |
| 1154 | 7 | 8 | 1 (Rosin 2026) | C2 71 16 9 9 |
| 1162 | 7 | 8 | 1 (Rosin 2026) | C2 71 16 13 13 |
| 1218 | 7 | 8 | 1 (Rosin 2026) | C1 71 17 11 |
| 1220 | 7 | 9 | 1 (Rosin 2026) | C1 53 23 1 |
| 1222 | 8 | 9 | 1 (Rosin 2026) | C1 16 73 54 |
| 1228 | 7 | 8 | 2 (2024 inputs) | C1 53 23 9 |
| 1230 | 7 | 9 | 1 (Rosin 2026) | C1 53 23 11 |
| 1236 | 7 | 9 | 1 (Rosin 2026) | C1 53 23 17 |
| 1238 | 7 | 9 | 1 (Rosin 2026) | C1 53 23 19 |
| 1240 | 7 | 8 | 1 (Rosin 2026) | C2 71 17 16 17 |
| 1242 | 8 | 9 | 1 (Rosin 2026) | P 23 54 |
| 1248 | 8 | 11 | 1 (Rosin 2026) | P 13 96 |
| 1266 | 9 | 10 | 1 (Rosin 2026) | C2 79 16 1 1 |
| 1318 | 8 | 9 | 1 (Rosin 2026) | C1 16 79 54 |
| 1326 | 7 | 9 | 1 (Rosin 2026) | C1 53 25 1 |
| 1336 | 8 | 9 | 1 (Rosin 2026) | C1 53 25 11 |
| 1342 | 8 | 9 | 1 (Rosin 2026) | C1 53 25 17 |
| 1354 | 9 | 10 | 1 (Rosin 2026) | C1 79 17 11 |
| 1432 | 7 | 9 | 1 (Rosin 2026) | C1 53 27 1 |
| 1442 | 7 | 9 | 1 (Rosin 2026) | C1 53 27 11 |
| 1448 | 7 | 9 | 1 (Rosin 2026) | C1 53 27 17 |
| 1450 | 7 | 9 | 1 (Rosin 2026) | C1 53 27 19 |
| 1590 | 8 | 9 | 1 (Rosin 2026) | C1 16 96 54 |
| 1606 | 8 | 9 | 1 (Rosin 2026) | C1 16 97 54 |
| 1624 | 7 | 8 | 1 (Rosin 2026) | C1 16 97 72 |
| 1626 | 7 | 8 | 1 (Rosin 2026) | C1 16 96 90 |
| 1642 | 7 | 8 | 1 (Rosin 2026) | C1 71 23 9 |
| 1646 | 7 | 8 | 1 (Rosin 2026) | C1 71 23 13 |
| 1650 | 7 | 8 | 1 (Rosin 2026) | C1 71 23 17 |
| 1658 | 7 | 8 | 1 (Rosin 2026) | C2 71 23 9 16 |
| 1702 | 8 | 9 | 1 (Rosin 2026) | C1 16 103 54 |
| 1714 | 8 | 9 | 2 (2024 inputs) | C2 107 16 1 1 |
| 1726 | 7 | 9 | 2 (2024 inputs) | C2 107 16 1 13 |
| 1734 | 7 | 9 | 2 (2024 inputs) | C2 107 16 11 11 |
| 1736 | 7 | 9 | 2 (2024 inputs) | C2 107 16 11 13 |
| 1738 | 7 | 9 | 2 (2024 inputs) | C2 107 16 13 13 |
| 1814 | 7 | 8 | 1 (Rosin 2026) | C2 71 25 16 23 |
| 1818 | 9 | 10 | 1 (Rosin 2026) | C1 79 23 1 |
| 1828 | 9 | 10 | 1 (Rosin 2026) | C1 79 23 11 |
| 1834 | 9 | 10 | 1 (Rosin 2026) | C1 79 23 17 |
| 1836 | 9 | 10 | 1 (Rosin 2026) | C1 79 23 19 |
| 1844 | 9 | 10 | 1 (Rosin 2026) | C2 79 23 11 16 |
| 1850 | 9 | 10 | 1 (Rosin 2026) | C2 79 23 16 17 |
| 1883 | 8 | 9 | 1 (Rosin 2026) | C1 31 59 54 |
| 1900 | 8 | 9 | 2 (2024 inputs) | C1 16 112 108 |
| 1926 | 7 | 8 | 1 (Rosin 2026) | C1 71 27 9 |
| 1998 | 9 | 10 | 1 (Rosin 2026) | C1 79 25 23 |
| 2004 | 9 | 10 | 1 (Rosin 2026) | C2 79 25 13 16 |
| 2008 | 9 | 10 | 1 (Rosin 2026) | C2 79 25 16 17 |
| 2010 | 9 | 10 | 1 (Rosin 2026) | C2 79 25 16 19 |
| 2134 | 9 | 10 | 1 (Rosin 2026) | C1 79 27 1 |
| 2146 | 9 | 10 | 1 (Rosin 2026) | C1 79 27 13 |
| 2150 | 9 | 10 | 1 (Rosin 2026) | C1 79 27 17 |
| 2152 | 9 | 10 | 1 (Rosin 2026) | C1 79 27 19 |
| 2158 | 9 | 10 | 1 (Rosin 2026) | C1 79 27 25 |
| 2162 | 9 | 10 | 1 (Rosin 2026) | C2 79 27 13 16 |
| 2166 | 9 | 10 | 1 (Rosin 2026) | C2 79 27 16 17 |
| 2168 | 9 | 10 | 1 (Rosin 2026) | C2 79 27 16 19 |
| 2174 | 9 | 10 | 1 (Rosin 2026) | C2 79 27 16 25 |
| 2204 | 8 | 9 | 2 (2024 inputs) | C1 16 131 108 |
| 2302 | 9 | 10 | 1 (Rosin 2026) | C1 79 29 11 |
| 2353 | 12 | 13 | 1 (Rosin 2026) | C1 16 144 49 |
| 2365 | 9 | 13 | 1 (Rosin 2026) | C1 16 144 61 |
| 2412 | 8 | 9 | 2 (2024 inputs) | C1 16 144 108 |
| 2488 | 9 | 10 | 1 (Rosin 2026) | C2 79 31 16 23 |
| 2628 | 8 | 9 | 1 (Rosin 2026) | C1 53 49 31 |
| 2638 | 8 | 9 | 1 (Rosin 2026) | C1 53 49 41 |
| 2668 | 7 | 8 | 2 (2024 inputs) | C1 16 160 108 |
| 2676 | 8 | 9 | 2 (2024 inputs) | C1 107 25 1 |
| 2686 | 8 | 9 | 2 (2024 inputs) | C1 107 25 11 |
| 2694 | 8 | 9 | 2 (2024 inputs) | C1 107 25 19 |
| 2702 | 8 | 9 | 2 (2024 inputs) | C2 107 25 11 16 |
| 2708 | 8 | 9 | 2 (2024 inputs) | C2 107 25 16 17 |
| 2714 | 8 | 9 | 2 (2024 inputs) | C2 107 25 16 23 |
| 2966 | 9 | 10 | 1 (Rosin 2026) | C2 79 37 11 32 |
| 2970 | 9 | 10 | 1 (Rosin 2026) | C2 79 37 16 31 |
| 2972 | 9 | 10 | 1 (Rosin 2026) | C2 79 37 17 32 |
| 2980 | 9 | 10 | 1 (Rosin 2026) | C2 79 37 25 32 |
| 2984 | 9 | 10 | 1 (Rosin 2026) | C2 79 37 29 32 |
| 2986 | 9 | 10 | 1 (Rosin 2026) | C2 79 37 31 32 |
| 3140 | 8 | 9 | 1 (Rosin 2026; see tier note) | C1 53 59 13 |
| 3270 | 9 | 10 | 1 (Rosin 2026) | C1 79 41 31 |
| 3284 | 9 | 10 | 1 (Rosin 2026) | C2 79 41 13 32 |
| 3292 | 9 | 10 | 1 (Rosin 2026) | C2 79 41 16 37 |
| 3298 | 9 | 10 | 1 (Rosin 2026) | C2 79 41 27 32 |
| 3642 | 8 | 9 | 1 (Rosin 2026) | C1 191 19 13 |
| 4054 | 9 | 10 | 1 (Rosin 2026) | C2 47 83 73 80 |
| 5524 | 10 | 11 | 1 (Rosin 2026) | C2 323 17 16 17 |
| 5746 | 10 | 11 | 1 (Rosin 2026) | P 13 442 |
| 6643 | 15 | 17 | 1 (Rosin 2026) | C1 288 23 19 |
| 7795 | 15 | 17 | 1 (Rosin 2026) | C1 288 27 19 |
| 8928 | 15 | 17 | 1 (Rosin 2026) | P 31 288 |
| 8955 | 15 | 17 | 1 (Rosin 2026) | C1 288 31 27 |
| 9235 | 15 | 17 | 1 (Rosin 2026) | C1 288 32 19 |
| 9247 | 16 | 17 | 1 (Rosin 2026) | C1 288 32 31 |
| 9805 | 15 | 17 | 1 (Rosin 2026) | C1 31 307 288 |

## 5. Novelty — how the list was filtered, and the remaining risk

"Published" for n is the maximum of: Handbook 2007 (+ Dinitz updates), Miller et al. 2024 Table 1
(n < 500) and Theorem 4, Dukes–Ling 2014 Table 1, Rosin 2026 (33 values and the general N >= 4 for n > 10,
N >= 6 for n > 68), Balsa N(478) >= 7, and q - 1 for prime powers. Every claimed value is strictly larger.

On top of that, everything that can be **derived** from older inputs is dropped, even though it was never
listed. 2019-era inputs = Handbook + Dukes–Ling + N(14) >= 4, N(18) >= 5, N(60) >= 5, N(35) >= 6,
N(48) >= 10, N(63) >= 8, N(96) >= 8. All 328 improvements reachable from them with our full
construction set (P, C1–C4, C6, T, iterated in increasing n) are **not claimed** (they may be among
Janiszczak–Staszewski's 700 unlisted ones). Tier 2 = reached from 2024-era inputs by a P/C1/C2/T
witness, and not from 2019-era
ones.

Sanity checks of the engine:
* Handbook 2007 inputs alone, all constructions without T: 0 improvements over the Handbook (the table
  already contains what these theorems give).
* With T added: exactly the 8 orders and values of Dukes–Ling's Table 1 (936, 1144, 1224, 5168, 6800,
  7429, 9367, 9424), as they state.
* Miller et al. Table 1 is never below the Handbook for n < 500. Against the printed Handbook (N(60) >= 4)
  it is above at 10 orders: the 9 orders below 120 that Rosin mentions ("noted improvements ... for 9
  orders n < 120": 14, 18, 35, 48, 54, 60, 63, 96, 108) plus 486 (6 -> 8, the product 9·54). Against the
  Sage transcription, which already has Dinitz's N(60) >= 5, it is above at 9 orders (the same list
  without 60). An earlier version of this note said "exactly 9" and mixed the two counts.
* Rosin's "2024" column equals our Miller Table 1 transcription at all 33 orders.

Remaining risk (not eliminated): an improvement at some order n >= 500 published after 2007 in a paper we
did not find (for example a direct construction, or a recursive construction outside our set), or an
unpublished table kept by experts. We found no comprehensive table for n >= 500 newer than 2007. An
earlier version of this list contained N(1224) >= 8; it was removed when Dukes–Ling 2014 turned up.
That shows the residual risk is real for the +1 entries that do not use Rosin's values (tier 2), and
small for the tier-1 entries, which depend on MOLS first published in Nov 2026.

One specific gap: a V(m,t) vector or quasi-difference-matrix construction found after 2007 (by
computer search) would give N((m+1)t+1) >= m and would dominate our value at 13 orders: 932, 1038, 1240,
1606, 1650, 1702, 1834, 1844, 2302, 2628, 3140, 3284, 5524 (reviewer's `code/review/vmt_threats.py`).
Each would need a V(m,t) with m >= 14 in a field of size about 900–5300. The Handbook 2007 has none, and
the only post-2007 V(m,t) paper we know (Abel 2008, V(12,t)) covers none of these orders. We consider
this unlikely but did not rule it out. It would not make any of our bounds false, only not new.

## 6. How to check

From this folder (each step is a few seconds of CPU; the full propagation takes ~15 minutes
with `nice`). `PY` is a Python 3 with numpy; `DIR` holds the ten Rosin files downloaded from
github.com/Constructive-Codes/MOLS (`mols/` folder).

```
# 1. inputs re-verified (needs the downloaded files):
$PY -I code/verify_rosin_mols.py DIR
#    expected: ten lines "... verified => N(n) >= m" for n = 54,72,80,90,96,144,192,288,324,442
# 2. first checker (re-reads the tables, evaluates each witness with the min-formulas):
$PY code/check.py data/certificate.txt
#    expected: "checked 119 lines, 0 failures, 119 verified improvements"
# 3. second checker, written separately (TD-ingredient lists, reads the Sage file directly):
$PY code/check2.py
#    expected: "check2: 119 lines verified, 0 failures"; writes data/check2_report.tsv
# 3b. tier bookkeeping (not needed for correctness):
$PY code/check_tiers.py
#    expected: "check_tiers: tier 1 = 100, tier 2 = 19, mismatches = 0"
#    negative test: with 3140 relabelled tier 2 it reports "MISMATCH (3140, 2, 'C1 53 59 13', 8, 9, 9)"
# 4. (optional) regenerate everything: gcc -O2 -o code/propagate code/propagate.c; then
#    make_inputs.py, make_inputs_2024.py, make_inputs_2019.py, bash code/run_all.sh, classify.py
#    expected classify output: "tier counts {0: 328, 1: 100, 2: 19}"
```

Negative test: raising every "new" value by 1 makes check2 report 119 failures (and check.py too).

Files: `data/certificate.txt` (claims, propagate format), `data/claims.tsv` (with tiers and the best
values derivable from 2019/2024 inputs), `data/check2_report.tsv` (ingredients and sources per line),
`data/inputs_*.txt` (input tables), `data/prop_*` (raw runs; suffix T = with the Dukes–Ling product),
`data/miller2024_table1_raw.tsv`, `data/rosin2026_table1.tex`, `data/handbook2007_table387.txt`,
`data/sources/sage_MOLS_handbook_data.py.txt`.
Superseded early exploration (not part of the claim; made before Dukes–Ling was added, so they still
list 1224): `code/search.py`, `data/improvements_*.json|txt`, `data/sanity_2007_mode0.txt`.

## 7. Not claimed

* Nothing about the asymptotic question f(n) >> sqrt(n).
* No explicit squares of the new orders were built; the bounds rest on the cited theorems.
* The 328 tier-0 values and the 90 improvements that need Constructions 3/4/6.
* We did not re-verify the Handbook, Janiszczak–Staszewski or Abel–Janiszczak–Staszewski inputs
  (N(108) >= 9 was re-verified by EPAD's July report).
* Exhaustiveness: other recursive constructions might give even larger values at some orders; the
  claims are lower bounds that beat the published ones, not best possible.

## Repair log (2026-12-28, after the adversarial review in REVIEW.md)

* n = 3140 moved from tier 2 to tier 1 (counts 99/20 -> 100/19). `classify.py` now puts an order in tier 2
  only if a P/C1/C2/T witness from the 2024-era inputs reaches the value; orders reached from them only by
  C3/C4/C6 go to tier 1 and are flagged in the new last column of `data/claims.tsv`. 3140 is the only one.
  `data/certificate.txt` is byte-for-byte unchanged; no bound changed.
* New `code/check_tiers.py` checks the tier of every line from the witness alone.
* Section 5: the Miller-vs-Handbook count corrected (10 orders against the printed Handbook, 9 against
  the Sage file); the V(m,t) gap added to the residual risk; tiers stated to be bookkeeping only.

## Earlier scout notes (2026-12-28, kept)

Already done: EPAD working report (Jul 2026). Community: David Balsa N(478) >= 7 (EPAD VERIFIED,
submission iv7zuy), from Wilson's Construction 3 with N(54) >= 8. Opportunity identified: run the standard
recursive constructions on the updated input values and list orders where the result beats the published
bound. Low value for the growth question itself.

PARTIAL: N(n) is improved at 119 orders 566 <= n <= 9805 (e.g. N(584) >= 9, N(1248) >= 11, N(2365) >= 13, N(6643) >= 17), each by one published recursive construction from published, re-verified MOLS; label (b), certificate data/certificate.txt, two independent checkers.
