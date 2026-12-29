# Referee report on the #963 result "M(5) = 24, F(5) = 14" (second referee, 2026-12-28)

Target: Formal Conjectures `erdos_963.parts.ii` (for all n >= 1, `Nat.log 2 n <= f n`).
Reported outcome: PARTIAL; M(5) = 24 and F(5) = 14, so the FC statement holds for every n <= 127
and f(n) is exact for n <= 89.

Verdict in one line: **the headline survives.** No mathematical error found. Every elementary
number was recomputed by my own code, and every search result was reproduced in full by my own
exhaustive search, a third implementation written from scratch: (14,4,all) no leaf,
(13,4,all) only A*, (14,5,odd) only O14 (1,155,598 nodes), (13,5,odd) exactly the same 148
isolated sets and 13 families (1,464,182 nodes). The |O| = 13 and |E| = 13 steps were redone by
my own, different methods. So M(5) = 24 and F(5) = 14 now rest on three independent programs
that share only the mathematical frame, which I checked. Still missing for the repo's
publishing rule: a checkable certificate. Several novelty statements are too strong (section 4).

All my code is in `code/referee2/`, all outputs in `data/referee2/`. Nothing reused from the
project's search programs (`ordsearch*`, `indep*`) or from the earlier referee folder
`code/referee/`.

## 1. Statement check (FC file)

`f n = sSup {k | every A : Finset ℝ with card n has B ⊆ A, k <= card B, AddDissociated B}`;
`parts.ii : ∀ n, 1 ≤ n → Nat.log 2 n ≤ f n`. A may contain 0 and negatives.
Reduction (checked line by line): a dissociated set contains neither 0 nor both x and -x, and
sign changes keep dissociation, so d(A) = d({|a| : a ≠ 0}); an n-set gives at least
ceil((n-1)/2) distinct absolute values, and P ∪ (-P) (∪ {0}) attains m = floor(n/2); d is
monotone under inclusion. Hence f(2m) = f(2m+1) = min{k : M(k) >= m} and
parts.ii ⟺ M(k) <= 2^k - 1 for all k; for n < 2^(K+2) it suffices for k <= K. With
M(0..5) = 0, 1, 3, 6, 13, 24 this covers n <= 127; in fact M(5) <= 31 suffices, i.e.
F(5) <= 18 together with M(4) = 13. The reading used is the FC one (all reals); nothing is
claimed about the general statement, which stays open for n >= 128 (it is Lean-proved by others
only for astronomically large n, see insignia/ESTADO.md).

## 2. Claim by claim

0. **Reduction, integer realisation, parity split, M(k) <= F(k) + M(k-1).** Holds (a). Parity:
   if D ⊆ E is dissociated and o is odd, a relation using o has odd total, so D ∪ {o} is
   dissociated; hence d(E) <= d(P) - 1.
1. **F(5) = 14.** Lower bound: d(O14) = 5 recomputed (`elem2.py`). Upper bound: two project
   programs (ordsearch2: 1,007,649 nodes over a resumable chain, chain in
   `data/os2_15_5_odd.txt` is consistent; indep2: 1,053,398 nodes, one chunk) report 0 leaves.
   I audited the common frame (partition of the open cone by imposed relations, sibling
   exclusion, status inheritance, odd-lattice pruning, leaf = genuine solution) and find it
   sound: a solution point x makes every uncovered 6-subset dependent through a relation that
   vanishes at x, is not excluded, and is not one-signed (a one-signed form vanishing at a
   relative-interior point vanishes on the whole cone), so x lies in exactly one child.
   Note also that F(5) <= 14 follows from claim 2 alone: if every 14-subset of a 15-set were a
   dilate of O14, removing the max and the min gives 3t = s and 5t = 3s. My own run of
   (14,5,odd) therefore tests both claims: complete, exactly one leaf, the O14 ray (section 3).
2. **14-element odd sets with d <= 5 are t*O14.** Same status as 1. Both project programs give
   exactly one leaf (the ray of O14); my program, run to completion, finds the same single leaf.
3. **M(4) = 13 and A* unique.** Reproduced by my own search: (14,4,all) 42,585 nodes, no leaf;
   (13,4,all) 42,596 nodes, exactly one leaf, the ray (1,...,10,12,13,15)
   (`data/referee2/xs_13_4_a.txt`, `xs_14_4_a.txt`).
4. **(13,5,odd): 148 isolated sets + 13 one-parameter families.** Consistency checks, all
   passed: the two programs' lists agree (156 vs 155 rays, the same 13 families); every listed
   ray has 13 distinct odd elements and no dissociated 6-subset; 8 rays lie inside families,
   leaving 148 (`count148.py`); all 14 thirteen-subsets of O14 are in the list; every
   13-element odd set with d <= 5 inside [1,41] (162 sets) and inside [1,51] (182 sets),
   enumerated by my own exact window search (`window13.c`), is in the list
   (`classify13.py`, 0 missing). Full reproduction: my own (13,5,odd) run (1,464,182 nodes,
   2 chunks) has 169 leaves, 156 rays and 13 two-dimensional cones; its rays are exactly the 148
   isolated sets plus 8 that lie inside families, and its 13 cones are exactly the listed
   families (`compare13.py`, `data/referee2/compare13.txt`). Holds.
5. **Even-candidate lemma.** Holds (a): S ∪ {e} is a dependent 6-set, the relation uses e, and
   e even forces an even number (2 or 4) of odd terms.
6. **|O| = 14 ⇒ |E| <= 8, |P| <= 22, attained.** Recomputed: 508 dissociated 5-subsets,
   C(O14) = {2,...,16}; d(O14 ∪ {2,...,16}) = 5. Holds (given claim 2). Not new: this is
   sivouyair's Note Q (v0.2.0, Lean-checked).
7. **|O| = 13 ⇒ |E| <= 11, equality only for odd dilates of P24.** Rays: my own code gives the
   same distribution of max |E| (1:1, 2:2, 3:10, 4:23, 5:22, 6:23, 7:32, 8:25, 9:14, 10:3,
   11:1), the 11 only at {1,3,...,21,25,27}, and E = {2,...,20,24} is the only admissible
   11-subset of its 13 candidates (`fam2.py rays` -> `data/referee2/fam2_rays.txt`;
   `split2.py`). Families: my own method, different from the
   project's (groups of up to 8 generically dissociated 5-subsets with generic common-value
   count 8; candidates = cross-coincidence and non-dissociation roots of the group; filtered by
   other groups; exact evaluation at the odd-realisable survivors): bound 10 in three families,
   at most 9 in three, at most 8 in the rest; |C| = 8 at a generic odd point of every family
   (`fam2.py`, `data/referee2/fam2_fams.txt`). I also read the project's argument
   (m5_families.py: special sets (a), (b), (c)) and it is sound. Holds, given claim 4.
8. **|E| = 13 ⇒ |O| <= 11.** Argument checked: in Case A exactly one of u ± u0 is an integer,
   so the choice cannot depend on S; Ap and -B are disjoint because elements are positive;
   differences in T*0 = {0, ±1..±10, ±12, ±13, ±15} force an interval of 16 with no difference
   11, so <= 11. In Case B, s divides P and is odd. If min O > 100 the sum alternative is too
   large (max T(S) = 100); otherwise O ⊆ [o, o+100]. Recomputed: 301 dissociated 4-subsets,
   T*0 as stated, max |D| = 11; Case B with o <= 99 by my own exact search: max |O| = 9 (e.g.
   {1,3,5,7,9,11,13,17,19}). The pair condition alone would allow 12, so the exact test there
   is necessary, and it was done (`caseB2.py`). Holds, given claim 3.
9. **M(5) = 24.** The case list |O| = 14 / 13 / 12 / <= 11 (and d(P) <= 4) is complete. P24 has
   no dissociated 6-subset (own DFS) and contains {1,2,4,8,16}. Holds; every computational
   input (claims 1-4) is now reproduced by my program as well.
10. **Exact f.** The arithmetic f(2m) = min{k : M(k) >= m} with M = 1, 3, 6, 13, 24 is right;
    d([1,43]) = 6 and [1,43] ∪ {47} has no dissociated 7-subset (own DFS). Holds, but it is
    stale: the EPAD-verified set {1..39} ∪ {41,42,43,44,46,47} (45 elements, d = 6, rechecked
    here) gives M(6) >= 45, so f(n) = 6 for 50 <= n <= 91 and f is exact for n <= 91.
11. **parts.ii for n <= 127.** Holds given 9; it needs only M(5) <= 31. Computational, not
    formalised.
12. **Splits of O14.** Recomputed: exactly 2 splits into two 7-sets with d <= 4; 1937 relations
    of support <= 6, rank 13; 883 and 850 relations cross the splits oddly. Holds.
13. **Pattern F(k) = M(k-1) + 1 for k <= 5.** The values are consistent with the claims above
    (F(4) = 7 also reproduced by my search: (8,4,odd) no leaf, (7,4,odd) 62 leaves); the
    pivot-halving test reproduced (no pivot gives a 13-set with d = 4). Holds as a stated
    pattern (c), nothing more.

## 3. My independent search (`code/referee2/xsearch.c`)

Written from scratch: rays stored in x-coordinates with the n gap facets, double description
with the combinatorial adjacency test plus a dimension prefilter, int128 combinations with an
overflow abort, odd test by Hermite column echelon form and forward substitution on
C y = -C1/2, status inheritance, sibling exclusion, a fourth subset order (largest index
descending, then smallest index descending), resumable chunks.
Controls (all as expected): (2,1,a), (4,2,a), (7,3,a), (3,2,o), (5,3,o), (8,4,o) no leaf;
(3,2,a), (6,3,a) 6 leaves, (4,3,o), (7,4,o) 62 leaves; chunked = unchunked on four cases
(`resume_test.txt`); guided runs 32/32 agree with a brute-force d (14 positive, 18 negative,
`guide2.txt`).
Main results: (13,4,a) one leaf = A*; (14,4,a) none. (14,5,odd): 1,155,598 nodes in 16
completed chunks, exactly one leaf, the O14 ray, 1309 s CPU (`data/referee2/xs_14_5_o.txt`;
the resume chain was checked: each completed chunk starts where the previous one stopped, and
chunks killed by timeout or by me left the state file unchanged). (13,5,odd): 1,464,182 nodes,
169 leaves, identical to the project's list (claim 4). Node counts differ from the project
programs (different subset order), as they should.

## 4. Novelty

* Not new: M(4) = 13 (rsvaultpudgy/Claude, one C++ program, f exact for n <= 27); the |O| = 14
  step "|P| <= 22, extra elements exactly {2,...,16}" (sivouyair Note Q, in Lean); exact f(n)
  for n <= 47 (OEIS A401005, Dec 2026); M(6) >= 45 (EPAD verified) beats the report's
  M(6) >= 44. The report says these are "in none of the sources opened"; that is true only
  because it did not open them (they are in `insignia/sources/` and `insignia/ESTADO.md`).
* New as far as the local sources go: F(5) = 14 with O14 unique; A* unique; the (13,5,odd)
  classification; M(5) <= 24 (sivouyair lists "the bound of 24" as a missing input for their
  conditional n < 1024 claim); parts.ii for 64 <= n <= 127; f(n) exact for 48 <= n <= 91.
* Not checked: whether sivouyair's AE v0.5.0 PDF proves the bound 24 itself, the live EPAD page
  for #963, and arXiv.

## 5. What is needed before this counts as checked (repo rule: certificate + separate checker)

1. A certificate with a separate checker (Farkas multipliers per cut, lattice certificate per
   odd-test failure) for (14,5,odd) and (13,5,odd); (14,5,odd) alone gives both F(5) <= 14 and
   uniqueness of O14. Three independent programs now agree, but the repo rule asks for this.
2. Fix the novelty text as in section 4, and use M(6) >= 45 (f exact for n <= 91).

## Addendum by the project, 2026-12-29 (not by the referee)

What was done with this report before submission:
* Section 4, "not checked": sivouyair's AE v0.5.0 does contain the bound. Their Note T
  (v0.4.0, 17 Dec 2026, in the AE PDF pp. 15-25) proposes F(5) <= 14 (pp. 6-7), G(5) = 24 with
  {1,...,21,24,25,27} (pp. 8-10), F(4) <= 7 (p. 8) and F(6) <= 31, all pending independent
  review. So F(5) = 14 and M(5) = 24 are not new as values; the project's contribution there is
  an independent proof by another method. P24 itself was found earlier by F. Arévalo
  (farev/Matematica, Sep 2026), who also certified M(3) = 6 and f(n) exact for n <= 27.
* The live EPAD page for #963 was read: three VERIFIED partial attempts (backlands420, 22 Dec;
  Nicolas Fernando Martini, 26 Dec; Juan Beltran, 26 Dec), all explicit lower-bound sets for
  M(6), M(7), M(8). None claims M(5), F(5) or a classification.
* Item 2 of section 5 (novelty text, M(6) >= 45, f exact for n <= 91): applied in NOTES.md
  (Corrections at the top and inline notes dated 2026-12-29).
* Item 1 of section 5 (certificate for (14,5,odd) and (13,5,odd)): not done. It needs about
  6e7 Farkas and lattice certificates (several GB) and a new checker; it does not fit this
  machine. The submission says plainly that these results rest on three agreeing programs and
  have no certificate. F(4) = 7 is the only result with a certificate
  (`data/cert_f4.json`, `code/check_f4.py`; rechecked 2026-12-29: CERTIFICATE OK, 15 s).

