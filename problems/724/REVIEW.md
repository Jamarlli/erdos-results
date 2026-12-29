# Adversarial review of the #724 claim (119 new lower bounds on N(n), 566 <= n <= 9805)

Reviewer, 2026-12-28. Verdict: **FIX**. The mathematics holds and I found no prior publication. Before
sending, one tier label and one sanity-check sentence in NOTES.md must be corrected (Section 5). None of the
119 bounds changes.

## 1. What I checked independently

I wrote everything under `code/review/` from the claim text and `data/certificate.txt` alone, before reading
the author's `check.py`, `check2.py` or `propagate.c`. All of it ran through `calc.sh` as one batch
(`code/review/run_review.sh`). Outputs are in `data/review/`.

| Check | Tool | Result |
|---|---|---|
| Rosin MOLS (10 files, SHA256 match) | `mols_check.c` (my own C: range, Latin rows/cols, pairwise orthogonality, exact entry count) | all 10 OK: 9 MOLS(54), 8(72), 10(80), 8(90), 11(96), 14(144), 9(192), 17(288), 11(324), 11(442) |
| Each witness: arithmetic, 0<=r<=q (0<=r,s<=q), min-formula, bound >= new | `review_check.py` (parses the Sage Handbook tuple itself; post-2007 inputs typed by me) | 119/119 pass |
| Claimed "published" vs my baseline (Handbook+Dinitz, Dukes–Ling T1, Miller Thm 4, Balsa 478, Rosin T1 and N>=6 for n>68, q-1) | same | 119/119 equal, new > baseline everywhere |
| Handbook closed under P, C1, C2? | `closure.c` (my own iterated P/C1/C2) | 0 orders where the closure beats the Handbook. The table already contains these consequences, so "published" is meaningful |
| Derivable from 2019-era inputs by P/C1/C2? | `closure.c` + `compare.py` | none of the 119 |
| Tier-1 orders derivable from 2024-era inputs by P/C1/C2? | same | none |
| All 119 reached from 2026 inputs by P/C1/C2 only (no C3/C4/C6/T needed) | same | yes, and the closure never exceeds the claimed value |
| Direct-construction threats (V(m,t) vectors) | `vmt_threats.py` | see Section 4 |

**Theorem statements.** Miller–Abel–Valkov–Fraser (Symmetry 16 (2024) 1678), which I opened myself, quote
Wilson 1974 Thm 2.3 and Thm 2.4 exactly as the claim uses them:
- C1: 0<=r<=q, with TD(k+1,q), TD(k,r), TD(k,m), TD(k,m+1), gives TD(k,mq+r).
- C2: 0<=r,s<=q, with TD(k+2,q), TD(k,r), TD(k,s), TD(k,m+x) for x=0,1,2, gives TD(k,mq+r+s).

I also re-derived both proofs. Truncate the last group(s) of TD(k+1,q) or TD(k+2,q), give weight m to the
first k groups, and fill the blocks with TD(k,m), with TD(k,m+1) minus one block, and with TD(k,m+2) minus two
disjoint blocks. Then fill the holes with TD(k,r) and TD(k,s). Two disjoint blocks exist in a TD(k,m+2)
whenever k <= m+2, and every C2 line here has m >= 47. With N = k-2, the min-formulas in the certificate
follow (N(q)-1, N(q)-2). No off-by-one: r=0 and r=1 use the trivial TD(k,0) and TD(k,1). The witness
arithmetic is exact on all lines.

**Inputs that the claim does not itself re-verify.** Every line uses only Handbook values (prime powers among
them) and the inputs below:
- N(54)>=9 (35 lines), N(80)>=10 (36), N(72)>=8 (19), N(288)>=17 (7), N(144)>=14 (3), N(96)>=11 (3), and
  N(90)>=8, N(192)>=9, N(324)>=11, N(442)>=11 (1 each). All of these are Rosin values, re-verified above.
- N(108)>=9 (Abel–Janiszczak–Staszewski 2024; 15 lines). EPAD's July report re-verified it.
- N(48)>=10 (Janiszczak–Staszewski 2019; one line, 4054). It is in the Miller 2024 table.

## 2. Novelty (checked independently)

- EPAD /problem/724 lists only two attempts: the site report of 27 Jul 2026 (no table of orders) and Balsa's
  iv7zuy of 26 Dec 2026, which claims only N(478)>=7 and is VERIFIED. 478 is not in the list. The ledger
  (`progress.txt`) has only the July report.
- Plasma E0724: claim none, "Known results: not yet compiled". teorth: open; only the order-10 pair.
  `~/proyectos/erdos-results/problems/` has no 724.
- Rosin arXiv:2611.16299 (v1 only, 12 Nov 2026). The HTML is explicit: 33 orders 22..494, plus Thm 2.2
  (N>=4, n>10) and Thm 2.3 (N>=6, n>68). There is no Wilson/MacNeish propagation and nothing above 500. The
  GitHub repo Constructive-Codes/MOLS has no table above 500.
- Janiszczak–Staszewski arXiv:1812.06886v3. From the LaTeX source, the remark at line 545 says Wilson's theorems
  give "more than 700 new improvements for N(n) where 100 <= n <= 10000. Since there are so many we do not list
  them here." The claim excludes everything derivable from 2019-era inputs, which is the right precaution.
- Abel–Janiszczak–Staszewski arXiv:2412.00480. The source mentions no consequences beyond 54, 96 and 108.
- Miller et al. 2024, Section 7: "We include a few such improvements in Theorem 4": 567, 936 (8) and
  sixteen orders in 622..920 (10, from N(48)>=10). No claimed order is in that list.
- Dinitz's "New results in Part III" page: N(14)>=4, N(18)>=5, N(60)>=5, N(7968)>=31. None of these matters at
  the claimed values (>=7).
- Web and arXiv searches (Dec 2026) found no post-Rosin propagation and no table for 500..10000 newer than
  2007. The 2020 Donovan–Grannell–Yazıcı construction is for order n^t and does not apply. The 1996
  "More thwarts" paper is already in the Handbook.

Verdict on novelty: **new**, as far as can be checked. The residual risk is a post-2007 direct construction
that nobody indexed (Section 4).

## 3. Is it substantive?

It is modest, but real. It is the same kind of result as Balsa's N(478)>=7, which EPAD verified, and as Miller
et al.'s Theorem 4, which a refereed paper printed. It is mechanical: one recursive step from new published
inputs. It says nothing about the asymptotic question in the formal statement (`erdos_724`, f(n) >> sqrt n),
and NOTES.md says so correctly. A careful referee would rate it a correct table update: PARTIAL, low weight,
not filler. Gains are mostly +1. The largest are N(2365) 9 -> 13 and N(1248) 8 -> 11.

## 4. Things I tried that did not break it

- **V(m,t) direct constructions.** If q = mt+1 is a prime power and a V(m,t) exists, then
  N((m+1)t+1) >= m whenever N(t) >= m. At 13 claimed orders such a vector would dominate the claim, for example
  V(18,49) at 932 and V(38,47) at 1834. All need m >= 14 in fields of size about 900–5300. The known Weil-type
  existence bound B(m) is about m^{O(m)}, far beyond these q. The Handbook 2007 does not have them, and the
  only post-2007 V(m,t) paper cited by Miller 2024 (Abel 2008, V(12,t)) covers no claimed order. A vector found
  by computer search after 2007 would be a missed baseline, and would be a large jump at one of: 932, 1038,
  1240, 1606, 1650, 1702, 1834, 1844, 2302, 2628, 3140, 3284, 5524. I consider this unlikely, but I did not
  rule it out.
- **19 orders that my P/C1/C2 closure improves but the certificate omits** (902, 914, 1190, 1276, 1278, 1372,
  1478, 1512, 1514, 2086, 2308, 2318, 2494, 2500, 2856, 2876, 2950, 2954, 4316). The author dropped them as
  "tier 0", because C4/C6, whose hole conditions were not checked by hand, reach them from 2019 inputs. This
  is conservative and does not affect the claim. If those C4/C6 instances turn out to be invalid, these
  orders could be added later.

## 5. Required fixes (before sending)

1. **n = 3140 is mislabelled tier 2.** Its witness `C1 53 59 13` gives min(57, 52, N(54), 12). It reaches 9
   only with Rosin's N(54)>=9; with the 2024 value N(54)>=8 it gives 8. The "2024-era:9" in
   `data/claims.tsv` comes from `C4 107 29 14 23 14` (`data/prop_2024_mode1*.txt`), a construction whose hole
   conditions the author says were not checked. So NOTES.md "tier 2 ... Witness uses only 2024-era inputs"
   is false for 3140. Fix: move 3140 to tier 1 and update the counts everywhere (99/20 -> 100/19: NOTES §4
   table and tier list, result_statement, claims.tsv). The alternative is to state that 3140's tier-2 status
   rests on an unchecked C4. The bound N(3140)>=9 itself is fine.
2. **Sanity-check sentence in NOTES §5.** "Miller et al. Table 1 ... is above it at exactly 9 orders" is wrong.
   It is above the Handbook at 10 orders: 14, 18, 35, 48, 54, 63, 96, 108 and 486 (6 -> 8 = 9·54 product), plus
   60, where Sage already has 5. Count the 9 below 120 that Rosin mentions, and say that 486 is the tenth.
3. (Recommended) In the submission, say that tier 1/tier 2 is novelty bookkeeping only. Correctness rests on
   the P/C1/C2 witness alone, and my independent P/C1/C2 closure reproduces all 119 values.
4. (Recommended) Add one line to the residual-risk paragraph about V(m,t)/quasi-difference-matrix
   constructions found after 2007, naming the 13 orders above.

## 6. Reproduce

```
cd .
../../herramientas/calc.sh -m 400 -t 900 code/review/run_review.sh
../../herramientas/calc.sh -m 300 <data>/venv/bin/python -I code/review/extra_compare.py
```
Expected: ten "OK" MOLS lines; "review_check: 119 lines, 0 failures/mismatches"; closure of Handbook inputs
exceeds Handbook at 0 orders; a single flag, 3140 "tier2-not-reached-by-PC1C2-2024"; 13 V(m,t) candidates;
138 closure improvements, of which 119 are certified and 19 excluded.

---

# Second adversarial review (reviewer B, 2026-12-28, after the repair)

Verdict: **ACCEPT**. I tried to break the claim as repaired (119 orders, tiers 100/19) and could not. All
119 bounds hold, the baseline matches my own reconstruction, and I found no earlier publication or EPAD
submission of any of these values. It is a modest result. Two non-blocking additions are listed in B5.

## B1. Independent checks (my code: `code/review/brk_*.py`, run through calc.sh)

I wrote these from the claim text and `data/certificate.txt` alone, before opening any author or reviewer-A code.

| Check | How | Result |
|---|---|---|
| Rosin squares | I downloaded the ten files fresh from github.com/Constructive-Codes/MOLS. Their SHA256 sums match `rosin_mols/SHA256SUMS`. `brk_mols.py` builds the OA(k+2,n) (row, column, L1..Lk) and checks that every pair of columns has n^2 distinct pairs. That checks the range, the Latin property and orthogonality in one test, and it is a different method from `mols_check.c`. | 10/10 OK: 9 MOLS(54), 8(72), 10(80), 8(90), 11(96), 14(144), 9(192), 17(288), 11(324), 11(442) |
| Each witness | `brk_check.py` parses the Sage tuple itself, asserts H(q)=q-1 at every prime power it uses, and adds only the post-2007 inputs typed from the papers. It checks the arithmetic, 0<=r<=q (and 0<=s<=q), the min-formula, and the C2 condition k<=m+2 (two disjoint blocks in TD(k,m+2)). | 119/119 OK. Every computed bound equals the claimed `new` exactly. |
| Baseline | My baseline is the max of the Handbook (Sage), Dukes–Ling Table 1, Miller et al. Thm 4, Dinitz's N(7968)>=31, Rosin's N>=6 for n>68 and q-1. I took Dukes–Ling Table 1 from the arXiv LaTeX source and Miller Thm 4 from the MDPI HTML, not from the author's files. | equal to the claimed `published` at 119/119, and `new` > baseline everywhere |
| Sage transcription vs the printed Handbook | Dukes–Ling print N_HCD(n) for 936, 1144, 1224, 5168, 6800, 7429, 9367 and 9424, quoting the printed Handbook. | the Sage tuple agrees at all 8. This is a partial answer to the author's open item "spot-check against the printed Table 3.87". |
| Non-Handbook inputs used | (from `brk_check.tsv`) | N(80)>=10 ×36, N(54)>=9 ×35, N(72)>=8 ×19, N(108)>=9 ×15, N(288)>=17 ×7, N(144)>=14 ×3, N(96)>=11 ×3, and once each N(48)>=10, N(90)>=8, N(192)>=9, N(324)>=11, N(442)>=11. This matches reviewer A's count. Only N(108)>=9 (AJS 2024, also re-verified by EPAD's July report) and N(48)>=10 (Janiszczak–Staszewski 2019) are taken from the literature. Every Rosin input is re-verified above. |

Output: `data/review/brk_check.tsv`, ending in `# brk_check: 0 failures`.

**Theorem statements.** Miller et al. 2024 state Constructions 1 and 2 (MDPI HTML, checked today) exactly
as the claim uses them: TD(k+1,q), TD(k,r), TD(k,m), TD(k,m+1) give TD(k,mq+r) for 0<=r<=q; and
TD(k+2,q), TD(k,r), TD(k,s), TD(k,m+x) for x=0,1,2 give TD(k,mq+r+s) for 0<=r,s<=q. I re-derived C2 by hand.
Truncate two groups. Inflate the first k groups by m. Each block meeting both truncated groups is filled with a
TD(k,m+2) minus two disjoint blocks, and those blocks exist because k <= m+2. The pairs inside each truncated
group are covered by TD(k,r) and TD(k,s). Each cross pair between the two truncated groups is covered inside
the unique master block that contains both points. The translation N = k-2 gives N(q)-1 for C1 and N(q)-2
for C2. I found no off-by-one, and r in {0,1} is legitimate (TD(k,0) and TD(k,1) are trivial). The formal
statement `maxMOLS` equals N(n) for n >= 2, and every n here is >= 566, so there is no mismatch.

## B2. Novelty, checked again today

- EPAD /problem/724 still lists only the July 2026 report and Balsa's iv7zuy. The report states only f(54)>=8,
  f(96)>=10 and f(108)>=9 (cited), with no recursion at specific orders. Balsa's GitHub repo
  (davidbp87-droid/erdos-724-mols-478, a single commit on 26 Dec) claims only 478. No other 724 or MOLS repo
  is among that user's public repos.
- The ledger has only the July report. Plasma E0724 has `_index.md` and no claims.
- innov8ion/mols-lower-bounds (Lean) covers Rosin's 33 orders, all <= 494.
- Miller et al. 2024 Thm 4 lists 567, 936 and 622, 635, 754, 756, 764, 766, 774, 778, 802, 810, 822, 826, 894,
  906, 916, 920. None is a claimed order. Dukes–Ling Table 1: none is a claimed order.
- 2026 papers the author does not list:
  - Abel–Miller–Valkov, "Updating the Incomplete MOLS table for v up to 100", JCD 2026, doi 10.1002/jcd.70046.
    It gives ITDs for v <= 100. Its abstract mentions no N(n) bounds, but I could not extract the PDF text.
  - Keita–Shapiro arXiv:2601.22205. It gives upper bounds for transitive MOLS, nothing relevant.
  - Bereg et al. arXiv:2612.06826. Its table is of permutation arrays M(n,n-1) for n <= 600, which do not
    give MOLS bounds.

  None of these affects the claim.
- Web searches turned up no post-2007 MOLS table for 500 < n < 10000.

Verdict: **new** as far as can be checked. The residual risk is the same as in Section 4 of reviewer A: an
unindexed post-2007 direct construction (a V(m,t) vector or a quasi-difference matrix) at one of the 13 orders
named there. Such a construction would make that value not new; it would not make it false.

## B3. Is it substantive?

It is modest, but it is not filler. The method is mechanical: one application of a 1974 recursion to new
inputs. Janiszczak–Staszewski 2019 chose not to list such consequences of their own values. On the other hand,
Miller et al. 2024, a refereed paper, printed exactly this kind of result as Theorem 4, and EPAD verified
Balsa's single value of the same kind. 119 explicit new values, with gains of +4 at 2365 and +3 at 1248, are a
real update to the MOLS table. They say nothing about the asymptotic question, and the write-up says so. The
expected EPAD label is PARTIAL, with low weight.

## B4. Attempts that failed to break it

- I looked for a stronger published value at any claimed order (B2), and checked the Sage transcription
  against the printed Handbook (B1). I found no conflict.
- I checked for a hidden condition in C1/C2. The only extra condition, two disjoint blocks in TD(k,m+2), holds
  on every C2 line (m >= 47).
- I checked for inputs that are wrong or rest only on a preprint. Every preprint input (Rosin) is re-verified
  from the squares, so correctness does not depend on refereeing.

## B5. Additions (not blocking)

1. Add the three 2026 papers in B2 to the novelty list. For Abel–Miller–Valkov 2026, say that only its abstract
   was checked.
2. In the submission, mention the Dukes–Ling cross-check of the Sage transcription at 8 orders.

Reproduce:
```
cd .
../../herramientas/calc.sh -m 500 <data>/venv/bin/python -I code/review/brk_mols.py ~/datos-descargables/math-mining/problemas/724/rosin_mols/*.gz
../../herramientas/calc.sh -m 150 <data>/venv/bin/python -I code/review/brk_check.py data/sources/sage_MOLS_handbook_data.py.txt data/certificate.txt
```
