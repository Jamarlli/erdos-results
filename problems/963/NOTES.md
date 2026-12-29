# Erdős #963 — dissociated subsets, f(n) >= floor(log2 n)

## Corrections of 2026-12-29 (read first)

This file is a working log written over three sessions. After the second referee pass
(`REVIEW.md`) and a new reading of the EPAD page for #963, its attempts, and the public
repositories they link, several statements below are corrected here. Where the log and this
section disagree, this section wins.

1. **Earlier claims of the same values.** NoelSilva / OpenAI ChatGPT and Codex
   (`github.com/sivouyair/erdos-963-dissociation`, Note T, v0.4.0 of 17 Dec 2026, carried into
   edition AE v0.5.0) propose, with written reductions and computer searches, F(4) <= 7,
   F(5) <= 14, G(5) = 24 with the example {1,...,21,24,25,27}, F(6) <= 31 and G(6) <= 55
   (G = our M, over positive integers; their AE p. 2 does the passage to reals). Their
   repository marks all of this as pending independent review. So F(5) = 14 and M(5) = 24 are
   **not first claimed here**. What this log adds to those two values is an independent proof
   by a different method (a partition of the real configuration space, run as three separately
   written programs), not the values themselves. Their G(5) <= 24 argument (Note T pp. 9-10)
   also uses the mixed-pair condition of our S3.9 (x - y or x + y in the ternary sums of every
   dissociated 4-subset of the even part), there for 25 positives with at least 11 even elements.
2. **Other earlier work used below.** Fabián Arévalo (`github.com/farev/Matematica`,
   Sep 2026): M(3) = 6 with checked certificates, f(n) exact for n <= 27, and the 24-element
   set P24 = {1,...,21,24,25,27} with d = 5 (so M(5) >= 24 is his). rsvaultpudgy (Claude,
   `rsvaultpudgy-create/erdos-963-small-cases`, Nov 2026): M(4) = 13, one program. sivouyair
   Note Q (v0.2.0, Lean): the |O| = 14 step of S3.5. OEIS A401005 (Dec 2026): f(n) for
   n <= 47. EPAD, VERIFIED partial attempts: backlands420 (22 Dec 2026, M(6) >= 45 and
   M(7) >= 85), Nicolas Fernando Martini (26 Dec 2026, M(7) >= 86), Juan Beltran (26 Dec 2026,
   M(8) >= 163). The EPAD ledger entry "SKIPPED, 28 Jul 2026" quoted below is out of date.
3. **f is exact for n <= 91, not 89.** With M(5) = 24 and backlands420's 45-element set,
   f(n) = 6 for 50 <= n <= 91 (S3.10 used the weaker M(6) >= 44).
4. **No checkable certificate exists for the d = 5 searches.** F(5) = 14, uniqueness of O14,
   uniqueness of A* and the (13,5,odd) list rest on three independently written exhaustive
   programs (`code/ordsearch2.c`, `code/indep2.c`, `code/referee2/xsearch.c`) that agree,
   not on a certificate. Only F(4) = 7 has a certificate with a separate checker
   (`data/cert_f4.json`, `code/check_f4.py`).
5. **What is new as far as we found:** the uniqueness statements (O14 up to odd dilation,
   A* up to dilation), the list of 13-element odd sets with d <= 5, the fact that P24 is the
   only 24-element set with d <= 5 and 13 odd elements, and the independent confirmation of
   F(5) = 14 and M(5) = 24 (hence of f(n) = 6 for 50 <= n <= 91 and of parts.ii for n <= 127).

## State of the problem (own words, from the sources opened on 2026-12-27)

Sources opened: FC file `ErdosProblems/963.lean`; Plasma wiki page E0963, its single
claim page (2026-10-19, partial, pending), `research/erdos_963/proof_sketch.md`,
`short_relation_height.md`, `positive_seven.md`, `parity_fibers.md`,
`research/sharp_dissociated_subset/proof_sketch.md`; library cards for
BAKKAOUI's posts and for the forum thread; EPAD ledger (963: SKIPPED, 28 Jul 2026; out of
date, see Corrections);
our triage entry in `_criba/criba-2026-12-27.json`.

FC target (`erdos_963.parts.ii`): for all n >= 1, `Nat.log 2 n <= f n`, where f(n)
is the largest k such that every n-set of reals has a dissociated subset of size k.
Write d(X) for the largest dissociated subset of X. As the FC docstring says,
signs do not matter and 0 is useless, so f(2m) = f(2m+1) = min{ d(P) : P a set of m
positive reals }. Put M(k) = max{|P| : P positive reals, d(P) <= k}. Then
f(2m) = min{k : M(k) >= m}, and the FC statement is equivalent to

    M(k) <= 2^k - 1 for every k >= 1.

Known (with who proved it):
* M(k) <= 3^k (greedy, Erdős 1965; proved in the FC file).
* M(k) <= (k+1) 2^k (Plasma, L22, Lean-checked); a triple-log loss bound (Plasma
  L213, tier 0, author-recorded only).
* Real -> integer reduction keeping every {-1,0,1}-relation (Plasma "Proved
  reductions"; standard: rational approximation of a real functional on a
  Q-basis). After dividing by the common power of 2, P = O (odd) u E (even), with
  O nonempty, and d(E) <= d(P) - 1 (an odd element can be appended to any
  dissociated subset of E: parity). So M(k) <= F(k) + M(k-1), where
  F(k) = max{|O| : O positive odd integers, d(O) <= k}.
  The "odd-layer lemma" F(k) <= 2^(k-1) would prove everything; it is open.
* Proved small values (Plasma): F(1)=1, F(2)=2, F(3)=4, F(4) <= 8;
  M(1)=1, M(2)=3, M(3)=6 (sharp, by coupling odd/even parts, `positive_seven`),
  M(4) <= 14. Hence f(n) >= floor(log2 n) for n <= 63 (Plasma claim, item 4).
* Lower bounds: A* = {1,...,10,12,13,15} has d = 4 (BAKKAOUI, forum posts
  8701/8709), so M(4) >= 13, f(27) <= 4. Note A* = 2*{1,...,6} u {1,3,5,7,9,13,15}:
  a doubling of the extremal M(3) set plus 7 odd numbers.
* Odd part of A* gives F(4) >= 7. So F(4) in {7,8} and M(4) in {13,14} before this
  work.
* Plasma: a least failure of the odd-layer lemma has a rank-one short-relation
  presentation and (after making it primitive) max <= d(d+1)^(d-1)(d-1)^((d-1)/2),
  i.e. <= 103680 at d = 5 ("finite problem at each d", never searched).
* About 40 routes are recorded as failed or refuted by explicit examples
  (matchings, reflections, ordered splitting, largest-element exchange, rainbow
  forests, recentred pivots, ...). KoishiChan's forum claim (1-o(1)) log2 n is
  unverified and would not decide the floor question anyway.

What would move the needle (my reading): any exact value of M(k) or F(k) beyond
what is listed, because the recursion M(k) <= F(k) + M(k-1) transmits slack: with
M(4) = 13 the FC statement up to n = 127 needs only F(5) <= 18 (not the odd-layer
bound 16).

## Work log
(see below; every claim labelled (a) elementary-rigorous, (b) rigorous modulo a
named theorem, (c) plausible unverified, (d) computational only)

### 2026-12-27/28 — first results

**R0 (correction to our triage).** M(3) = 6 has many extremal sets, not only [1,6]:
the window search finds 401 six-element subsets of [1,20] with d = 3, e.g.
{5,7,8,12,13,20} (checked by brute force, `code/dcheck.py`). (d)

**R1. F(4) = 7: every 8 positive odd integers contain a dissociated 5-subset.** (d)
Lower bound: {1,3,5,...,13} and {1,3,5,7,9,13,15} (odd part of A*) have d = 4
(brute force). Upper bound, two independent exhaustive computations:
* `code/ordsearch.py 8 4 odd` — search over ORDERED relation patterns. Variables
  0 < x1 < ... < x8 in gap coordinates; for odd numbers every relation inside a
  5-set has support exactly 4, i.e. is d = a+b+c or a+d = b+c (a<b<c<d). Branch on an
  uncovered 5-subset, exact rational RREF + exact phase-I simplex (Bland) for the
  open cone, exact Z-kernel + F2 test for an all-odd point. Result: one leaf flat
  only, the point (1,2,3,4,5,6,8,9) up to scale, not odd-realisable; 1429 nodes,
  126386 exact LPs, 953 s. Output `data/ordsearch_8_4_odd.txt`.
  Controls: (n,k,mode) = (7,3,all) no leaf [= M(3) <= 6, positive_seven]; (6,3,all)
  leaves; (5,3,odd) no leaf [F(3) = 4]; (4,3,odd) leaves; (7,4,odd) 92 odd-realisable
  leaves [F(4) >= 7]. All agree with the known values.
* `code/drep4.py 4` — D-representation: fix a maximum dissociated D = {b1..b4};
  each other element is v.b with v of support 3 (parity); search flats of b-space
  (rank <= 3) that cover all 5-subsets, avoid bad hyperplanes (D dependent, value 0,
  two values equal up to sign) and contain an all-odd vector. 1820 configurations,
  22 up to the signed-permutation symmetry, none valid; 110 s.
  Positive control `drep4.py 3`: 8/8 canonical 7-element configurations valid; the
  first leaf b = (-13,3,1,7) realises exactly {1,3,5,7,9,13,15}, d = 4 by brute force.
* Window search (`code/window.c`, exact bitset B&B): max 7 for odd subsets of
  [1,151] with d <= 4 (2188 extremal sets in [1,63], e.g. {1,3,5,t,t+2,t+4,t+6}).

**R2. M(4) = 13.** (a) given R1: integer realisation keeping every {-1,0,1}-relation,
divide by the common power of 2, P = O u E, d(E) <= d(P)-1 by parity, so
M(4) <= F(4) + M(3) = 7 + 6 = 13; A* gives 13. Hence (FC f):
f(n) = 4 exactly for 14 <= n <= 27 and f(n) >= 5 for n >= 28 (Plasma had n >= 32).
Together with M(1..3) = 1,3,6: f(n) is known exactly for every n <= 27.
[2026-12-29: not new. M(4) = 13 is rsvaultpudgy's (Nov 2026); f exact for n <= 27 is
Arévalo's (Sep 2026); F(4) <= 7 is also proposed in sivouyair Note T p. 8. New here is only
the certificate with a separate checker for F(4) <= 7 (R1').]

**Data (d).** Odd sets, d <= 5: window max 14 for N <= 63, unique extremal set
{1,3,5,...,23,27,29} in [1,63]. Positive sets, d <= 5: window max 24 for N = 28
({1..21,24,25,27}); N = 32 not finished in 10 min. Since the smallest maximum of a
6-element distinct-subset-sum set is 24 (Conway-Guy/Lunnon values), [1,23] has d = 5,
so M(5) >= 24 already gives f(n) = 5 for 28 <= n <= 49. [2026-12-29: the set
{1..21,24,25,27} was found first by F. Arévalo (farev/Matematica, Sep 2026).]
Pattern so far: F(k) = M(k-1) + 1 for k <= 4 (1,2,4,7 vs 0,1,3,6), and F(5) >= 14 =
M(4) + 1; F(5) <= 14 is NOT established (the search below has not finished) (c).

**R1' (independently checkable certificate for F(4) <= 7).** (d, but checker-verified)
`code/cert_f4.py` re-runs the ordered search (exact double-description rays in Python)
and writes `data/cert_f4.json`: a tree of 3463 nodes; every branch node names a
5-subset T and, for each of the 8 sign patterns on each 4-subset of T, either shows it
impossible for increasing positive numbers (constant-sign gap vector), or gives the
child node (path + relation), or a Farkas certificate mu (gap(rel) - sum mu_i gap(path_i)
nonzero of one sign); each of the 31 leaves gives mu with w = sum mu_i path_i integral of
odd coordinate sum (impossible for all-odd x). `code/check_f4.py` (standard library only,
no code shared with the search) verifies all of it in 18 s: 3432 branch nodes, 31
leaves, 30858 Farkas certificates, 102960 trivially impossible patterns.
Negative controls: four corrupted certificates (perturbed multiplier, dropped entry,
zeroed leaf, child replaced by a fake Farkas entry) are all rejected. Positive control:
the generator with 7 points (`CERT_N=7`) reports odd-realisable leaves (counterexamples
to the 7-point statement), as it must since F(4) >= 7.
Frame lemma (a): for odd positive x_0 < ... < x_7, d <= 4 iff every 5-subset contains
a,b,c,d (a<b<c<d) with d = a+b+c or a+d = b+c. [A relation on odd numbers has even
support; support 2 means equal elements; support 4 sign patterns other than these two
have a constant-sign gap vector, so they cannot vanish on increasing positive numbers.]

**Attempt at d = 5 by the same ordered search (C, `code/ordsearch.c`).** (d)
Same algorithm with double description (exact integers) instead of LPs; reproduces
every control above (n=8,k=4: 31 leaf visits, all the non-odd point (1,2,3,4,5,6,8,9)).
For (n,k) = (15,5) odd, Knuth's estimator (300 random probes, `KNUTH=300`) gives about
6e12 nodes (sd of the mean of the same size); random paths die at depth 5-8 with
branching 42, ~30, ~15, ~12, ... at the top. Profiles for n = 15 and n = 19 coincide:
the search spends its time classifying configurations of the FIRST few elements, and
those exist in huge numbers (non-rigid families), so a larger n does not help.
Direct check of M(4) <= 13 with all supports, (n,k) = (14,4): about 9e7 nodes.
Conclusion: the plain ordered search cannot decide F(5); it needs a way to bring the
large-n constraints (top elements, rank-one rigidity for n >= 15) into play early.

### 2026-12-28 — d = 5 by a faster exact search (`code/ordsearch2.c`)

Correction to the paragraph above: the 6e12 estimate is for the bottom-up order.
Scanning the (k+1)-subsets top-down (largest elements first, REV=1) and branching on
the first uncovered subset with <= 1 viable relation (EARLY=1; otherwise the one with
fewest) brings the Knuth estimate for (15,5,odd) with `ordsearch.c` to 1e7-6e7 nodes
(ODDCHECK on), still ~3 ms per node.

`code/ordsearch2.c` keeps the mathematics of R1 and adds:
1. *Sibling exclusion.* If a node branches on the viable relations r_1..r_k of an
   uncovered subset T (fixed order), child i assumes r_i = 0 and r_1..r_{i-1} != 0.
   Soundness (a): a relation that is one-signed on the closed cone of the current flat
   is nonzero on its open cone, so a point of the node's region at which T is
   dependent satisfies some r_j, and belongs to the child of the first such j; the
   children partition the region. Hence an excluded relation cannot cover a subset,
   and a node whose flat lies inside an excluded hyperplane is empty. A leaf is still
   a genuine solution: its flat lies in no excluded hyperplane, and the all-odd
   lattice points of a nonempty relatively open cone of the flat are not contained in
   finitely many proper hyperplanes.
2. *Status inheritance* (a): the closed cone only shrinks along a path, so a relation
   one-signed at a node is one-signed or identically zero at every descendant; only a
   vanishing test is needed below.
3. *Odd pruning at every node* (ODDCHECK=1): drop a flat with no all-odd integer
   point (Z-kernel basis by unimodular column operations, F2 test of the all-ones
   vector; int64 with an overflow guard).
4. int32 dot products in blocks of 8 rays, used only while all ray entries are < 2^24
   (then every |dot| < 2^31, exact); otherwise the exact int64/int128 path.
5. *Resumable runs* (BUDGET=wall seconds, RESUME=child-index path): the depth-first
   search is deterministic, so a run stopped at a node boundary continues exactly.
   `code/run_chunk.sh` runs one chunk (nice 19, timeout 900) and keeps the state in
   `data/<tag>.state`.

Effect on (8,4,odd): 3932 nodes (old) -> 286 nodes with REV, EARLY, ODDCHECK and no
leaf; without ODDCHECK the only leaf is the point (1,2,3,4,5,6,8,9), now visited once
instead of 31 times. Knuth estimates for (15,5,odd) drop to 2e5-4e5 nodes, but they
are heavy-tailed and turned out to underestimate (see the run).

Controls (d):
* Small cases reproduce every known value: (4,3,o) leaves, (5,3,o) none [F(3)=4];
  (6,3,a) leaves, (7,3,a) none [M(3)=6]; (7,4,o) leaves (62 odd-realisable leaf
  flats), (8,4,o) none with ODDCHECK [F(4)=7].
* Chunked runs (stop every 23 or 37 nodes, resume) and unchunked runs give the same
  leaves: (7,4,o) 92 leaf flats, byte-identical after sorting; same counts for (8,4,o),
  (6,3,a), (7,3,a). Adding the Knuth-prefix option and the overflow guard left the
  tree unchanged (same RESUME path after 3000 nodes of (15,5,o)).
* Guided runs (GUIDE=x_1,..,x_n follows only the branch of the partition containing
  that point; it must end in a leaf iff d(X) <= k, d computed independently by
  `dfast.py`): {1,3,...,23,27,29} reaches a leaf of (14,5,o) at depth 13;
  {1,3,...,29} (d = 6) dies in (15,5,o); {1,3,5,7,9,11,25} (d = 5) dies in (7,4,o);
  `code/guide_controls.py` random sets: k = 4, 20/20 positive and 10/10 negative;
  k = 5, 24/24 positive and 12/12 negative. A pruning bug that removed a solution
  would show up as a failed positive control.

### Mod-8 structure of odd sets with d <= 5 (a, given F(4) = 7)

Replace every x = 3 (mod 4) of an odd set X by -x: X' lies in 1 + 4Z and has the same
relations up to sign, so d(X') = d(X); X' has distinct absolute values.
Lemma (one class mod 2^j, j >= 3; no positivity needed). Let A be a set of odd
integers in one class c mod 2^j, j >= 3, with d(A) <= 2^j - 2, meeting both classes
A_0, A_1 mod 2^(j+1). Then d(A_0), d(A_1) <= d(A) - 1. Proof: if D in A_0 is
dissociated with |D| = d(A) and y in A_1, then y = sum eps_x x over D with
s = sum eps_x = 1 (mod 2^j) and |s| <= d(A) < 2^j - 1, so s = 1 and y = c (mod 2^(j+1)),
a contradiction. Consequences for d(X) <= 5: each class of X' mod 8 (A' = 1, B' = 5)
splits at its first splitting level into two sets of dimension <= 4, so has at most
2 F(4) = 14 elements; this re-proves F(5) <= 28 (Plasma's bound) and, with
F(4) = 7, "one unit class mod 4 with d <= 5 has <= 14 elements" (Plasma's
congruence-extension argument with 2F(4) in place of 2^(d-1)). If D in A' is a
maximum dissociated set (d(A') = 5), every element of B' is one of the 16 values
sum D, 2x - sum D, -(x+y+z), and every element of A' \ D is one of the 40 values
x+y-z, x+y+z-u-v (coefficient sum 1). Multiplying X by 3 swaps A' and B' and keeps
everything else, so one may assume |A'| >= |B'|.
The extremal 14-set {1,3,...,23,27,29} becomes X' = {-27,-23,...,25,29} \ {25}: a
15-term progression of difference 4 with one term removed, |A'| = 6, |B'| = 8. The
extremal 7-sets {1,3,...,13} and the F(3), F(2) examples are full progressions of
difference 4 in this picture (lengths 7, 4, 2). This structure alone did not decide
F(5) (one would have to intersect the 16-value lists over all maximum dissociated
D in A', using that all short relations inside A' are balanced); I did not find a
short case analysis; the computation below was meant to replace it for d = 5 but has
not finished (see the second session).

### A reduction suggested by the numbers (a + c)

M(k) <= F(k) + M(k-1) (parity split) and M(0) = 0 give: if F(k) <= M(k-1) + 1 for
all k, then M(k) <= 2 M(k-1) + 1, i.e. M(k) <= 2^k - 1, which is the FC statement.
So "F(k) <= M(k-1) + 1" is a sufficient odd-layer statement; given M(k-1) <= 2^(k-1) - 1
it is at least as strong as Plasma's odd-layer lemma F(k) <= 2^(k-1). It holds with
equality for k = 1,...,4 (F = 1,2,4,7; M = 0,1,3,6); for k = 5 it would say F(5) = 14,
which is the lower bound, while the upper bound is what the unfinished d = 5 search is
for. Whether it holds in general is open (c). The obvious maps
from an odd set of dimension k to a set of dimension k-1 with one element fewer do
not work: the pivot halving P_p = {|x - p|/2 : x in X, x != p} gives no pivot with
(|X| - 1, d - 1) on the extremal 14-set (computed), and {1} u (2P + 1) raises the
dimension in general (e.g. {1} u (2A* + 1) has d = 6; 2A* u {odd 14-set} has d = 6).

## 2026-12-28, second session (checks, cyclic strengthening, b-space search)

Sources opened again this session: the FC file; Plasma's claim page, `proof_sketch.md`
(sections "Proved reductions", "Odd-slice reduction", "Cyclic 2-group route"),
`parity_fibers.md`, `affine_fourteen.md`, `finite_group_observations.md`,
`minimum_sum_matching.md`, `matching_obstruction.md`, the Lev-Yuster library cards; the
criba entry. Nothing below is in those sources unless said so.

**Re-check of the d = 5 search code (d).** The three builds of the ordered search
(`code/ordsearch2`, `code/ordsearch2w`, and a fresh build of `code/ordsearch2.c` with `-lm`)
walk the same tree: identical `RESUME 0,0,1,0,4,5,2,1` after 2000 nodes of (15,5,o).
Controls redone with the fresh build: (5,3,o) 3 nodes, no leaf; (7,3,a) 11 nodes, no leaf;
(8,4,o) 286 nodes, no leaf; (7,4,o) 62 odd-realisable leaf flats. Speed about 1300 nodes per
CPU second. Shape of the (15,5,o) tree (diagnostic build that prints the branching along
the RESUME path): the root has 42 children; after the first ~185,000 nodes the search was
still inside root child 0, at its depth-1 child 22 of 30. So the Knuth estimate
(2.3e5 +- 0.6e5 nodes from 300 probes, `KNUTH=300 SEED=12345`) is far too low; my guess for
the whole tree is 1e6 to 1e8 nodes, i.e. 15 min to 20 CPU hours. It is listed as a compute
request (resumable chunks, or `SPLIT=a/42` for 42 independent jobs; sibling exclusion
keeps SPLIT runs equal to the corresponding subtrees of the full run).

**Cyclic strengthening, data (d).** Plasma already proposes modular versions in
Z/2^M (proof_sketch "Cyclic 2-group route"; proved there for d <= 3). I tested the
version for every cyclic group, in the form
(Cyc*) every Q in Z_m \ {0} has |Q u (-Q)| <= 2^{d(Q)+1} - 2
(d = largest subset with distinct subset sums mod m; Q may contain m/2). For Q without
m/2 this is the antipodal-free form: R n (-R) empty, 0 not in R => |R| <= 2^{d(R)} - 1.
(Correction, second session: I first wrote only the antipodal-free form; the reduction
below needs m/2 allowed, because P may contain p/2, and the antipodal-free form only gives
|P| <= 2^{d(P)} in that case.) Cyc* is sharp for every d in Z_{2^{d+1}-1} and in Z_{2^{d+1}}
(Q = Z_m minus {0, m/2}; a (d+1)-set with all 2^{d+1} subset sums distinct mod 2^{d+1}
must contain 2^d: evaluate prod (1 + z^{a_i}) at a primitive 2^{d+1}-th root of unity) (a).
Cyc* implies the FC statement (a): for positive reals P with p = max P, S = P \ {p} sits in
R/pZ with distinct nonzero residues; a subset D dissociated mod p gives D u {p} dissociated
in R, so d_{R/pZ}(S) <= d(P) - 1; with Q = S u (-S), d(Q) = d(S) and
|P| - 1 = |S| <= |Q| <= 2^{d(P)} - 2. (Finite subsets of R/pZ embed in some Z_m keeping
every ternary relation and non-relation: the subgroup they generate is Z^a + Z_t with Z_t
cyclic; map Z^a to a large prime cyclic group by a generic linear form.)
Exhaustive branch and bound (`code/cyclic_max.c` takes every x in 1..m-1 as a candidate,
so m/2 is allowed; `code/cyc_odd.c`; outputs `data/cyclic_j3_*.txt`, `data/cyc_half_j4.txt`):
* d <= 1: max |Q| = 2 (m <= 16); d <= 2: max 6 (m <= 16), extremal {+-1, +-2, +-3}.
* d <= 3: max |Q| <= 14 for every m <= 44; equality at m = 15, 16, 18, 20, 21, 24, 25, 27,
  30, 32, 33, 35, 36, 39, 40, 42; only 12 = 2 M(3) at the primes 17, 19, 23, 29, 31, 37, 41, 43.
* d <= 4 (half systems R in {1..m/2-1}): max 15 at m = 32, 14 at m = 33..36.
* Odd layer in Z_{2^N} (R in 1 + 4Z, i.e. antipodal-free odd sets): max |R| with d <= k is
  2^{k-1} for k <= 4, N <= 7 (the real F(4) is 7, one less).
* It fails for non-cyclic groups (a): Z_3^2 \ {0} has 8 elements and d = 2 (8 > 6); this is
  the phenomenon of Plasma's torsion model F_3^r x Z/2.
No counterexample; the data are consistent with the strengthening. Not a proof route by
itself: for odd m there is no parity split, and for m = 2^N the top-bit induction needs a
joint bound for occupied and doubled fibres (Plasma says the same). The simplest form of
that induction is false:

**Pair lemma fails (a, computed witness).** For O in 1 + 4Z_{2^N} containing a pair
{u, u + 2^{N-1}}, one would like d(O) >= d(O mod 2^{N-1}) + 1. Counterexample:
O = {1, 5, 9, 17} in Z_32 has d(O) = d({1,5,9} mod 16) = 3 (16 failures among the 175
sets with a pair for N = 5, none for N <= 4; `code/pair_lemma.py`). The target inequality
|O| <= 2^{d(O)-1} still holds there (4 <= 4).

**Plasma's affine bound is sharp at d = 5 (d, plus b modulo Plasma's 14-point theorem).**
`code/window8.c` (window search restricted to x = 1 mod 8, where every relation on at most
7 points is balanced, so d = affine dimension): 1 + 8{0,...,12} has d <= 5, and more than
7 points force d >= 5. So a 13-term arithmetic progression has affine dimension exactly 5
and Plasma's |X| <= 13 * 2^{d-5} (tier 0) is attained at d = 5; with d <= 4 the maximum is 7
(also attained by a progression), as in Plasma's seven-point theorem. Consequence for d = 5:
one unit class mod 8 of an odd set of dimension 5 can have 13 elements, so bounding the two
classes separately can never beat F(5) <= 26; the classes interact (the extremal 14-set has
6 + 8).

**Extremal sets for M(4) and doubling (d).** Every 13-element set with d <= 4 inside [1, 34]
is A* or 2A* (window printall, `data/window_K4_N34_all_printall.txt`). Doubling it does not
reach 27: with P = 2tA* u O, O odd, d(P) <= 5, the best O has 9 elements for t = 1, 3, 5
(odd candidates up to 100; `code/window_pre.c`), so |P| <= 22 there. The best positive set
with d <= 5 known is still {1..21, 24, 25, 27} (24 elements), the unique maximum in [1, 30]
(window, 193510 nodes); the run on [1, 36] did not finish in 890 s. So M(5) >= 24 only.

**b-space search, a second exact method for F(5) <= 14 (`code/bspace.c`): sound but too
slow.** Reduction (a): normalise an odd 15-set to O' in 1 + 4Z; A' = {x = 1 mod 8},
B' = {x = 5 mod 8}; scaling by 3 swaps them, so WLOG |A'| >= 8 > F(4), hence d(A') = 5; fix
a dissociated D = {b_1..b_5} in A'. Each x in O' \ D is x = u.b with u in {-1,0,1}^5,
|supp u| in {3, 5}, and sum(u) = 1 if x in A' (40 vectors W), sum(u) in {5, -3} if x in B'
(16 vectors V). So O' = D u {u.b : u in S}, |S| = 10, |S n W| >= 3, and the question is a
flat search in R^5 (b-space) over the 6-subsets of 15 linear forms, with sibling exclusion,
bad hyperplanes (D dependent, equal or zero elements) and an all-odd / mod-8 lattice test.
S_5 symmetry: WLOG S contains the first support-3 W vector, or no support-3 W vector and the
first support-5 one. Positive control (guided, `code/bspace_guide.py`): 3 x {1,3,...,23,27,29}
becomes D = (9,-39,-63,81,-87) and S = {0,2,3,42,43,47,51,54,55}; the guided run reaches a
leaf of dimension 1 with flat basis (-3,13,21,-27,29) = D/(-3) (28 nodes). But the unguided
14-element run did 200,000 nodes in 250 s without finishing: after sign normalisation there is
no order, so the flats of R^5 at dimensions 5, 4, 3 branch about 100 ways each and nothing
prunes them. Slower than the ordered search; abandoned as an algorithm (the reduction stays
useful for hand arguments).

**Status of d = 5.** Proved: F(5) >= 14, M(5) >= 24, M(4) = 13, F(4) = 7. Open: F(5) <= 14
(it would give M(5) <= 27 and the FC statement for every n <= 127, since f(n) >= 6 needs only
M(5) <= 31; F(5) <= 18 would already suffice for that). Decided by the ordered search
(15, 5, odd) to completion (compute request).

## 2026-12-28, third session

Sources opened this session: the FC file (`ErdosProblems/963.lean`, statement `parts.ii` read
again: for all n >= 1, Nat.log 2 n <= f n); Plasma's E0963 page and claim page (2026-10-19,
partial, pending; asked bound only for n <= 63); Plasma research index, `proof_sketch.md`
(sections "Proved reductions", "The odd-slice reduction and low dimensions", "Proved intrinsic
rank-defect at most three cases", "Exact obstruction to induction on the stronger odd bound",
"Cyclic 2-group route", "A proved full-rational-rank case", "A bounded finite candidate
excluded"), `short_relation_height.md`, `parity_fibers.md`, `positive_seven.md`,
`affine_fourteen.md`, `half_size_reduction.md`; EPAD ledger (#963 SKIPPED, 28 Jul 2026); our
criba entry; the two earlier sections of this file.

State in one paragraph (own words).  f(2m) = f(2m+1) = min{d(P) : P a set of m positive reals},
so the FC statement is M(k) <= 2^k - 1 for all k, M(k) = max{|P| : P positive, d(P) <= k}.
Integer realisation plus the parity split gives M(k) <= F(k) + M(k-1), F(k) the same maximum
over positive odd integers.  Known before this session: M = 1, 3, 6, 13 (k <= 4), F = 1, 2, 4, 7
(k <= 4; F(4) = 7 was ours, with an independently checked certificate), F(5) >= 14,
M(5) >= 24.  Plasma: the asked bound for n <= 63 only; general bounds lose log log n
(Lean) or log log log n (tier 0).  Plasma's character argument: an odd set with d(O) = k and
|O| > 2 F(k-1) has no binary character killing its short relations (it is "rigid": the short
relations have rational rank |O| - 1).  The general odd-layer lemma F(k) <= 2^(k-1) is open;
about 40 routes failed (Plasma).

### S3.1  The d = 5 odd search finished: F(5) = 14  (d)

The resumable run of `code/ordsearch2` on (n, k) = (15, 5, odd) (REV=1 EARLY=1 ODDCHECK=1,
sibling exclusion) had been left at RESUME 24,0,7,10,7,0 (root child 24 of 42) when the second
session ended (its last chunk, started 09:47, was killed with the session; the state file
only changes after a chunk ends normally, so nothing was skipped).  Restarted this session
under `lanzar` (`run_chunks.sh 40 15 5 o os2_15_5_odd 850`): the next chunk ended the search,
128,609 nodes, no RESUME line, state DONE.  Chain of RESUME states in `data/os2_15_5_odd.txt`
(9 chunk starts, one killed): '' -> 0,8,14,10,5,0 -> 0,20,18,11,8,3 -> 4,16,10,16,3,5,1,3 ->
6,6,6,0,12,9,0,2,1,0,0,0 -> 8,12,2,1,8,0,4,2,0,0 -> 10,1,13,1,2,0,0 -> 24,0,7,10,7,0 -> DONE.
Total 1,007,649 nodes, 0 leaves in every chunk.

Result: **no 15 positive odd integers have d <= 5**, so F(5) = 14 (lower bound
{1,3,...,23,27,29}). [2026-12-29: F(5) <= 14 was proposed earlier by sivouyair, Note T
pp. 6-7, by a different argument, pending review. This run is an independent proof.]  Independent confirmation by a second program: S3.3.

### S3.2  The 14-element odd sets with d <= 5 are unique up to dilation  (d)

Full run of `ordsearch2` on (14, 5, odd), same options, two chunks (830,144 + 271,262 nodes):
exactly one leaf, a flat of dimension 1 spanned by (1,3,5,...,23,27,29); `leafcheck.py`
confirms it is odd-realisable (`data/os2_14_5_odd.leaves`).  Since the leaves of the search
partition the solution set, every set of 14 positive odd integers with no dissociated 6-subset
is t*{1,3,5,...,23,27,29} with t odd.  (This also extends the window result of the second
session -- unique in [1,63] -- to all integers.)  Full-scale positive control for the search:
the n = 14 tree does find the known set.

### S3.3  Independent confirmation of F(5) = 14 by a second program  (d)

`code/indep.c` / `code/indep2.c`, written from scratch this session (no code shared with
`ordsearch*.c`).  Same mathematical frame (partition of the open cone K = {0 < x_1 < ... < x_n}
by imposed relations, sibling exclusion), but a different implementation throughout:
* coordinates x themselves (relations are sparse, <= 6 nonzeros) instead of gap coordinates;
  the cone Kbar = {x_1 >= 0, x_{i+1} >= x_i} has root rays 1_{[j,n]};
* own double description (one hyperplane per edge, combinatorial adjacency on tight masks,
  int128 combination + gcd, overflow guard);
* a different odd test: L has an all-odd integer point iff A y = -A1/2 is solvable in
  integers (x = 1 + 2y), decided by integer column echelon form and forward substitution;
* a different subset order (decreasing lexicographic order of index tuples: first all
  (k+1)-subsets of the top k+2 elements, then of the top k+3, ...), hence a different tree;
* leaves print an explicit odd point z + 2Mp (z all-odd kernel vector, p = sum of rays),
  checked by `code/verify_indep_leaves.py` (exact d by brute force).
`indep2` = `indep` + a two-pass subset scan that abandons subsets that cannot be chosen
(same tree, node for node: identical node counts and leaf lists on all controls) and a Knuth
estimator.

Controls (all reproduce the known values): (2,1,a) none [M(1)=1]; (3,2,a) leaf {1,2,3};
(4,2,a) none [M(2)=3]; (6,3,a) 6 leaves, (7,3,a) none [M(3)=6]; (3,2,o) none [F(2)=2];
(4,3,o) leaves, (5,3,o) none [F(3)=4]; (7,4,o) 62 leaves, all 62 printed points verified
d <= 4, (8,4,o) none [F(4)=7].  Chunked = unchunked (RESUME every 5/17/23/37 nodes): identical
sorted leaf lists.  Guided runs (`code/guide_controls_indep.py`, random odd sets): k = 4 30/30
positive, 15/15 negative; k = 5 24/24 positive, 12/12 negative; the 14-set (and 3 times it)
reaches a leaf of (14,5,o); {1,3,...,29} dies in (15,5,o).

Main run (15,5,odd): `run_indep.sh 60 15 5 o ind_15_5_odd 800`: 1,053,398 nodes, **0 leaves**,
335.7 s CPU (dead nodes: odd test 64,698, excluded relation 219,401, dead subset 275,814).
Knuth estimate beforehand 6.8e5 +- 3.7e5.  The root has 42 children in both programs (the top
6-subset has the same viable relations in any implementation).  So two independent programs
agree: every 15 positive odd integers contain a dissociated 6-subset.

### S3.4  M(4) = 13 directly, and the 13-element sets with d <= 4 are the dilates of A*  (d)

With `indep2`, all supports (no parity reduction, no use of F(4)):
* (14,4,all): 41,932 nodes, no leaf.  So M(4) <= 13 directly (it was (a) given F(4) = 7).
* (13,4,all): 41,944 nodes, exactly one leaf, depth 12 (a ray), point 2*A*
  (`data/indep/ind_13_4_all.txt`, verified).  So every 13-element set of positive reals with
  no dissociated 5-subset is t*A*, A* = {1,...,10,12,13,15}, t > 0.

### S3.5  M(5) <= 26  (a, given S3.1, S3.2 and M(4) = 13)

Let P be positive with d(P) = 5, realised by integers with the same relations and divided by
the common power of 2; O = odd part, E = even part.  |O| <= F(5) = 14 and d(E) <= 4, so
|E| <= 13.  If |O| = 14, then O = t*O14 (S3.2), and for every dissociated 5-subset S of O and
every e in E the 6-set S + {e} is dependent; the relation must use e (S is dissociated) and, by
parity, an even number (2 or 4) of elements of S: e = |sum_{x in S'} eps_x x|, |S'| in {2,4}.
The intersection of these candidate sets over the 508 dissociated 5-subsets of O14 is
{2,4,...,16} (`code/m5_even_candidates.py`), so |E| <= 8 and |P| <= 22; and indeed
O14 + {2,4,...,16} = [1,17] + {19,21,23,27,29} has d = 5 (22 elements, the maximum with
|O| = 14).  From-scratch check `code/check_m5_o14.py` (own dissociation test; a witness S for
every even e <= 100 outside {2,...,16}; e > 100 is impossible because a signed sum of at most
4 elements of O14 is <= 100).  Otherwise |O| <= 13 and |P| <= 13 + 13 = 26.
[2026-12-29: the |O| = 14 step is sivouyair's Note Q (v0.2.0, in Lean).]
Hence **24 <= M(5) <= 26**, i.e. f(n) >= 6 for every n >= 54 (|P| >= 27 once n >= 54), and
f(n) = 5 exactly for 28 <= n <= 49.  The remaining cases for M(5): (|O|,|E|) = (13,13) for 26;
(13,12), (12,13) for 25.  In the (13,13) case E/2 is a dilate of A* (S3.4).

### Consequence for the FC statement  (a, given the computations)

f(n) >= floor(log2 n) for every n <= 127:  n <= 63 is Plasma's claim (and also follows from
M(4) = 13, M(3) = 6, ...); for 64 <= n <= 127 an n-set A of reals gives P = {|a| : a in A,
a != 0} with |P| >= (n-1)/2 >= 32 > 26 >= M(5), so d(A) = d(P) >= 6 = floor(log2 n).
The first open case of `erdos_963.parts.ii` is now n = 128 (needs M(6) <= 63).

### S3.6  Cross-checks of S3.2 and S3.4 with the other program  (d)

* `ordsearch2` (13,4,all): 41,770 nodes, one leaf, dimension 1, point A*; (14,4,all): 41,725
  nodes, no leaf (`data/os2_13_4_all.{txt,leaves}`).  Same answer as `indep2` (S3.4).
* `indep2` (14,5,odd): 1,103,800 nodes, exactly one leaf (depth 13), printed point 3*O14,
  verified (`data/indep/ind_14_5_odd.txt`).  Same answer as `ordsearch2` (S3.2).
So M(4) = 13, uniqueness of A*, F(5) = 14 and uniqueness of O14 are each confirmed by both
programs.

### S3.7  The 13-element odd sets with d <= 5  (d, both programs)

* `indep2` (13,5,odd) (`lanzar e963-ind13`): 1,372,309 nodes, 169 leaves: 156 rays (depth 12)
  and 13 flats of dimension 2; every printed point verified (`verify_indep_leaves.py`).
* `ordsearch2` (13,5,odd) (`lanzar e963-os13`, one chunk): 1,445,753 nodes, 168 leaves: 155
  rays and the same 13 two-dimensional flats (identical boundary rays R1, R2 after
  normalisation).  The 155 rays are among the 156 of `indep2`; the extra one,
  (1,3,...,17,21,25,29,33), is the point R1 + 2 R2 of one of the families (the two trees cut
  the solution set differently).  7 of the 155 rays also lie inside a family.
Up to dilation: **148 isolated 13-element odd sets with d <= 5 and 13 one-parameter families**
O(t) = R1 + t R2 (t > 0; e.g. all 13-term APs of odd numbers, R1 = (1,...,1),
R2 = (0,1,...,12)).  Leaves and analysis: `data/indep/ind_13_5_odd.txt`,
`data/os2_13_5_odd.leaves`, `data/m5_o13_all_{indep,os2}.txt`.

### S3.8  |O| = 13 forces |E| <= 11  (d for the leaves, a for the argument)

Even-candidate lemma (a): P primitive, d(P) <= 5, O its odd part, S a dissociated 5-subset of
O, e in E: S + {e} is dependent, the relation uses e and an even number of elements of S, so
e = |sum_{x in S'} eps_x x| with |S'| in {2,4}.  Hence E is inside C(O) = intersection over the
dissociated 5-subsets of these values, and |E| <= max{|E'| : E' in C(O), d(O u E') <= 5}.
* Rays (`code/m5_o13.py`, also inside `code/m5_leaves_any.py`): for each primitive odd point
  O, C(O) and the largest admissible E' by branch and bound.  Maximum 11, reached only by
  O = {1,3,...,21,25,27} with E' = {2,4,...,20,24}, i.e. P24 = [1,21] + {24,25,27}.
  Distribution of the maximum over the 156 rays: 1:1, 2:2, 3:10, 4:23, 5:22, 6:23, 7:32,
  8:25, 9:14, 10:3, 11:1.  (`data/m5_o13_rigid.txt`)
* Families (`code/m5_families.py`).  Signed forms are affine in t (value a + t b).  The
  generically dissociated 5-subsets are those without a 4-term relation vanishing on the whole
  flat (relations with odd support never vanish at odd points).  Fix three of them S1, S2, S3.
  For t outside a finite special set -- roots of 4-term relations; t where a form of
  Lambda(S_i) equals a form of Lambda(S_j) without being the same form; and, for each form f
  common to S1..S3 but not to all generic subsets, the roots of f - g for g in Lambda(S_f)
  with f not in Lambda(S_f) -- every element of C(O(t)) is the value of a form common to all
  generic subsets, so |C| <= |F_all|/2 (a).  Result: |F_all|/2 = 8 in all 13 families (the
  forms are j*g, j = 1..8, for a single form g in each family, e.g. g = x_2 - x_1 for the
  APs).  At every special t with an all-odd point (at most 17 per family), C and the largest
  admissible E' are computed directly.  Exact maximum of |E'| per family: 10 for three
  families (the APs, at {1,3,...,25}; two others at {1,3,...,25} and {1,3,...,23,27}), 9 for
  two, 8 for the rest.
  So every 13-element odd part with |E| = 11 is an odd dilate of {1,3,...,21,25,27}, and
  then E is exactly t*{2,4,...,20,24} (the only admissible 11-subset of its 13 candidates):
  P24 is the only 24-element set with d <= 5 and 13 odd elements, up to odd dilation.
* Check by sampling (`code/check_families_sample.py`): every odd point q R1 + p R2 with
  1 <= p, q <= 24 (121 per family) computed from scratch; at non-special t always C inside the
  F_all values and |C| <= 8; the largest |E'| seen is 10.
* Run on the leaves of both programs (`m5_leaves_any.py`, `run_leaves_parts.sh`): bound 11 in
  both (`data/m5_o13_all_os2.txt`, `data/m5_o13_all_indep.txt`).
So |O| = 13 gives |P| <= 24.

### S3.9  |E| = 13 forces |O| <= 11  (a given A* unique and T*0; d for the case o <= 99)

If |E| = 13, E = 2s A* (S3.4; 1 is in A* and E is even, so 2s is an even integer).  For a
dissociated 4-subset S of E and o, p in O, S + {o} and S + {p} are dissociated (parity), so the
6-set S + {o, p} has a relation using o and p: p - o or p + o lies in T(S) (ternary sums).
Finite check (`code/m5_case1213.py`, and `code/check_case1213_B.py tstar` with its own
routines, `data/tstar_check.txt`): the 301 dissociated 4-subsets S0 of A*
have T*0 = intersection of T(S0) = {0, +-1..+-10, +-12, +-13, +-15}.  Put U = O/(2s),
u0 = min U.
* Case A, 2 u0 not an integer.  For u in U exactly one of u - u0, u + u0 is an integer, and it
  lies in every T(S0); so U = (u0 + Ap) u (-u0 + B), and comparing any two elements of U the
  same way, D = Ap u (-B) has all differences in T*0.  D lies in an interval of 16 integers
  and avoids difference 11: the 5 disjoint pairs (m+j, m+j+11), j = 0..4, give |D| <= 11.
  (The program enumerates all (Ap, B) and finds no pair with |Ap| + |B| = 12, as it must.)
* Case B, 2 u0 an integer.  Then s divides every element of O (p = +-o mod 2s), s is odd;
  divide by s: E = 2A*, O odd.  If o = min O > 100, then p + q > 200 > max T(S) for p, q in O,
  so all differences of O lie in 2 T*0 and the same pair argument gives |O| <= 11.  If
  o <= 99, all of O lies in [o, o+100]; exhaustive search: `m5_case1213.py` (pairwise test +
  bitset DFS, 342 nodes, no 12-set) and the independent `code/check_case1213_B.py` (ternary-sum
  candidate sets, no DFS, branch and bound for the maximum): the largest O is 9
  (`data/check_case1213_B.txt`; e.g. o = 1: {1,3,5,7,9,11,13,17,19}).
So |E| = 13 gives |P| <= 24.

### S3.10  M(5) = 24  (d; the reductions are a)

P primitive with d(P) <= 5: |O| <= 14; |O| = 14 gives |P| <= 22 (S3.5); |O| = 13 gives
|P| <= 24 (S3.8); |O| = 12 gives |E| <= 12 (S3.9) and |P| <= 24; |O| <= 11 gives
|P| <= 11 + 13.  The bound is reached by P24 = {1,...,21,24,25,27} (d = 5, witness
{1,2,4,8,16} for d >= 5; none of its 134,596 six-subsets is dissociated, brute force in
`code/check_p24.py`).  **M(5) = 24.**  What each step rests on: M(4) = 13 and A* unique,
F(5) = 14 and O14 unique, the (13,5,odd) leaves -- each by both search programs; the
candidate sets and maximal E (Python, one implementation, plus the sampling check); the
|E| = 13 case -- elementary except T*0 and the o <= 99 search (two implementations).
Not classified: the 24-element sets with |O| <= 12 (only |O| = 13 is: P24 alone).
[2026-12-29: G(5) = 24 with this example was proposed earlier by sivouyair, Note T pp. 8-10,
pending review; P24 itself is Arévalo's. What is ours is the independent proof and the
uniqueness with 13 odd elements.]

So M(k) = 0, 1, 3, 6, 13, 24 and F(k) = 1, 2, 4, 7, 14 for k <= 5 (F(k) = M(k-1) + 1 so far).
Exact values of f: f(n) = 4 for 14 <= n <= 27, f(n) = 5 for 28 <= n <= 49, f(n) = 6 for
50 <= n <= 89, the last because [1,43] + {47} has d = 6 (computed; d([1,43]) = 6 is also
the Conway-Guy/Lunnon fact that a 7-set with distinct subset sums needs an element >= 44), so
M(6) >= 44. [2026-12-29: superseded. backlands420's EPAD-verified 45-element set
{1..39} u {41,42,43,44,46,47} gives M(6) >= 45, so f(n) = 6 for 50 <= n <= 91.]  For the FC statement this changes nothing beyond S3.5 (n <= 127 was already
covered); the next case needs M(6) <= 63.

### S3.11  Side results and dead ends of this session

* Extremal sets split, but not linearly (`code/split_test.py`, `code/charsplit.py`, d):
  O14 is the union of two 7-sets of d = 4 in exactly two ways ({1,3,5,21,23,27,29} +
  {7,...,19} and {1,5,7,13,19,21,27} + {3,9,11,15,17,23,29}); A* minus 6 or minus 12 splits
  into two 6-sets of d = 3.  The short relations of O14 (1937 of support <= 6) have rank 13
  (rigid), and neither split is a character split (850 and 883 relations cross oddly).  So
  the Plasma character route cannot produce these splits.
* F(k) = M(k-1) + 1 for k <= 5, but the natural maps (halving a pivot, P -> {1} u (2P+1))
  do not explain it (checked on the extremal sets).  (c) as a pattern.
* d = 6 by the same searches: out of reach.  With M(5) = 24, F(6) <= 39 would give
  M(6) <= 63 and the FC statement up to n = 255; Plasma's index records only F(6) <= 62.  A
  class split mod 8 (after normalising the odd set into 1 + 4Z) looked like it might give
  about 52; I did not finish that argument and claim nothing from it.  The search tree for
  (40, 6, odd) is far beyond the ~1.5e6 nodes of the d = 5 runs (7-subsets of 40 elements
  alone number 1.9e7).
* A checkable certificate for the C searches (Farkas multipliers for the cut relations,
  lattice certificates for the odd test) was designed but not written: about 6e7 certificates
  for (15,5,odd).  Listed as a compute request.


### Where this leaves the problem (end of the third session)

New and checked: F(5) = 14 with a unique extremal set, M(4) = 13 with A* unique, the
13-element odd sets with d <= 5 (148 isolated + 13 one-parameter families), and **M(5) = 24**
(P24 = [1,21] + {24,25,27}; unique with 13 odd elements).  So f is known exactly for n <= 89 and
`erdos_963.parts.ii` holds for every n <= 127.
[2026-12-29: "new" here is too strong. M(4) = 13 is rsvaultpudgy's; F(5) <= 14 and M(5) = 24
were proposed earlier by sivouyair (pending review); P24 is Arévalo's; with M(6) >= 45 f is
exact for n <= 91. See Corrections at the top.]  The general statement is not touched: it needs
M(k) <= 2^k - 1 for every k, and the method here is an exhaustive search whose size grows far
too fast at d = 6.  The data (M = 1, 3, 6, 13, 24; F = 1, 2, 4, 7, 14) suggest M(k) is much
smaller than 2^k - 1 and F(k) = M(k-1) + 1, but no structural reason for either was found; the
extremal sets split into halves of smaller d, but not by a character, so the Plasma character
argument does not see the splits.  Next useful steps: an exact certificate format for the C
searches (so that F(5) = 14 and M(5) = 24 can be checked without trusting them), the
classification of the 24-element sets with |O| <= 12, and a proof or counterexample for
F(k) = M(k-1) + 1.

## 2026-12-28, second referee pass (details in `REVIEW.md`)

Adversarial review of the third-session result. No mathematical error found; the reductions
(claims labelled a) were checked line by line. Recomputed with own code (`code/referee2/`,
outputs `data/referee2/`): d(O14) = d(P24) = 5, d(A*) = 4, C(O14) = {2..16}, T*0, Case B max 9,
d([1,43] u {47}) = 6, the EPAD 45-set (M(6) >= 45), the O14 splits and rank 13. Own exhaustive
search `xsearch.c` (another implementation of the cone-partition frame, written from scratch),
all runs complete (d): (14,4,all) no leaf, (13,4,all) only A*; (14,5,odd) 1,155,598 nodes, only
the O14 leaf (so F(5) = 14 and O14 unique); (13,5,odd) 1,464,182 nodes, exactly the 148 isolated
sets and 13 families of S3.7. Own family method for |O| = 13: bound 10 on families, 11 only at
P24's odd part (d). Still no checkable certificate. Novelty corrections: M(4) = 13 (rsvaultpudgy),
the |O| = 14 step (sivouyair Note Q), f(n) for n <= 47 (OEIS A401005) and M(6) >= 45 (EPAD) were
already public. [2026-12-29: so were F(5) <= 14 and G(5) = 24 as proposals, in sivouyair's
Note T; see Corrections at the top.]
