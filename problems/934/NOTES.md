# Erdős #934: new lower bounds for h_5(6) and h_5(7)

**Update 2026-12-29 (read first).** EPAD submission g8cgce (David Balsa, 28 Dec 2026,
VERIFIED) already contains h_5(5) ≥ 946, from a Cayley graph of the same group of order 378
(Z_63 ⋊_44 Z_6). So claim C1 below is a replay and is withdrawn as a new result. The two
claims that remain new are C2 (h_5(6) ≥ 2161) and C3 (h_5(7) ≥ 4390); see Section 7.

Note on this folder: `code/apex_pack.py, caysearch.c, check_edges.py, check_pairs.c,
drive.py, drive_lift.py, gq_twins.py, groups.py, liftsearch.c, mkgrp.py, partial_twins.py,
witt*.py` and `data/h3_d16_3885.txt, h4_d7_1274.txt, witt506_base.txt` were already here and
come from an earlier session (t = 3, d = 16 and t = 4, d = 7). They are not part of this
note, except that `groups.py`, `drive.py` and `caysearch.c` were reused as the search engine
and `check_edges.py` is used as a second checker. The files of this attack are
`code/t5_*` and `data/h5_*`.

## 1. Statement

Formal Conjectures, `FormalConjectures/ErdosProblems/934.lean`:

```lean
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

theorem erdos_934 : ∀ t d : ℕ, 1 ≤ t → h t d = erdos_934.answer t d
```

So h_t(d) − 1 is the largest number of edges of a graph with maximum degree ≤ d in which
any two edges have endpoints at distance ≤ t − 1 (equivalently, diam L(G) ≤ t).

**Lemma 0 (a).** If a finite simple graph G on n vertices has maximum degree ≤ d, E edges,
and every two edges uv, wx have some a ∈ {u, v}, b ∈ {w, x} with dist(a, b) ≤ t − 1, then
h_t(d) ≥ E + 1.
*Proof.* Let m ≤ E. Label V(G) by Fin n. G has ≥ m edges and degrees ≤ d, but
¬HasFarEdges G t: for any u, v, w, x with G.Adj u v and G.Adj w x the hypothesis gives
a, b with edist a b ≤ t − 1 < t. So m is not in the set defining h t d. Every member of
the set is therefore ≥ E + 1, and so is its infimum, provided the set is nonempty (in Lean,
sInf ∅ = 0). Nonemptiness, elementary: put M = 2d(1 + d + ... + d^{t−1}) + 1. If G has
degrees ≤ d and ≥ M edges, fix an edge uv; the ball B of radius t − 1 around {u, v} has
≤ 2(1 + d + ... + d^{t−1}) vertices, so ≤ M − 1 edges meet B; some edge wx misses B, and
then every end of wx is at (extended) distance ≥ t from u and from v. So M is in the set. ∎

Comparison of sources: the one-line summary in `abiertos.txt` ("least number of edges
forcing two edges at distance at least t") and the Plasma page E0934 ("the distance between
two edges is the length of a shortest path joining an endpoint of one to an endpoint of the
other ... h_t(d) − 1 is the largest number of edges of a graph of maximum degree at most d
whose line graph has diameter at most t") agree with the Lean definition. No mismatch. The
problem asks for an exact formula; the results below are lower bounds for three cells only.

## 2. What was known for t = 5 (checked 2026-12-28; superseded in part by Section 7)

This section is the state as of 2026-12-28. Since then, g8cgce gives values for t = 5 and
d = 5, 6, 7 (Section 7.1), and the Comellas table lists 718 vertices for degree 7,
diameter 4. Section 7 is the current state.

* Upper bound h_t(d) ≤ (3/2) d^t + 1 [CCJK22, Thm 6] (d = 5, 6, 7: 4688, 11665, 25211).
  Bipartite (indeed C_11-free) graphs have at most |E(T_{5,d})| ≤ d^5 edges [CCJK22, Thm 10].
* liminf h_t(d)/d^t ≥ 1 [Cames van Batenburg–Korsky, arXiv:2608.03965, Cor. 1.2], through
  bipartite graphs B(H_{k,q}) that exist only for very large d.
* As of 2026-12-28 morning, no paper or submission gave a value for t = 5 and d ≥ 5 (false
  since g8cgce, see Section 7.1):
  - https://erdosproblemaday.com/problem/934 (re-fetched 2026-12-28 afternoon; still four
    submissions): 89xnh8 (t = 3, d = q + 1), 8dk66s (t = 4, 6), c89k9u (h_8(3), h_7(3),
    h_5(4) ≥ 337), jn8f5f (t = 3, 4; d = 7, 11, 13). The site's report /report/934 only lists
    h_5(2) = 12.
  - Plasma wiki E0934 claims: CGTT90 (t = 2), CCJK22 (h_3(3)), KMP26 (t = 3), Korsky
    (asymptotic), bitterlemma (h_3(4) = 71). Nothing for t = 5.
  - KMP26 (arXiv:2607.02698) is t = 3 only; CCJK22 gives no small-d table.
* Baseline from the degree–diameter tables (each of these graphs has diam L(G) ≤ 5):
  - bipartite graphs of diameter 5 (in a bipartite graph two edges always have endpoints on
    the same side, at even distance, hence ≤ 4). Largest known orders, combinatoricswiki
    "The Degree Diameter Problem for Bipartite Graphs" (table as of Jan 2012):
    d = 5: 336, d = 6: 684, d = 7: 1134 → 840, 2052, 3969 edges;
  - graphs of diameter 4 (Wikipedia, "Table of the largest known graphs of a given diameter
    and maximal degree"): d = 5: 252, d = 6: 441, d = 7: 684 → 630, 1323, 2394 edges
    (the Comellas table, updated 2026-12-26, now lists 718 for d = 7, so ≤ 2513 edges);
  - B(H) of [CvBK, Lemma 4.1] with H of degree d − 1, diameter 4: 520, 1512, 3087 edges;
  - the odd graph O_6 = KG(11, 5) (d = 6; the KMP Lemma 3.1 argument gives diam L ≤ 5):
    1386 edges.
  Local surgeries (subdividing an edge, the apex trick) add at most about ⌊d/2⌋ to these.
  So the previous best values are about 841, 2053, 3970 (up to a few units).

## 3. New results

All three graphs are Cayley graphs Cay(Γ, S) of a metacyclic group
Γ = Z_m ⋊_r Z_k: elements (a, b), a mod m, b mod k, product (a, b)(c, d) = (a + r^b c, b + d),
with an inverse-closed S, |S| = d, 1 ∉ S. Edges {g, gs}. Vertex (a, b) has label a·k + b in
the certificate files.

| cell | group Γ (m, k, r) | n = \|Γ\| | S (as pairs (a, b)) | edges | new bound | previous |
|---|---|---|---|---|---|---|
| d = 5 | Z_63 ⋊_44 Z_6 | 378 | (56,3), (28,2), (35,4), (33,1), (15,5) | 945 | h_5(5) ≥ 946, not claimed (in g8cgce) | g8cgce: 946 |
| d = 6 | Z_90 ⋊_17 Z_8 | 720 | (19,6), (89,2), (14,0), (76,0), (25,3), (25,5) | 2160 | **h_5(6) ≥ 2161** | 2053 (table); g8cgce: 1873 |
| d = 7 | Z_209 ⋊_12 Z_6 | 1254 | (176,3), (177,1), (142,5), (143,5), (165,1), (59,4), (73,2) | 4389 | **h_5(7) ≥ 4390** | 3970 (table); g8cgce: 3361 |

(In the d = 5 set, (56,3) is an involution and the other four form two inverse pairs; in
d = 6 all six form three inverse pairs; in d = 7, (176,3) is an involution and the rest
are three inverse pairs. `t5_rebuild.py` checks closure under inverses.)

Each graph is d-regular and simple, and every two edges have endpoints at distance ≤ 4, so
by Lemma 0, h_5(d) ≥ E + 1. For d = 6, 7 the gains over the best previously available value
are +108 and +420 edges (5%, 11%); for d = 5 there is no gain (g8cgce). In units of d^5:
0.30, 0.28, 0.26 (the
asymptotic results say ≥ 1 − o(1) for large d; nothing is claimed about that here).

### Claims and labels

* **C1 (d), NOT NEW: same value as EPAD g8cgce (Balsa, 28 Dec 2026).** The file `data/h5_d5_945.txt` is a simple graph on 378 vertices with 945 edges,
  maximum degree 5, and no two edges at distance ≥ 5. Hence h_5(5) ≥ 946 (via Lemma 0).
* **C2 (d).** `data/h5_d6_2160.txt`: 720 vertices, 2160 edges, maximum degree 6, no two edges
  at distance ≥ 5. Hence h_5(6) ≥ 2161.
* **C3 (d).** `data/h5_d7_4389.txt`: 1254 vertices, 4389 edges, maximum degree 7, no two edges
  at distance ≥ 5. Hence h_5(7) ≥ 4390.
  (`data/h5_d7_4095.txt`, Cay(Z_195 ⋊_56 Z_6) with 4095 edges, is an earlier, weaker
  certificate for the same cell; it also passes both checkers.)
* **C4 (c, literature).** For d ∈ {6, 7} these beat every value for t = 5 that I could find
  (Sections 2 and 7.1; d = 5 is tied with g8cgce). This is a literature claim, not a proof:
  the degree–diameter tables are from 2012 (bipartite) and 2026 (general, Comellas); a newer bipartite record of order
  > 378 (d = 5), > 720 (d = 6) or > 1254 (d = 7) for diameter 5, or a diameter-4 graph of
  order > 378, > 720, > 1254, would change it. I found none.
* **Lemma 0 (a)**, proof above.

Certificate format: first line `N E`, then E lines `u v`. Each certificate has a companion
`*.group.txt` with the group and generators in coordinates.

## 4. How to check

From `problemas/934` (all are Python standard library; the first checker takes about
1 s, 5 s and 60 s on the three files):

```
python3 code/t5_check.py data/h5_d5_945.txt 5 5     # expect PASS ... h_5(5) >= 946
python3 code/t5_check.py data/h5_d6_2160.txt 6 5    # expect PASS ... h_5(6) >= 2161
python3 code/t5_check.py data/h5_d7_4389.txt 7 5    # expect PASS ... h_5(7) >= 4390
python3 code/check_edges.py data/h5_d5_945.txt 5 5  # second, different checker: PASS
python3 code/check_edges.py data/h5_d6_2160.txt 6 5
python3 code/check_edges.py data/h5_d7_4389.txt 7 5
# negative controls (t = 4 must fail: the graphs do have edges at distance exactly 4)
python3 code/t5_check.py data/h5_d5_945.txt 5 4     # expect FAIL, exit code 1
python3 code/t5_check.py data/h5_d6_2160.txt 6 4
python3 code/t5_check.py data/h5_d7_4389.txt 7 4
# the certificates are exactly the Cayley graphs described in the table
python3 code/t5_rebuild.py data/h5_d5_945.txt 63 6 44 56,3 28,2 35,4 33,1 15,5
python3 code/t5_rebuild.py data/h5_d6_2160.txt 90 8 17 19,6 89,2 14,0 76,0 25,3 25,5
python3 code/t5_rebuild.py data/h5_d7_4389.txt 209 6 12 176,3 177,1 142,5 143,5 165,1 59,4 73,2
```

What the checkers do:

* `t5_check.py` (written for this attack, from the edge list only): rejects loops, repeated
  edges and wrong counts; checks max degree ≤ d; then for every edge e runs a BFS started
  at both ends of e and checks that every edge f has an end at distance ≤ t − 1. It prints
  the histogram of edge distances over ordered pairs (e, f).
* `check_edges.py` (earlier session, different method): for each vertex, a bitmask of the
  ball of radius t − 1; for each edge uv, the set C of vertices far from both u and v must
  span no edge.
* `t5_rebuild.py`: builds Cay(Z_m ⋊_r Z_k, S) from the formula, without the search code, and
  compares edge sets.

Outputs obtained (2026-12-28):

```
h5_d5_945:  N=378  E=945  {5: 378}  hist {0: 8505, 1: 30240, 2: 119448, 3: 386694, 4: 348138}  max 4  PASS
h5_d6_2160: N=720  E=2160 {6: 720}  hist {0: 23760, 1: 108000, 2: 531360, 3: 2121840, 4: 1880640}  max 4  PASS
h5_d7_4389: N=1254 E=4389 {7: 1254} hist {0: 57057, 1: 316008, 2: 1881000, 3: 8938512, 4: 8070744}  max 4  PASS
check_edges.py: PASS on all three ("max endpoint distance over pairs of edges = 4")
t = 4 controls: FAIL on all three (exit 1)
```

Sanity of the histograms: they sum to E² (e.g. 945² = 893025), and the distance-0 count is
E + n·d(d−1) (945 + 378·20 = 8505), as it must be for a d-regular graph.

## 5. How they were found

`code/caysearch.c` (earlier session; hill-climbing on S) scores a connection set by the
number of darts (x, xs) with both ends at distance ≥ t from the edge {1, s}, summed over s;
by vertex-transitivity, score 0 means diam L ≤ t. `code/drive.py` and `code/t5_run.py` run it
over metacyclic groups from `groups.py` (`t5_list.py` lists Z_m ⋊_r Z_k with r of large
order). `t5_export.py` turns a hit into a certificate. Runs: a few seconds per group;
`t5anneal.c` is an annealing variant that did not do better.

Search record (not claims, just what was tried): d = 5: hits at n = 364 (two groups) and
378; nothing at 380–410 (best scores 4 at n = 390, 10 at 406). d = 6: hit at 720; nothing
at 686–726 except that one, nothing at 722–770 (best 6 at 744). d = 7: hits at 1140, 1170,
1176, 1230, 1254; nothing in a sample of 1260–1400 (best 10 at 1290). The searches covered
only metacyclic groups, so larger Cayley graphs in other groups may well exist.

## 6. What is not claimed

* No optimality and no upper bound; the gap to (3/2)d^5 stays huge.
* Nothing about the asymptotic question, other t, or other d.
* C4 (being better than everything published) is a literature statement with the limits
  stated above.
* `t5_apex.py` (apex surgery, +⌊d/2⌋ per accepted apex) was written but its output, if any,
  is not part of the claims unless reported below.


## 7. Update 2026-12-29: re-check of prior work and extra search

### 7.1 EPAD page re-checked (https://erdosproblemaday.com/problem/934, 2026-12-29)

Seven submissions now. Three are new since Section 2 was written:

* **g8cgce** (David Balsa, 28 Dec, VERIFIED): h_5(5) ≥ 946, h_9(3) ≥ 760, h_10(3) ≥ 1231,
  h_7(4) ≥ 1633, h_5(6) ≥ 1873, h_5(7) ≥ 3361, all from Cayley graphs of metacyclic groups
  (repo github.com/davidbp87-droid/erdos-934-cayley-bounds, `graphs.json`). Its d = 5 graph
  lives on Z_6 ⋉ Z_63 with a = 44 and 378 vertices, the same group as our C1. **So
  h_5(5) ≥ 946 is not ours to claim.** The EPAD reviewer of g8cgce computed the
  degree–diameter table baselines h_5(6) ≥ 2053 and h_5(7) ≥ 3970 (bipartite graphs of
  diameter 5 on 684 and 1134 vertices) and noted that Balsa's d = 6, 7 values are below them.
* **05c58p** (Daniel Seijo, 28 Dec, VERIFIED): upper bound h_3(d) ≤ ⌈(5/4)d³⌉. No lower bounds.
* **bm4iwa** (Daniel Seijo, 28 Dec, PARTIAL): upper bounds h_4(d) ≤ ⌈(25/18)d⁴⌉ and
  h_5(d) ≤ ⌈(100/69)d⁵⌉. No lower bounds. (For d = 6, 7 this gives h_5 ≤ 11270, 24358.)

Plasma wiki E0934 (claims: CGTT90, CCJK22, KMP26, Korsky, bitterlemma) and a fresh web
search give nothing for t = 5 at small d. So, for t = 5:

| d | best other lower bound | ours |
|---|---|---|
| 5 | 946 (g8cgce) | 946 (same, not claimed) |
| 6 | 2053 (table, EPAD reviewer); 1873 (g8cgce) | **2161** |
| 7 | 3970 (table, EPAD reviewer); 3361 (g8cgce) | **4390** |

### 7.2 Attempts to beat 946 for d = 5 (all negative; not claims)

* Apex surgery (`code/t5_apex2.c`: delete 2 disjoint edges near vertex 0, add a vertex
  joined to their 4 ends, full check): 20000 random matchings within radius 2 and 20000
  within radius 3 of vertex 0 in `data/h5_d5_945.txt`: no success. Reason: the graph is
  tight (348138 ordered edge pairs at distance exactly 4), and a new edge za inherits
  only a's distances, plus 1 + the distances of the other three matching ends.
* Cayley graphs of Z_m² ⋊ Z_k (`groups.py` family `sq`, 76 groups of order 380–460, 6 s
  each): best score 38 (n = 392), far from 0.
* Metacyclic Z_m ⋊_r Z_k with r of order exactly k, k even, order 412–470
  (`t5_list.py 412 470 2 40`, 140 of the 158 groups before the 890 s cap, 5 s each): no hit;
  best scores 28 (n = 456, meta_76_6_65), 32 (n = 420). With the earlier record (nothing at
  380–410), metacyclic Cayley graphs give nothing above 378 vertices for d = 5 in this range.

### 7.3 What remains claimed

C2 and C3 only (labels (d)), with Lemma 0 (a). Both beat the best value I can find
(the table baselines quoted by EPAD itself) by 108 and 420 edges.

### 7.4 Re-run of the checkers (2026-12-29, through `herramientas/calc.sh`)

Besides `t5_check.py` and `check_edges.py` (Section 4), two more checkers written apart
from the search code:

* `code/linediam.c` builds L(G) explicitly and computes its exact diameter by BFS from
  every vertex of L(G);
* `code/t5_check2.py` (standard library) ORs, for each edge uv, the bitmasks of edges
  meeting the radius-(t−1) balls of u and v and checks that all E edges are covered.

```
gcc -O2 -o linediam code/linediam.c
./linediam data/h5_d6_2160.txt 6 5   # PASS diam L(G) = 5 <= 5, so h_5(6) >= 2161
./linediam data/h5_d7_4389.txt 7 5   # PASS diam L(G) = 5 <= 5, so h_5(7) >= 4390
./linediam data/h5_d6_2160.txt 6 4   # FAIL diam L(G) = 5 > 4   (negative control)
./linediam data/h5_d7_4389.txt 7 4   # FAIL diam L(G) = 5 > 4   (negative control)
python3 code/t5_check2.py data/h5_d6_2160.txt 6 5   # PASS ... h_5(6) >= 2161
python3 code/t5_check2.py data/h5_d7_4389.txt 7 5   # PASS ... h_5(7) >= 4390
```

Outputs obtained: N=720 E=2160 maxdeg=6, L-distance histogram 0:2160 1:21600 2:108000
3:531360 4:2121840 5:1880640; N=1254 E=4389 maxdeg=7, histogram 0:4389 1:52668 2:316008
3:1881000 4:8938512 5:8070744. These agree with the Section 4 histograms shifted by one
(L-distance = endpoint distance + 1 for distinct edges). `t5_rebuild.py` printed MATCH for
both. Same PASS/FAIL pattern on `h5_d5_945.txt`.

PARTIAL: new lower bounds h_5(6) ≥ 2161 and h_5(7) ≥ 4390 (explicit Cayley graphs of Z_90 ⋊_17 Z_8 and Z_209 ⋊_12 Z_6; certificates in data/, four separate checkers); h_5(5) ≥ 946 is also certified but was already submitted by g8cgce.
