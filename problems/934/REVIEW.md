# Adversarial review of #934: h_5(6) ≥ 2161 and h_5(7) ≥ 4390 (2026-12-29)

Reviewed claim: Cay(Z_90 ⋊_17 Z_8, S) (720 vertices, 2160 edges, 6-regular) and
Cay(Z_209 ⋊_12 Z_6, S) (1254 vertices, 4389 edges, 7-regular) have no two edges at
distance ≥ 5, so h_5(6) ≥ 2161 and h_5(7) ≥ 4390 for the Formal Conjectures `Erdos934.h`.

**Verdict: ACCEPT.** The certificates are correct and the bounds follow from the formal
definition. I found nothing on EPAD, Plasma, arXiv or the degree–diameter tables that
reaches these values. The contribution is modest but real. A few editorial fixes to NOTES.md
are listed at the end; none of them affects the mathematics.

## 1. Independent check (written before reading the author's search code)

Files: `code/review/rv_check.c`, `code/review/rv_rebuild.py`, `code/review/run_all.sh`, output
in `code/review/run_all.out`. Run through `herramientas/calc.sh -m 300 -t 600`.

* `rv_check.c` reads only the edge list. It rejects out-of-range vertices, loops, repeated
  edges and wrong counts, and checks max degree ≤ d. It then computes all-pairs distances
  (BFS from every vertex, an N×N table) and, for every unordered pair of edges (equal pairs
  included), takes the minimum of the four endpoint distances. `HasFarEdges G t` holds iff
  some pair has this minimum ≥ t. This is a different method from the author's checkers,
  which use per-edge BFS, bitmask balls, edge-cover bitmasks and an explicit line graph.
* `rv_rebuild.py` rebuilds Cay(Z_m ⋊_r Z_k, S) from the formula. It checks that the law is a
  group (gcd(r, m) = 1, r^k ≡ 1 mod m: 17^4 ≡ 1 mod 90 and 12^6 ≡ 1 mod 209), that S
  avoids the identity, has no repeats and is closed under inverses, and that the edge set
  equals the certificate's.

Output:

```
h5_d6_2160 t=5: N=720 E=2160 mindeg=6 maxdeg=6
  unordered-pair histogram 0:12960 1:54000 2:265680 3:1060920 4:940320  max=4  PASS
h5_d6_2160 t=4 control: 940320 pairs at distance >= 4  FAIL (as it should)
h5_d7_4389 t=5: N=1254 E=4389 mindeg=7 maxdeg=7
  unordered-pair histogram 0:30723 1:158004 2:940500 3:4469256 4:4035372  max=4  PASS
h5_d7_4389 t=4 control: 4035372 pairs at distance >= 4  FAIL (as it should)
rebuild d=6: group order 720, |S|=6, 2160 Cayley edges = certificate  MATCH
rebuild d=7: group order 1254, |S|=7, 4389 Cayley edges = certificate  MATCH
```

The histograms agree exactly with the author's ordered-pair histograms in NOTES.md §4
(ordered count k ↦ k/2 for k ≥ 1; at 0, (count − E)/2 + E). The graphs are connected (no
pair has distance 255), and diam L(G) is exactly 5, because the t = 4 control fails.

## 2. The proof steps, re-derived

* **Translation to the formal statement.** ¬HasFarEdges G 5 means: for all u, v, w, x with
  G.Adj u v and G.Adj w x, some a ∈ {u, v}, b ∈ {w, x} has edist a b < 5, i.e. ≤ 4. That is
  exactly "max over edge pairs of the min endpoint distance ≤ 4", which is what was checked.
  The degree hypothesis `(G.neighborSet v).ncard ≤ d` is max degree ≤ d, and `G.edgeSet.ncard`
  is E. Relabelling the vertices by Fin 720 or Fin 1254 is harmless. No mismatch.
* **Lemma 0, h_t(d) ≥ E + 1.** For every m ≤ E, the witness shows m ∉ S, where S is the set
  that defines h t d. So every member of S is ≥ E + 1. Nonemptiness: if G has ≥ M =
  2d(1 + … + d^{t−1}) + 1 edges, the union B of the radius-(t−1) balls around u and v
  has ≤ 2(1 + … + d^{t−1}) vertices, and at most d|B| ≤ M − 1 edges meet B. So some edge wx
  misses B, and all four endpoint distances are ≥ t (or ⊤). Hence M ∈ S and sInf S ≥ E + 1.
  The case d = 0 is vacuous and fine. Correct. (The FC docstring also gives nonemptiness via
  CCJK22 Thm 6, but the elementary argument is self-contained.)
* **Off-by-one risk.** Edge distance ≥ t is "endpoint distance ≥ t", not L-distance ≥ t. The
  claim uses endpoint distance ≤ t − 1 = 4, consistent with FC and with the "line graph of
  diameter ≤ t" reading (L-distance = endpoint distance + 1). Checked both ways: the t = 5
  check passes and t = 4 fails, so the bound is not one step weaker or stronger than stated.

## 3. Novelty (checked independently, 2026-12-29)

* **EPAD problem page** https://erdosproblemaday.com/problem/934: still seven submissions
  (bm4iwa, 05c58p, g8cgce, jn8f5f, c89k9u, 8dk66s, 89xnh8) plus the site report. I opened every
  one of them:
  - g8cgce (Balsa, VERIFIED): h_5(6) ≥ 1873 (624 vertices) and h_5(7) ≥ 3361 (960 vertices),
    plus h_5(5) ≥ 946. Its reviewer quotes the bipartite-table baselines 2053 and 3970. The
    GitHub repo davidbp87-droid/erdos-934-cayley-bounds lists the same six values and
    nothing on 720 or 1254 vertices.
  - c89k9u: t = 5 only at d = 4 (h_5(4) ≥ 337). jn8f5f: t = 3, 4, 6. 8dk66s: t = 4, 6.
    89xnh8: t = 3. 05c58p and bm4iwa: upper bounds only (h_5(d) ≤ ⌈(100/69)d^5⌉).
* **Plasma wiki E0934** (claims CGTT90, CCJK22, KMP26, Korsky, bitterlemma): nothing for t = 5.
  The **EPAD ledger** has only the Jul 2026 working report (t = 3 and h_t(2)). **teorth**: no
  t = 5 values.
* **Degree–diameter baselines.** Bipartite graphs of diameter 5 have diam L ≤ 5. The
  combinatoricswiki bipartite table (fetched today, still "as of January 2012") gives d = 6:
  684 and d = 7: 1134 vertices, hence at most 2052 and 3969 edges whether or not those graphs
  are regular. Graphs of diameter 4 also have diam L ≤ 5. The Comellas table (modified
  2026-12-26) gives d = 6: 441 and d = 7: **718** vertices (a 2026 update; NOTES.md still says
  684), hence ≤ 1323 and ≤ 2513 edges. All of these are well below 2160 and 4389.
* **arXiv.** CCJK22, KMP26 (t = 3) and CvBK26 (asymptotic; H_{k,q} from flags in F_q^{2k+1})
  give nothing explicit at d = 6, 7. A search for recent t = 5 or bipartite diameter-5
  records found nothing above 720 (d = 6) or 1254 (d = 7) vertices.
* **Residual risk (not ruled out).** A bipartite diameter-5 record newer than 2012 that is
  not on combinatoricswiki, or an unpublished non-bipartite construction. I found none.
  Before sending, recheck the EPAD page.

## 4. Substance

These are explicit, certified constructions that beat the best values derivable from the
literature by 108 edges (+5.3 %) and 420 edges (+10.6 %). They also beat the competing EPAD
submission by 288 and 1028 edges. A cell-wise lower bound does not move the problem, which
asks for an exact formula, and the asymptotics are untouched. But it is the same kind of
contribution EPAD has already VERIFIED on this problem (g8cgce, c89k9u, jn8f5f), and here it
improves the record rather than replaying it. Modest, not filler.

## 5. Fixes (editorial; do before copying the folder to the public repo)

1. NOTES.md §2 still says "No paper or submission gives a value for t = 5 and d ≥ 5" and
   "still four submissions". That is false as of 2026-12-29 (g8cgce). Mark §2 as superseded
   by §7, or edit it.
2. NOTES.md §3 table: the "previous" column for d = 5 (≈ 841) and the "gains … +105" are
   outdated, since g8cgce has 946. Keep the d = 5 row only as "not claimed".
3. NOTES.md §2: the diameter-4 record for d = 7 is now 718 vertices (Comellas table,
   2026 update), not 684. The conclusion is unchanged (≤ 2513 edges).
4. Label of the literature claim: (b) in NOTES.md C4, (c) in the returned JSON. Use one label;
   (c) is right for "beats everything I found".
5. Optional: in the submission text, say that the table baselines are upper estimates
   (n·d/2), valid whether or not the table graphs are regular. The g8cgce reviewer raised
   the regularity caveat.
