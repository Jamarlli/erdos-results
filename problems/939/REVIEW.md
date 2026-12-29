# Referee report on session 3 of Erdős #939 (r = 5, genus-1 special curves)

Date: 2026-12-28. Referee scripts are in `code/s3/referee_*`, their outputs in `data/s3/referee_*`.
None of the session's search code was reused. Their GP code was run once, only to print the
claimed elimination polynomials mod p (`referee_d10_claimed.gp`).

## Verdict
The headline survives, with one correction to claim 2 (below). It is a PARTIAL result in a narrow
regime. It matters for the problem only under Campana's orbifold conjecture, and the agent says so.
r = 5 finiteness stays open.

## Per claim

**0. Reduction for d <= 9 (holds).** Checked line by line.
- With multiplicities >= 5 and degree <= 9, each D_i is one point, and that point is Galois-fixed,
  so rational.
- The D_i are linearly equivalent, so d(P_i - P_j) = 0.
- The P_i are distinct: if D_i = D_j, the curve would lie in a line x_i = c x_j.
- The Mazur list is complete for |E(Q)[d]| >= 4.
- Z/2xZ/2 gives 1 and (x - e_i)^{d/2}. These are four distinct powers of binary forms, hence
  independent.
- No 3-term relation: by Riemann-Hurwitz, 3(d-1) <= 2d forces d <= 3.
- Every case also needs a rational point on E, but that is automatic here (P_1).

**1. Classification for d <= 9 (holds, computational).** Independent check (`referee_fp.py`, log
`data/s3/referee_fp.txt`). Method: brute force over F_p, for every parameter value.
- Sections are built by local power-series expansion at each torsion point, not by Miller
  functions or derivations over Q(t).
- Every 4-subset containing O gets a rank test.
- For even N, the group includes E[2](F_p) whenever it splits.
- The set of special t mod p is compared with the roots mod p of the claimed polynomials, with the
  2xN polynomials pushed through Kubert's tau-map.

Result: zero mismatches for every family. The primes were 61..260 for Z/5 and 61..160 for Z/6
(+2x6), Z/7, Z/4 (+2x4, 2x2), Z/8 (+2x8) and Z/9. A missed rational factor would show up at every
prime; none did. Coverage checks:
- The tau-maps hit every split curve mod p (0 misses).
- Mod 61, the Tate families hit every (b, c) with (0,0) of exact order N, for N = 4..9
  (`referee_kubert_cover.py`).
- Consistency: every special polynomial is the pull-back of 4t+1 (Z/6), 2b+1 (Z/4) or the golden
  case (Z/5) through a cyclic subgroup. No non-cyclic subset of the 2xN groups is special.

**2. Rank 0 and no 5-full point (holds after a correction).**
- Both curves are identified independently: Z/6 at t = -1/4 is 30a1, and Z/4 at b = -1/2 is
  [0,0,0,1,2] (conductor 56, torsion Z/4).
- L(E,1) = 0.5587 and 0.8745, both nonzero, so the rank is 0 (Kolyvagin). This is a different route
  from `ellrank`.

*Correction:* the claim lists the images of E(Q) as "their rational points", but the plane image
of 30a1 has three further rational points: rational singular points that come from pairs of
conjugate quadratic points of E. I computed the implicit sextic and its singular locus
(`referee_rank0.gp`, `data/s3/referee_rank0.txt`). The three points are the primitive vectors
(-1,-1,1,1), (-1,3,1,-3) and (-3,1,3,-1), in the convention x1+x2+x3+x4 = 0. Each has the sign
pattern 2+2, and 3 is not 5-full, so none is a positive solution. The conclusion stands; the list
of rational points did not. The octic image of the conductor-56 curve has no rational singular
point.

**3. d = 10 reduction (holds).** Checked:
- D_i = 5E_i, and E(Q)[5] = 0 would give four fifth powers in Sym^5 of a 2-dimensional space, hence
  independent.
- The pencils C_k, and that the relation is unique with all coefficients nonzero
  (24 > 20 = 2·10).
- The list of [-1]-symmetric types is complete. iota acts trivially on C_0 and maps C_k to C_{-k}.
  Every involution x -> S - x that preserves the normalisation (S in <T> + E[2]) becomes [-1]
  after renormalising, so "[-1]-symmetric" loses no symmetric involution.
- The invariant / anti-invariant split.

Two remarks on exposition, no error:
- (a) Everything assumes E(Q) is nonempty. That is harmless for "infinitely many".
- (b) At b = 3, "the configuration is defined only over a cubic field" needs the step
  "E(Q)/2E(Q) = 0 makes the normalisation rational, so c would have to be rational". That step is
  implicit in L(a) but should be written out.

**4. No [-1]-symmetric d = 10 curve over Q (holds, computational).** Independent check
(`referee_d10.py`, `referee_d10_refine.py`; logs `data/s3/referee_d10*.txt`). Method:
- Own pencil sections over F_p: sigma_k by series, g_k explicit, s_j recovered by overdetermined
  interpolation from point values, then the even/odd split.
- The bivariate conditions are imposed through 2x2 minors and resultants, not through the
  kernel-pencil reformulation.
- Each candidate b is then decided exactly over F_p-bar, with ffgen and gcds, members at infinity
  included.

Results:
- p = 101, all 8 types: the genuine sets are ii1 {3,83,85}, ii2 {19,67,73}, kk1 = kk2 {22,78}
  (golden), 12 {15,23,43,54,74,79}, sym* {}. Each lies inside the claimed roots mod 101.
  Example: claimed type 12 is {15,23,43,51,54,74,79,99}. There, 51 = 1/2 and 99 = -2 have no
  solution, which confirms the "artefact" claim.
- p = 103, types ii1, ii2, 12, kk1: identical to the claimed roots (12: no genuine b; the claimed
  52 = 1/2 and 101 = -2 are artefacts).

Caveat: this is a sample of 1 to 2 primes, so it is evidence, not a proof. A missed rational root
would have needed to hide at both primes.

**5. Session-2 hit 5 is irrational (unclear).** The polishing script was not kept, and the agent
says so. The only trace is a 6-digit value: zs contains -0.030429, and q + 1/q = -32.894 does fit a
root of the quartic. Six digits cannot certify an integer relation with coefficients near 2·10^5.
Not reproduced here.

## FC statement and reading
- FC 939.lean has no statement for r = 5 finiteness.
- `erdos_939.variants.finite` is already settled by r >= 6.
- `erdos_939` (nonempty for every r >= 4) depends on r = 4.
- FC's `S.Coprime` on a Finset is joint gcd 1, as the agent uses, and FC counts 1 as r-full. That
  does not touch the 30a1 points above, which are all excluded by sign.
- This work proves no FC statement. It is a partial result about Erdos939Sums 5.

## Novelty
- The Plasma E0939 page, its six claim pages and research/erdos_939: no genus-1 special curves, no
  orbifold or torsion analysis. The Walsh/Nitaj r = 3 elliptic mechanism is the one-dimensional
  analogue.
- EPAD ledger (#939, 28 Jul 2026): a 4-powerful search and r >= 6 only.
- Triage entry: nothing on this.
- No arXiv search was done (as the agent also says). The Campana-points literature on hyperplanes
  (Van Valckenborgh, Browning–Van Valckenborgh, Pieropan et al.) counts points and does not
  classify special curves, so overlap is unlikely but unchecked.

New as far as checked, but modest: it closes off one source of a family, and only conditionally.

## Fixes requested
1. Claim 2 / NOTES K addenda: add the three rational singular points of the 30a1 image. Say that
   the rational points of the image are the images of E(Q) plus these.
2. NOTES L(c): write out why c must be rational at b = 3 (E(Q)/2E(Q) = 0).
3. Claim 5: redo the polishing at 60+ digits with a kept script, or drop the claim.
