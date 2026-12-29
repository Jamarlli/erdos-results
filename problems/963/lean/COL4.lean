import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Function
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.ClearExcept
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Erdős #963: `COL(4,N)` for every `N`; `parts.ii` for `n < 64` through the cyclic odd layer

Self-contained file (imports only Mathlib modules; Lean files here cannot import each other).

`COL(d,N)`: every set `R` of residues `≡ 1 (mod 4)` in `ZMod (2 ^ N)` with no dissociated
`(d+1)`-subset has at most `2 ^ (d - 1)` elements.

Contents.
1. The whole of `COLTree.lean`: the reduction of `parts.ii` to positive sets, the integer layer
   and the odd-layer reduction, copied verbatim from `SmallCases63.lean` (the definition
   `Erdos963.f` and the lemmas `le_f`, `f_le` are copied verbatim from
   `FormalConjectures/ErdosProblems/963.lean`, Apache-2.0, The Formal Conjectures Authors); the
   bridge `parts_ii_of_COL`; the valuation tree, Lemma 3.3, Theorem A and `COL(1..3,N)`.
2. New: `AB_four`, hence `COL_four` (Theorem C of `insignia/ronda-1/3/NOTES.md`, with the
   counting of Proposition 4.2 reorganised around one heavy point of the valuation tree), and
   `parts_ii_lt_64_via_COL` (`parts.ii` for `n < 64` through COL, a structural re-proof of
   `parts_ii_le_63` without case trees).

Assembled by `insignia/ronda-2/4/code/assemble.sh`.
-/
-- Sequential elaboration keeps the peak memory of the check low (shared machine).
set_option Elab.async false

namespace Erdos963

/-- Copied verbatim from FC. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ A : Finset ℝ, A.card = n →
    ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)}

/-- Copied verbatim from FC. -/
theorem le_f {n k : ℕ}
    (h : ∀ A : Finset ℝ, A.card = n → ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)) :
    k ≤ f n := by
  refine le_csSup ⟨n, fun m hm ↦ ?_⟩ h
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq ℝ n
  obtain ⟨B, hBA, hmB, -⟩ := hm A hA
  exact hmB.trans ((Finset.card_le_card hBA).trans hA.le)

/-- Copied verbatim from FC. -/
theorem f_le {n m : ℕ} (A : Finset ℝ) (hA : A.card = n)
    (h : ∀ B ⊆ A, AddDissociated (B : Set ℝ) → B.card ≤ m) : f n ≤ m := by
  refine csSup_le ⟨0, fun A' _ ↦ ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp⟩⟩ ?_
  intro k hk
  obtain ⟨B, hBA, hkB, hB⟩ := hk A hA
  exact hkB.trans (h B hBA hB)

/-- Coefficient form of dissociation: a finite set of reals is dissociated iff no
`{-1, 0, 1}`-combination of its elements with a nonzero coefficient vanishes. -/
theorem addDissociated_iff_coeff (s : Finset ℝ) :
    AddDissociated (s : Set ℝ) ↔
      ∀ c : ℝ → ℝ, (∀ x ∈ s, c x = -1 ∨ c x = 0 ∨ c x = 1) →
        ∑ x ∈ s, c x * x = 0 → ∀ x ∈ s, c x = 0 := by
  classical
  constructor
  · intro hs c hc hsum x hx
    have key : ∑ y ∈ s, c y * y =
        ∑ y ∈ s.filter (fun y => c y = 1), y - ∑ y ∈ s.filter (fun y => c y = -1), y := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases hc y hy with h | h | h <;> rw [h] <;> norm_num
    have htu : s.filter (fun y => c y = 1) = s.filter (fun y => c y = -1) :=
      hs (Finset.coe_subset.2 (Finset.filter_subset _ _))
        (Finset.coe_subset.2 (Finset.filter_subset _ _)) (by
          show ∑ y ∈ s.filter (fun y => c y = 1), y = ∑ y ∈ s.filter (fun y => c y = -1), y
          linarith)
    rcases hc x hx with h | h | h
    · have hmem : x ∈ s.filter (fun y => c y = -1) := Finset.mem_filter.2 ⟨hx, h⟩
      rw [← htu] at hmem
      have h' := (Finset.mem_filter.1 hmem).2
      linarith
    · exact h
    · have hmem : x ∈ s.filter (fun y => c y = 1) := Finset.mem_filter.2 ⟨hx, h⟩
      rw [htu] at hmem
      have h' := (Finset.mem_filter.1 hmem).2
      linarith
  · intro h t ht u hu htu
    have ht' : t ⊆ s := Finset.coe_subset.1 ht
    have hu' : u ⊆ s := Finset.coe_subset.1 hu
    have htu' : ∑ x ∈ t, x = ∑ x ∈ u, x := htu
    let c : ℝ → ℝ := fun y => (if y ∈ t then 1 else 0) - (if y ∈ u then 1 else 0)
    have hc : ∀ y ∈ s, c y = -1 ∨ c y = 0 ∨ c y = 1 := by
      intro y _
      simp only [c]
      split_ifs <;> norm_num
    have e : ∀ y, c y * y = (if y ∈ t then y else 0) - (if y ∈ u then y else 0) := by
      intro y
      simp only [c]
      split_ifs <;> ring
    have hsum : ∑ y ∈ s, c y * y = 0 := by
      simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 ht',
        Finset.inter_eq_right.2 hu']
      linarith
    have hz := h c hc hsum
    ext y
    constructor
    · intro hy
      have h0 := hz y (ht' hy)
      by_contra hyu
      simp only [c, if_pos hy, if_neg hyu] at h0
      norm_num at h0
    · intro hy
      have h0 := hz y (hu' hy)
      by_contra hyt
      simp only [c, if_pos hy, if_neg hyt] at h0
      norm_num at h0

/-- Changing the signs of the elements of a dissociated set keeps it dissociated (and the sign
change is injective on it). -/
theorem addDissociated_image_of_sign {B : Finset ℝ} (hB : AddDissociated (B : Set ℝ))
    (g : ℝ → ℝ) (hg : ∀ x ∈ B, g x = x ∨ g x = -x) :
    Set.InjOn g B ∧ AddDissociated ((B.image g : Finset ℝ) : Set ℝ) := by
  classical
  -- a dissociated set never contains both `x` and `-x` (with `x ≠ -x`)
  have hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ 0 := by
    intro x hx y hy hxy hsum
    have hsub : (({x, y} : Finset ℝ) : Set ℝ) ⊆ B := by
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have h1 : (({x, y} : Finset ℝ)) = ∅ :=
      hB hsub (by simp) (by
        show ∑ z ∈ ({x, y} : Finset ℝ), z = ∑ z ∈ (∅ : Finset ℝ), z
        rw [Finset.sum_pair hxy, Finset.sum_empty, hsum])
    simp at h1
  have hinj : Set.InjOn g B := by
    intro x hx y hy hxy
    by_contra hne
    rcases hg x hx with h1 | h1 <;> rcases hg y hy with h2 | h2
    · exact hne (by linarith)
    · exact hpair x hx y hy hne (by linarith)
    · exact hpair x hx y hy hne (by linarith)
    · exact hne (by linarith)
  refine ⟨hinj, ?_⟩
  rw [addDissociated_iff_coeff] at hB ⊢
  intro c hc hsum z hz
  rw [Finset.sum_image hinj] at hsum
  let c' : ℝ → ℝ := fun x => if g x = x then c (g x) else -c (g x)
  have hc' : ∀ x ∈ B, c' x = -1 ∨ c' x = 0 ∨ c' x = 1 := by
    intro x hx
    have := hc (g x) (Finset.mem_image_of_mem g hx)
    simp only [c']
    split_ifs
    · exact this
    · rcases this with h | h | h <;> rw [h] <;> norm_num
  have he : ∀ x ∈ B, c' x * x = c (g x) * g x := by
    intro x hx
    simp only [c']
    split_ifs with h
    · rw [h]
    · rcases hg x hx with h' | h'
      · exact absurd h' h
      · rw [h']; ring
  have hsum' : ∑ x ∈ B, c' x * x = 0 := by
    rw [Finset.sum_congr rfl he]; exact hsum
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  have h0 := hB c' hc' hsum' x hx
  simp only [c'] at h0
  split_ifs at h0
  · exact h0
  · linarith

/-- At most two nonzero elements of `A` have the same absolute value. -/
theorem card_le_two_mul_abs_add_one (A : Finset ℝ) :
    A.card ≤ 2 * ((A.filter (· ≠ 0)).image abs).card + 1 := by
  classical
  set P := (A.filter (· ≠ 0)).image abs with hP
  have hsub : A ⊆ insert 0 (P ∪ P.image Neg.neg) := by
    intro a ha
    by_cases h0 : a = 0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · have haP : |a| ∈ P := Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, h0⟩, rfl⟩
      apply Finset.mem_insert_of_mem
      rcases abs_choice a with h | h
      · exact Finset.mem_union_left _ (h ▸ haP)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨|a|, haP, ?_⟩)
        rw [h]; ring
  calc A.card ≤ (insert 0 (P ∪ P.image Neg.neg)).card := Finset.card_le_card hsub
    _ ≤ (P ∪ P.image Neg.neg).card + 1 := Finset.card_insert_le _ _
    _ ≤ P.card + (P.image Neg.neg).card + 1 := by
        have := Finset.card_union_le P (P.image Neg.neg); omega
    _ ≤ P.card + P.card + 1 := by
        have := Finset.card_image_le (s := P) (f := Neg.neg); omega
    _ = 2 * P.card + 1 := by ring

/-- The key step: a set of at least `2 ^ l` reals (`l ≥ 1`) has a dissociated subset with `l`
elements, provided sets of positive reals without dissociated `l`-subsets have fewer than
`2 ^ (l - 1)` elements. -/
theorem exists_dissociated_of_positive_bound (A : Finset ℝ) (l : ℕ) (hl : 1 ≤ l)
    (hA : 2 ^ l ≤ A.card)
    (H : ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ l - 1) → P.card + 1 ≤ 2 ^ (l - 1)) :
    ∃ B ⊆ A, l ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  classical
  set P := (A.filter (· ≠ 0)).image abs with hP
  have hPpos : ∀ x ∈ P, 0 < x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact abs_pos.2 (Finset.mem_filter.1 ha).2
  have hcard : A.card ≤ 2 * P.card + 1 := card_le_two_mul_abs_add_one A
  have h2 : 2 ^ l = 2 * 2 ^ (l - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hPc : 2 ^ (l - 1) ≤ P.card := by
    generalize 2 ^ (l - 1) = m at h2 ⊢
    omega
  obtain ⟨B, hBP, hBd, hBc⟩ : ∃ B ⊆ P, AddDissociated (B : Set ℝ) ∧ l ≤ B.card := by
    by_contra hne
    push_neg at hne
    have := H P hPpos (fun B hBP hBd => by have := hne B hBP hBd; omega)
    omega
  -- lift `B` back to `A`, choosing a preimage of each absolute value
  have hpre : ∀ y ∈ P, ∃ a ∈ A, a ≠ 0 ∧ |a| = y := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2, rfl⟩
  let g : ℝ → ℝ := fun y => if h : ∃ a ∈ A, a ≠ 0 ∧ |a| = y then h.choose else y
  have hg : ∀ y ∈ P, g y ∈ A ∧ |g y| = y := by
    intro y hy
    have h := hpre y hy
    simp only [g, dif_pos h]
    exact ⟨h.choose_spec.1, h.choose_spec.2.2⟩
  have hgs : ∀ y ∈ B, g y = y ∨ g y = -y := by
    intro y hy
    exact (abs_eq (hPpos y (hBP hy)).le).1 (hg y (hBP hy)).2
  obtain ⟨hinj, hdis⟩ := addDissociated_image_of_sign hBd g hgs
  refine ⟨B.image g, ?_, ?_, hdis⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact (hg y (hBP hy)).1
  · rw [Finset.card_image_of_injOn hinj]; exact hBc

/-- Truncated reduction: the bound for positive sets with `k ≤ K` gives `parts.ii` for
`1 ≤ n < 2 ^ (K + 2)`. -/
theorem parts_ii_of_positive_le (K : ℕ)
    (H : ∀ k ≤ K, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k) :
    ∀ n : ℕ, 1 ≤ n → n < 2 ^ (K + 2) → Nat.log 2 n ≤ f n := by
  intro n hn hnK
  apply le_f
  intro A hA
  by_cases hl : Nat.log 2 n = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [hl], by simp⟩
  · have hl1 : 1 ≤ Nat.log 2 n := Nat.one_le_iff_ne_zero.2 hl
    have hpow : 2 ^ Nat.log 2 n ≤ A.card := by
      rw [hA]; exact Nat.pow_log_le_self 2 (by omega)
    have hlK : Nat.log 2 n - 1 ≤ K := by
      have := Nat.log_lt_of_lt_pow (by omega) hnK
      omega
    exact exists_dissociated_of_positive_bound A _ hl1 hpow (H _ hlK)

/-- Reduction of `erdos_963.parts.ii` to a bound for sets of positive reals. -/
theorem parts_ii_of_positive (H : ∀ k : ℕ, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
    (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k) :
    ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ Erdos963.f n := by
  intro n hn
  refine parts_ii_of_positive_le n (fun k _ => H k) n hn ?_
  calc n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)


/-! ## Integer coefficient form, integer casts, parity -/

/-- Coefficient form of dissociation over `ℤ`. -/
theorem addDissociated_iff_coeff_int (s : Finset ℤ) :
    AddDissociated (s : Set ℤ) ↔
      ∀ c : ℤ → ℤ, (∀ x ∈ s, c x = -1 ∨ c x = 0 ∨ c x = 1) →
        ∑ x ∈ s, c x * x = 0 → ∀ x ∈ s, c x = 0 := by
  classical
  constructor
  · intro hs c hc hsum x hx
    have key : ∑ y ∈ s, c y * y =
        ∑ y ∈ s.filter (fun y => c y = 1), y - ∑ y ∈ s.filter (fun y => c y = -1), y := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases hc y hy with h | h | h <;> rw [h] <;> norm_num
    have htu : s.filter (fun y => c y = 1) = s.filter (fun y => c y = -1) :=
      hs (Finset.coe_subset.2 (Finset.filter_subset _ _))
        (Finset.coe_subset.2 (Finset.filter_subset _ _)) (by
          show ∑ y ∈ s.filter (fun y => c y = 1), y = ∑ y ∈ s.filter (fun y => c y = -1), y
          linarith)
    rcases hc x hx with h | h | h
    · have hmem : x ∈ s.filter (fun y => c y = -1) := Finset.mem_filter.2 ⟨hx, h⟩
      rw [← htu] at hmem
      have h' := (Finset.mem_filter.1 hmem).2
      omega
    · exact h
    · have hmem : x ∈ s.filter (fun y => c y = 1) := Finset.mem_filter.2 ⟨hx, h⟩
      rw [htu] at hmem
      have h' := (Finset.mem_filter.1 hmem).2
      omega
  · intro h t ht u hu htu
    have ht' : t ⊆ s := Finset.coe_subset.1 ht
    have hu' : u ⊆ s := Finset.coe_subset.1 hu
    have htu' : ∑ x ∈ t, x = ∑ x ∈ u, x := htu
    let c : ℤ → ℤ := fun y => (if y ∈ t then 1 else 0) - (if y ∈ u then 1 else 0)
    have hc : ∀ y ∈ s, c y = -1 ∨ c y = 0 ∨ c y = 1 := by
      intro y _
      simp only [c]
      split_ifs <;> norm_num
    have e : ∀ y, c y * y = (if y ∈ t then y else 0) - (if y ∈ u then y else 0) := by
      intro y
      simp only [c]
      split_ifs <;> ring
    have hsum : ∑ y ∈ s, c y * y = 0 := by
      simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 ht',
        Finset.inter_eq_right.2 hu']
      linarith
    have hz := h c hc hsum
    ext y
    constructor
    · intro hy
      have h0 := hz y (ht' hy)
      by_contra hyu
      simp only [c, if_pos hy, if_neg hyu] at h0
      norm_num at h0
    · intro hy
      have h0 := hz y (hu' hy)
      by_contra hyt
      simp only [c, if_pos hy, if_neg hyt] at h0
      norm_num at h0

/-- The cast `ℤ → ℝ` preserves and reflects dissociation. -/
theorem addDissociated_image_intCast (s : Finset ℤ) :
    AddDissociated ((s.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) ↔
      AddDissociated (s : Set ℤ) := by
  classical
  have hinj : ∀ t : Finset ℤ, Set.InjOn (Int.cast : ℤ → ℝ) t := by
    intro t a _ b _ hab
    exact Int.cast_injective hab
  have hsum : ∀ t : Finset ℤ,
      ∑ y ∈ t.image (Int.cast : ℤ → ℝ), y = ((∑ x ∈ t, x : ℤ) : ℝ) := by
    intro t
    rw [Finset.sum_image (hinj t), Int.cast_sum]
  constructor
  · intro h t ht u hu htu
    have ht' : t.image (Int.cast : ℤ → ℝ) ⊆ s.image Int.cast :=
      Finset.image_subset_image (Finset.coe_subset.1 ht)
    have hu' : u.image (Int.cast : ℤ → ℝ) ⊆ s.image Int.cast :=
      Finset.image_subset_image (Finset.coe_subset.1 hu)
    have e : t.image (Int.cast : ℤ → ℝ) = u.image Int.cast :=
      h (Finset.coe_subset.2 ht') (Finset.coe_subset.2 hu') (by
        show ∑ y ∈ t.image (Int.cast : ℤ → ℝ), y = ∑ y ∈ u.image (Int.cast : ℤ → ℝ), y
        rw [hsum, hsum]
        exact congrArg (Int.cast : ℤ → ℝ) htu)
    exact Finset.image_injective Int.cast_injective e
  · intro h t' ht' u' hu' htu
    obtain ⟨t, ht, rfl⟩ := Finset.subset_image_iff.1 (Finset.coe_subset.1 ht')
    obtain ⟨u, hu, rfl⟩ := Finset.subset_image_iff.1 (Finset.coe_subset.1 hu')
    have e : ∑ x ∈ t, x = ∑ x ∈ u, x := by
      have h2 : ∑ y ∈ t.image (Int.cast : ℤ → ℝ), y = ∑ y ∈ u.image (Int.cast : ℤ → ℝ), y :=
        htu
      rw [hsum, hsum] at h2
      exact_mod_cast h2
    rw [h (Finset.coe_subset.2 ht) (Finset.coe_subset.2 hu) e]

/-- Adjoining an odd integer to a dissociated set of even integers keeps it dissociated. -/
theorem addDissociated_insert_odd (C : Finset ℤ) (hC : AddDissociated (C : Set ℤ))
    (hev : ∀ y ∈ C, y % 2 = 0) (o : ℤ) (ho : o % 2 = 1) :
    AddDissociated ((insert o C : Finset ℤ) : Set ℤ) := by
  have hoC : o ∉ C := fun h => by have := hev o h; omega
  rw [addDissociated_iff_coeff_int] at hC ⊢
  intro c hc hsum
  rw [Finset.sum_insert hoC] at hsum
  have h2 : (2 : ℤ) ∣ ∑ y ∈ C, c y * y := Finset.dvd_sum fun y hy =>
    Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero (hev y hy)) _
  have hco : c o = 0 := by
    rcases hc o (Finset.mem_insert_self o C) with h | h | h
    · rw [h] at hsum; omega
    · exact h
    · rw [h] at hsum; omega
  rw [hco, zero_mul, zero_add] at hsum
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact hco
  · exact hC c (fun y hy => hc y (Finset.mem_insert_of_mem hy)) hsum x hx

/-! ## Integer realisation (R2) -/

/-- A nonzero real is not killed by some `ℚ`-linear functional: a coordinate function of a
basis of `ℝ` over `ℚ`. -/
theorem exists_rat_dual_ne_zero {w : ℝ} (hw : w ≠ 0) : ∃ f : ℝ →ₗ[ℚ] ℚ, f w ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have hr : b.repr w ≠ 0 := fun h => hw (b.repr.map_eq_zero_iff.1 h)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hr
  exact ⟨b.coord i, by simpa [Module.Basis.coord_apply] using hi⟩

/-- A `ℚ`-linear functional on `ℝ` that vanishes at no element of a given finite set of nonzero
reals. -/
theorem exists_rat_functional (S : Finset ℝ) (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ ψ : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ S, ψ v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert w S hw ih =>
    obtain ⟨g, hg⟩ := ih fun v hv => hS v (Finset.mem_insert_of_mem hv)
    by_cases hgw : g w = 0
    · have hw0 : w ≠ 0 := hS w (Finset.mem_insert_self w S)
      obtain ⟨f, hf⟩ := exists_rat_dual_ne_zero hw0
      obtain ⟨t, ht⟩ :=
        Infinite.exists_notMem_finset (insert (0 : ℚ) (S.image fun v => -(g v) / f v))
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact ht (Finset.mem_insert_self _ _)
      refine ⟨g + t • f, fun v hv => ?_⟩
      rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hgw, zero_add]
        exact mul_ne_zero ht0 hf
      · intro h
        by_cases hfv : f v = 0
        · rw [hfv, mul_zero, add_zero] at h
          exact hg v hv h
        · apply ht
          refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨v, hv, ?_⟩)
          rw [div_eq_iff hfv]
          linarith
    · refine ⟨g, fun v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hgw
      · exact hg v hv

/-- **Integer realisation.**  For a finite set `A` of reals there is a map `g : ℝ → ℤ` such that
the `{-1, 0, 1}`-relations among the elements of `A` are exactly the relations among their
images. -/
theorem exists_int_realisation (A : Finset ℝ) :
    ∃ g : ℝ → ℤ, ∀ c : ℝ → ℤ, (∀ x ∈ A, c x = -1 ∨ c x = 0 ∨ c x = 1) →
      ((∑ x ∈ A, (c x : ℝ) * x = 0) ↔ ∑ x ∈ A, c x * g x = 0) := by
  classical
  set S : Finset ℝ := ((Fintype.piFinset fun _ : A => ({-1, 0, 1} : Finset ℤ)).image
    fun ε => ∑ b : A, (ε b : ℝ) * b).filter (· ≠ 0) with hS
  obtain ⟨ψ, hψ⟩ := exists_rat_functional S (fun v hv => (Finset.mem_filter.1 hv).2)
  have hmem : ∀ c : ℝ → ℤ, (∀ x ∈ A, c x = -1 ∨ c x = 0 ∨ c x = 1) →
      ∑ x ∈ A, (c x : ℝ) * x ≠ 0 → ∑ x ∈ A, (c x : ℝ) * x ∈ S := by
    intro c hc hne
    rw [hS, Finset.mem_filter]
    refine ⟨Finset.mem_image.2 ⟨fun b => c b, ?_, ?_⟩, hne⟩
    · rw [Fintype.mem_piFinset]
      intro b
      rcases hc b b.2 with h | h | h <;> simp [h]
    · exact Finset.sum_coe_sort A (fun x => (c x : ℝ) * x)
  have hlin : ∀ c : ℝ → ℤ, ψ (∑ x ∈ A, (c x : ℝ) * x) = ∑ x ∈ A, (c x : ℚ) * ψ x := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← zsmul_eq_mul x (c x), map_zsmul, zsmul_eq_mul]
  obtain ⟨D, hD, g, hg⟩ : ∃ D : ℤ, D ≠ 0 ∧ ∃ g : ℝ → ℤ, ∀ x ∈ A, (g x : ℚ) = D * ψ x := by
    refine ⟨∏ x ∈ A, ((ψ x).den : ℤ),
      Finset.prod_ne_zero_iff.2 fun x _ => by exact_mod_cast (ψ x).den_nz,
      fun x => (ψ x).num * ∏ y ∈ A.erase x, ((ψ y).den : ℤ), fun x hx => ?_⟩
    rw [← Finset.mul_prod_erase A (fun y => ((ψ y).den : ℤ)) hx]
    push_cast
    rw [← Rat.mul_den_eq_num (ψ x)]
    ring
  refine ⟨g, fun c hc => ?_⟩
  have key : ((∑ x ∈ A, c x * g x : ℤ) : ℚ) = D * ψ (∑ x ∈ A, (c x : ℝ) * x) := by
    rw [hlin, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hg x hx]
    ring
  constructor
  · intro h
    have h2 : ((∑ x ∈ A, c x * g x : ℤ) : ℚ) = 0 := by rw [key, h, map_zero, mul_zero]
    exact_mod_cast h2
  · intro h
    by_contra hne
    have h1 := hψ _ (hmem c hc hne)
    have h2 : ((∑ x ∈ A, c x * g x : ℤ) : ℚ) = 0 := by rw [h]; simp
    rw [key] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hD (by exact_mod_cast h3)
    · exact h1 h3

/-- Two-point relations in a realisation. -/
theorem rel_two_point {P : Finset ℝ} {g : ℝ → ℤ}
    (hrel : ∀ c : ℝ → ℤ, (∀ x ∈ P, c x = -1 ∨ c x = 0 ∨ c x = 1) →
      ((∑ x ∈ P, (c x : ℝ) * x = 0) ↔ ∑ x ∈ P, c x * g x = 0))
    {x y : ℝ} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    (x - y = 0 ↔ g x - g y = 0) ∧ (x + y = 0 ↔ g x + g y = 0) := by
  classical
  constructor
  · have hc : ∀ z ∈ P, ((if z = x then 1 else 0) - (if z = y then 1 else 0) : ℤ) = -1 ∨
        ((if z = x then 1 else 0) - (if z = y then 1 else 0) : ℤ) = 0 ∨
        ((if z = x then 1 else 0) - (if z = y then 1 else 0) : ℤ) = 1 := by
      intro z _
      split_ifs <;> norm_num
    have h := hrel (fun z => (if z = x then 1 else 0) - (if z = y then 1 else 0)) hc
    have e1 : ∑ z ∈ P, ((((if z = x then 1 else 0) - (if z = y then 1 else 0) : ℤ)) : ℝ) * z
        = x - y := by
      simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos hx,
        if_pos hy]
    have e2 : ∑ z ∈ P, ((if z = x then 1 else 0) - (if z = y then 1 else 0)) * g z
        = g x - g y := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', if_pos hx, if_pos hy]
    rw [← e1, ← e2]
    exact h
  · have hc : ∀ z ∈ P, ((if z = x then 1 else 0) + (if z = y then 1 else 0) : ℤ) = -1 ∨
        ((if z = x then 1 else 0) + (if z = y then 1 else 0) : ℤ) = 0 ∨
        ((if z = x then 1 else 0) + (if z = y then 1 else 0) : ℤ) = 1 := by
      intro z _
      by_cases h1 : z = x
      · have h2 : ¬ z = y := fun h2 => hxy (h1.symm.trans h2)
        rw [if_pos h1, if_neg h2]
        norm_num
      · rw [if_neg h1]
        split_ifs <;> norm_num
    have h := hrel (fun z => (if z = x then 1 else 0) + (if z = y then 1 else 0)) hc
    have e1 : ∑ z ∈ P, ((((if z = x then 1 else 0) + (if z = y then 1 else 0) : ℤ)) : ℝ) * z
        = x + y := by
      simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul,
        Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos hx,
        if_pos hy]
    have e2 : ∑ z ∈ P, ((if z = x then 1 else 0) + (if z = y then 1 else 0)) * g z
        = g x + g y := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', if_pos hx, if_pos hy]
    rw [← e1, ← e2]
    exact h

/-- **Integer model of a finite set of positive reals.**  A nonempty finite set `P` of positive
reals has a model `Q` made of positive integers, with the same number of elements, some odd
element, and such that every dissociated subset of `Q` comes from a dissociated subset of `P` of
the same size. -/
theorem exists_int_model (P : Finset ℝ) (hpos : ∀ x ∈ P, 0 < x) (hne : P.Nonempty) :
    ∃ Q : Finset ℤ, Q.card = P.card ∧ (∀ y ∈ Q, 0 < y) ∧ (∃ y ∈ Q, y % 2 = 1) ∧
      ∀ C ⊆ Q, AddDissociated (C : Set ℤ) →
        ∃ B ⊆ P, B.card = C.card ∧ AddDissociated (B : Set ℝ) := by
  classical
  obtain ⟨g0, hg0⟩ := exists_int_realisation P
  -- single-point relations
  have hc1 : ∀ x : ℝ, ∀ z ∈ P, (if z = x then (1 : ℤ) else 0) = -1 ∨
      (if z = x then (1 : ℤ) else 0) = 0 ∨ (if z = x then (1 : ℤ) else 0) = 1 := by
    intro x z _
    split_ifs <;> simp
  have hg0ne : ∀ x ∈ P, g0 x ≠ 0 := by
    intro x hx h0
    have h2 := (hg0 (fun z => if z = x then (1 : ℤ) else 0) (hc1 x)).2 (by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos hx, h0])
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', if_pos hx] at h2
    exact (hpos x hx).ne' h2
  -- divide by the gcd
  obtain ⟨g, hgg, hg1⟩ := Finset.extract_gcd g0 hne
  have hG0 : P.gcd g0 ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := hne
    exact hg0ne x hx (Finset.gcd_eq_zero_iff.1 h x hx)
  have hrel : ∀ c : ℝ → ℤ, (∀ x ∈ P, c x = -1 ∨ c x = 0 ∨ c x = 1) →
      ((∑ x ∈ P, (c x : ℝ) * x = 0) ↔ ∑ x ∈ P, c x * g x = 0) := by
    intro c hc
    rw [hg0 c hc]
    have e : ∑ x ∈ P, c x * g0 x = P.gcd g0 * ∑ x ∈ P, c x * g x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hgg x hx]
      ring
    rw [e]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h hG0
      · exact h
    · intro h
      rw [h, mul_zero]
  have hgne : ∀ x ∈ P, g x ≠ 0 := by
    intro x hx h0
    have h2 := (hrel (fun z => if z = x then (1 : ℤ) else 0) (hc1 x)).2 (by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos hx, h0])
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', if_pos hx] at h2
    exact (hpos x hx).ne' h2
  have hinj : Set.InjOn (fun x => |g x|) P := by
    intro x hx y hy hxy
    by_contra hne'
    have hxy' : |g x| = |g y| := hxy
    obtain ⟨hsub, hadd⟩ := rel_two_point hrel hx hy hne'
    rcases abs_eq_abs.1 hxy' with h | h
    · exact hne' (by linarith [hsub.2 (by rw [h]; ring)])
    · linarith [hadd.2 (by rw [h]; ring), hpos x hx, hpos y hy]
  have hodd : ∃ x ∈ P, g x % 2 = 1 := by
    by_contra hcon
    push_neg at hcon
    have h2 : (2 : ℤ) ∣ P.gcd g := Finset.dvd_gcd fun x hx => by
      have := hcon x hx
      omega
    rw [hg1] at h2
    omega
  refine ⟨P.image (fun x => |g x|), Finset.card_image_of_injOn hinj, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact abs_pos.2 (hgne x hx)
  · obtain ⟨x, hx, hx2⟩ := hodd
    refine ⟨|g x|, Finset.mem_image_of_mem _ hx, ?_⟩
    rcases abs_choice (g x) with h | h <;> rw [h] <;> omega
  · intro C hC hCd
    set B := P.filter (fun x => |g x| ∈ C) with hB
    have hBP : B ⊆ P := Finset.filter_subset _ _
    have hinjB : Set.InjOn (fun x => |g x|) B := hinj.mono (Finset.coe_subset.2 hBP)
    have hBC : B.image (fun x => |g x|) = C := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact (Finset.mem_filter.1 hx).2
      · intro hy
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 (hC hy)
        have hxy' : |g x| = y := hxy
        have hgx : |g x| ∈ C := by rw [hxy']; exact hy
        exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hgx⟩, hxy⟩
    refine ⟨B, hBP, ?_, ?_⟩
    · rw [← hBC, Finset.card_image_of_injOn hinjB]
    · rw [addDissociated_iff_coeff]
      intro c hc hsum x hx
      -- integer coefficients on `P`, zero outside `B`
      set ci : ℝ → ℤ := fun z => if z ∈ B then (if c z = 1 then 1 else if c z = -1 then -1 else 0)
        else 0 with hci_def
      have hci : ∀ z ∈ B, (ci z : ℝ) = c z := by
        intro z hz
        rw [hci_def]
        simp only [if_pos hz]
        rcases hc z hz with h | h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
        · rw [h]; norm_num
      have hci3 : ∀ z, ci z = -1 ∨ ci z = 0 ∨ ci z = 1 := by
        intro z
        rw [hci_def]
        dsimp only
        split_ifs <;> simp
      have hci0 : ∀ z ∈ P, z ∉ B → ci z * g z = 0 := by
        intro z _ hz
        rw [hci_def]
        simp only [if_neg hz, zero_mul]
      have hci0' : ∀ z ∈ P, z ∉ B → (ci z : ℝ) * z = 0 := by
        intro z _ hz
        rw [hci_def]
        simp only [if_neg hz, Int.cast_zero, zero_mul]
      have hrelP : ∑ z ∈ P, (ci z : ℝ) * z = 0 := by
        rw [← Finset.sum_subset hBP hci0']
        have e : ∑ z ∈ B, (ci z : ℝ) * z = ∑ z ∈ B, c z * z :=
          Finset.sum_congr rfl fun z hz => by rw [hci z hz]
        rw [e]
        exact hsum
      have hrelZ : ∑ z ∈ B, ci z * g z = 0 := by
        rw [Finset.sum_subset hBP hci0]
        exact (hrel ci (fun z _ => hci3 z)).1 hrelP
      -- transport to `C` through the sign of `g`
      let inv := Function.invFunOn (fun x => |g x|) (B : Set ℝ)
      have hinv : ∀ z ∈ B, inv (|g z|) = z := fun z hz => hinjB.leftInvOn_invFunOn hz
      set e : ℤ → ℤ := fun y => ci (inv y) * Int.sign (g (inv y)) with he_def
      have he : ∀ z ∈ B, e (|g z|) = ci z * Int.sign (g z) := by
        intro z hz
        show ci (inv (|g z|)) * Int.sign (g (inv (|g z|))) = ci z * Int.sign (g z)
        rw [hinv z hz]
      have hsign : ∀ z ∈ P, Int.sign (g z) = -1 ∨ Int.sign (g z) = 1 := by
        intro z hz
        rcases lt_or_gt_of_ne (hgne z hz) with h | h
        · exact Or.inl (Int.sign_eq_neg_one_of_neg h)
        · exact Or.inr (Int.sign_eq_one_of_pos h)
      have he3 : ∀ y ∈ C, e y = -1 ∨ e y = 0 ∨ e y = 1 := by
        intro y hy
        rw [← hBC] at hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        rw [he z hz]
        rcases hsign z (hBP hz) with h | h <;> rw [h] <;>
          rcases hci3 z with h' | h' | h' <;> rw [h'] <;> norm_num
      have hsumC : ∑ y ∈ C, e y * y = 0 := by
        rw [← hBC, Finset.sum_image hinjB]
        refine Eq.trans (Finset.sum_congr rfl fun z hz => ?_) hrelZ
        show e (|g z|) * |g z| = ci z * g z
        rw [he z hz, mul_assoc, Int.sign_mul_abs]
      have hz := (addDissociated_iff_coeff_int C).1 hCd e he3 hsumC (|g x|)
        (Finset.mem_filter.1 hx).2
      rw [he x hx] at hz
      have hcx : ci x = 0 := by
        rcases hsign x (hBP hx) with h | h <;> rw [h] at hz <;> omega
      rw [← hci x hx, hcx, Int.cast_zero]

/-! ## The divisor split (R3) for positive reals -/

/-- **Divisor split.**  If sets of positive odd integers without a dissociated `(k+2)`-subset
have at most `a` elements, and sets of positive reals without a dissociated `(k+1)`-subset have
at most `b` elements, then sets of positive reals without a dissociated `(k+2)`-subset have at
most `a + b` elements.  (In the notation of ESTADO: `M(k+1) ≤ F(k+1) + M(k)`.) -/
theorem card_le_of_odd_and_lower (k a b : ℕ)
    (hodd : ∀ O : Finset ℤ, (∀ y ∈ O, 0 < y) → (∀ y ∈ O, y % 2 = 1) →
      (∀ C ⊆ O, AddDissociated (C : Set ℤ) → C.card ≤ k + 1) → O.card ≤ a)
    (hlow : ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card ≤ b) :
    ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k + 1) → P.card ≤ a + b := by
  intro P hpos hP
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨Q, hQc, hQpos, ⟨o, hoQ, ho⟩, hQd⟩ := exists_int_model P hpos hne
  have hQ : ∀ C ⊆ Q, AddDissociated (C : Set ℤ) → C.card ≤ k + 1 := by
    intro C hC hCd
    obtain ⟨B, hBP, hBc, hBd⟩ := hQd C hC hCd
    rw [← hBc]
    exact hP B hBP hBd
  have hcard := Finset.card_filter_add_card_filter_not (s := Q) (fun y : ℤ => y % 2 = 1)
  have hO : (Q.filter (fun y : ℤ => y % 2 = 1)).card ≤ a :=
    hodd _ (fun y hy => hQpos y (Finset.mem_filter.1 hy).1)
      (fun y hy => (Finset.mem_filter.1 hy).2)
      (fun C hC hCd => hQ C (hC.trans (Finset.filter_subset _ _)) hCd)
  have hEk : ∀ C ⊆ Q.filter (fun y : ℤ => ¬ y % 2 = 1), AddDissociated (C : Set ℤ) →
      C.card ≤ k := by
    intro C hC hCd
    have hev : ∀ y ∈ C, y % 2 = 0 := fun y hy => by
      have := (Finset.mem_filter.1 (hC hy)).2
      omega
    have hoC : o ∉ C := fun h => by have := hev o h; omega
    have h1 := hQ (insert o C)
      (Finset.insert_subset_iff.2 ⟨hoQ, hC.trans (Finset.filter_subset _ _)⟩)
      (addDissociated_insert_odd C hCd hev o ho)
    rw [Finset.card_insert_of_notMem hoC] at h1
    omega
  have hEpos : ∀ x ∈ (Q.filter (fun y : ℤ => ¬ y % 2 = 1)).image (Int.cast : ℤ → ℝ),
      0 < x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact_mod_cast hQpos y (Finset.mem_filter.1 hy).1
  have hEd : ∀ B ⊆ (Q.filter (fun y : ℤ => ¬ y % 2 = 1)).image (Int.cast : ℤ → ℝ),
      AddDissociated (B : Set ℝ) → B.card ≤ k := by
    intro B hB hBd
    obtain ⟨C, hC, rfl⟩ := Finset.subset_image_iff.1 hB
    rw [Finset.card_image_of_injective _ Int.cast_injective]
    exact hEk C hC ((addDissociated_image_intCast C).1 hBd)
  have hE : (Q.filter (fun y : ℤ => ¬ y % 2 = 1)).card ≤ b := by
    have hb := hlow _ hEpos hEd
    rwa [Finset.card_image_of_injective _ Int.cast_injective] at hb
  omega


/-! ## Odd-layer reduction (from `SmallCases63.lean`; `positive_bound_zero` re-proved here) -/

/-- Positive sets with no dissociated subset at all are empty. -/
theorem positive_bound_zero (P : Finset ℝ) (hpos : ∀ x ∈ P, 0 < x)
    (hP : ∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ 0) : P.card ≤ 0 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have h := hP {x} (Finset.singleton_subset_iff.2 hx) (by
      rw [Finset.coe_singleton, addDissociated_singleton]
      exact (hpos x hx).ne')
    simp at h

/-- **Odd-layer reduction.**  If every set of positive odd integers without a dissociated
`(k+2)`-subset has at most `2 ^ k` elements (`F(k+1) ≤ 2 ^ k`, for every `k`), then
`erdos_963.parts.ii` holds. -/
theorem parts_ii_of_odd_bound
    (hF : ∀ k : ℕ, ∀ O : Finset ℤ, (∀ y ∈ O, 0 < y) → (∀ y ∈ O, y % 2 = 1) →
      (∀ C ⊆ O, AddDissociated (C : Set ℤ) → C.card ≤ k + 1) → O.card ≤ 2 ^ k) :
    ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ f n := by
  apply parts_ii_of_positive
  intro k
  induction k with
  | zero =>
    intro P hpos hP
    have := positive_bound_zero P hpos hP
    rw [pow_zero]
    omega
  | succ k ih =>
    intro P hpos hP
    have h := card_le_of_odd_and_lower k (2 ^ k) (2 ^ k - 1) (hF k)
      (fun P' hpos' hP' => by have := ih P' hpos' hP'; omega) P hpos hP
    have h2 : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- **Odd-layer reduction, truncated.**  `F(k+1) ≤ 2 ^ k` for `k + 1 ≤ K` gives `parts.ii` for
`1 ≤ n < 2 ^ (K + 2)`. -/
theorem parts_ii_le_of_odd_bound (K : ℕ)
    (hF : ∀ k : ℕ, k + 1 ≤ K → ∀ O : Finset ℤ, (∀ y ∈ O, 0 < y) → (∀ y ∈ O, y % 2 = 1) →
      (∀ C ⊆ O, AddDissociated (C : Set ℤ) → C.card ≤ k + 1) → O.card ≤ 2 ^ k) :
    ∀ n : ℕ, 1 ≤ n → n < 2 ^ (K + 2) → Nat.log 2 n ≤ f n := by
  apply parts_ii_of_positive_le K
  intro k hk
  induction k with
  | zero =>
    intro P hpos hP
    have := positive_bound_zero P hpos hP
    rw [pow_zero]
    omega
  | succ k ih =>
    intro P hpos hP
    have h := card_le_of_odd_and_lower k (2 ^ k) (2 ^ k - 1) (hF k hk)
      (fun P' hpos' hP' => by have := ih (by omega) P' hpos' hP'; omega) P hpos hP
    have h2 : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-! ## Coefficient form of dissociation in an abelian group and in `ZMod (2 ^ N)` -/

/-- Coefficient form of dissociation in any additive commutative group. -/
theorem addDissociated_iff_coeff_grp {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) :
    AddDissociated (s : Set G) ↔
      ∀ c : G → ℤ, (∀ x ∈ s, c x = -1 ∨ c x = 0 ∨ c x = 1) →
        ∑ x ∈ s, c x • x = 0 → ∀ x ∈ s, c x = 0 := by
  constructor
  · intro hs c hc hsum x hx
    have key : ∑ y ∈ s, c y • y =
        ∑ y ∈ s.filter (fun y => c y = 1), y - ∑ y ∈ s.filter (fun y => c y = -1), y := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases hc y hy with h | h | h <;> rw [h] <;> simp
    have htu : s.filter (fun y => c y = 1) = s.filter (fun y => c y = -1) :=
      hs (Finset.coe_subset.2 (Finset.filter_subset _ _))
        (Finset.coe_subset.2 (Finset.filter_subset _ _)) (by
          show ∑ y ∈ s.filter (fun y => c y = 1), y = ∑ y ∈ s.filter (fun y => c y = -1), y
          rw [← sub_eq_zero, ← key, hsum])
    rcases hc x hx with h | h | h
    · have hmem : x ∈ s.filter (fun y => c y = -1) := Finset.mem_filter.2 ⟨hx, h⟩
      rw [← htu] at hmem
      have h' := (Finset.mem_filter.1 hmem).2
      omega
    · exact h
    · have hmem : x ∈ s.filter (fun y => c y = 1) := Finset.mem_filter.2 ⟨hx, h⟩
      rw [htu] at hmem
      have h' := (Finset.mem_filter.1 hmem).2
      omega
  · intro h t ht u hu htu
    have ht' : t ⊆ s := Finset.coe_subset.1 ht
    have hu' : u ⊆ s := Finset.coe_subset.1 hu
    have htu' : ∑ x ∈ t, x = ∑ x ∈ u, x := htu
    let c : G → ℤ := fun y => (if y ∈ t then 1 else 0) - (if y ∈ u then 1 else 0)
    have hc : ∀ y ∈ s, c y = -1 ∨ c y = 0 ∨ c y = 1 := by
      intro y _
      simp only [c]
      split_ifs <;> norm_num
    have e : ∀ y, c y • y = (if y ∈ t then y else 0) - (if y ∈ u then y else 0) := by
      intro y
      simp only [c]
      split_ifs <;> simp
    have hsum : ∑ y ∈ s, c y • y = 0 := by
      simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 ht',
        Finset.inter_eq_right.2 hu']
      rw [htu', sub_self]
    have hz := h c hc hsum
    ext y
    constructor
    · intro hy
      have h0 := hz y (ht' hy)
      by_contra hyu
      simp only [c, if_pos hy, if_neg hyu] at h0
      norm_num at h0
    · intro hy
      have h0 := hz y (hu' hy)
      by_contra hyt
      simp only [c, if_pos hy, if_neg hyt] at h0
      norm_num at h0

/-- Coefficient form of dissociation for the image of a finite set under a map that is injective
on it. -/
theorem addDissociated_image_iff {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
    (B : Finset α) (φ : α → G) (hinj : Set.InjOn φ B) :
    AddDissociated ((B.image φ : Finset G) : Set G) ↔
      ∀ c : α → ℤ, (∀ y ∈ B, c y = -1 ∨ c y = 0 ∨ c y = 1) →
        ∑ y ∈ B, c y • φ y = 0 → ∀ y ∈ B, c y = 0 := by
  rw [addDissociated_iff_coeff_grp]
  constructor
  · intro h c hc hsum y hy
    haveI : Nonempty α := ⟨y⟩
    let inv := Function.invFunOn φ (B : Set α)
    have hinv : ∀ z ∈ B, inv (φ z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
    have h1 := h (fun x => c (inv x)) (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      show c (inv (φ z)) = -1 ∨ c (inv (φ z)) = 0 ∨ c (inv (φ z)) = 1
      rw [hinv z hz]
      exact hc z hz) (by
      rw [Finset.sum_image hinj]
      refine Eq.trans (Finset.sum_congr rfl fun z hz => ?_) hsum
      show c (inv (φ z)) • φ z = c z • φ z
      rw [hinv z hz])
    have h2 : c (inv (φ y)) = 0 := h1 (φ y) (Finset.mem_image_of_mem φ hy)
    rw [hinv y hy] at h2
    exact h2
  · intro h e he hsum x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine h (fun z => e (φ z)) (fun z hz => he _ (Finset.mem_image_of_mem φ hz)) ?_ y hy
    rw [Finset.sum_image hinj] at hsum
    exact hsum

/-- A `zsmul`-combination in `ZMod (2 ^ N)` is the cast of the integer combination of the
representatives. -/
theorem sum_zsmul_eq_cast {N : ℕ} (s : Finset (ZMod (2 ^ N))) (c : ZMod (2 ^ N) → ℤ) :
    ∑ x ∈ s, c x • x = ((∑ x ∈ s, c x * (x.val : ℤ) : ℤ) : ZMod (2 ^ N)) := by
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, zsmul_eq_mul]

/-- Dissociation in `ZMod (2 ^ N)` in terms of the integer representatives. -/
theorem addDissociated_zmod_iff {N : ℕ} (s : Finset (ZMod (2 ^ N))) :
    AddDissociated (s : Set (ZMod (2 ^ N))) ↔
      ∀ c : ZMod (2 ^ N) → ℤ, (∀ x ∈ s, c x = -1 ∨ c x = 0 ∨ c x = 1) →
        (2 ^ N : ℤ) ∣ ∑ x ∈ s, c x * (x.val : ℤ) → ∀ x ∈ s, c x = 0 := by
  rw [addDissociated_iff_coeff_grp]
  have key : ∀ c : ZMod (2 ^ N) → ℤ,
      ∑ x ∈ s, c x • x = 0 ↔ (2 ^ N : ℤ) ∣ ∑ x ∈ s, c x * (x.val : ℤ) := by
    intro c
    rw [sum_zsmul_eq_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  simp only [key]

/-- Two residues whose representatives are congruent modulo `2 ^ N` are equal. -/
theorem eq_of_dvd_sub_val {N : ℕ} {x y : ZMod (2 ^ N)}
    (h : (2 ^ N : ℤ) ∣ (x.val : ℤ) - y.val) : x = y := by
  have hx : (x.val : ℤ) < 2 ^ N := by exact_mod_cast ZMod.val_lt x
  have hy : (y.val : ℤ) < 2 ^ N := by exact_mod_cast ZMod.val_lt y
  have hx0 : (0 : ℤ) ≤ x.val := Int.natCast_nonneg _
  have hy0 : (0 : ℤ) ≤ y.val := Int.natCast_nonneg _
  have h0 : (x.val : ℤ) - y.val = 0 :=
    Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by linarith, by linarith⟩)
  exact ZMod.val_injective _ (by omega)

theorem four_dvd_two_pow {N : ℕ} (hN : 2 ≤ N) : (4 : ℤ) ∣ 2 ^ N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  exact ⟨2 ^ k, by ring⟩

/-- Two distinct residues `≡ 1 (mod 4)` exist only modulo `2 ^ N` with `N ≥ 2`. -/
theorem two_le_of_ne_mod_four {N : ℕ} {x y : ZMod (2 ^ N)} (hxy : x ≠ y)
    (hx : x.val % 4 = 1) (hy : y.val % 4 = 1) : 2 ≤ N := by
  by_contra hN
  have h2 : 2 ^ N ≤ 2 := by
    calc 2 ^ N ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 := by norm_num
  have hx' := ZMod.val_lt x
  have hy' := ZMod.val_lt y
  exact hxy (ZMod.val_injective _ (by omega))

/-! ## `COL` and the bridge -/

/-- `COL(d,N)`: every set of residues `≡ 1 (mod 4)` in `ZMod (2 ^ N)` without a dissociated
`(d+1)`-subset has at most `2 ^ (d - 1)` elements. -/
def COL (d N : ℕ) : Prop := ∀ R : Finset (ZMod (2 ^ N)), (∀ x ∈ R, x.val % 4 = 1) → (∀ C ⊆ R, AddDissociated (C : Set (ZMod (2 ^ N))) → C.card ≤ d) → R.card ≤ 2 ^ (d - 1)

/-- Any two distinct residues `≡ 1 (mod 4)` are dissociated. -/
theorem addDissociated_two {N : ℕ} {x y : ZMod (2 ^ N)} (hxy : x ≠ y)
    (hx : x.val % 4 = 1) (hy : y.val % 4 = 1) :
    AddDissociated (({x, y} : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N))) := by
  have hN := two_le_of_ne_mod_four hxy hx hy
  rw [addDissociated_zmod_iff]
  intro c hc hd
  have hcx := hc x (by simp)
  have hcy := hc y (by simp)
  rw [Finset.sum_pair hxy] at hd
  have h4 : (4 : ℤ) ∣ c x * x.val + c y * y.val := dvd_trans (four_dvd_two_pow hN) hd
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hcx with h1 | h1 | h1 <;> rcases hcy with h2 | h2 | h2 <;> rw [h1, h2] at h4 hd <;>
    first
    | (rcases hw with rfl | rfl <;> assumption)
    | (exfalso; omega)
    | (exfalso; apply hxy; apply eq_of_dvd_sub_val; convert hd using 1; ring1)
    | (exfalso; apply hxy.symm; apply eq_of_dvd_sub_val; convert hd using 1; ring1)

/-- Any three distinct residues `≡ 1 (mod 4)` are dissociated. -/
theorem addDissociated_three {N : ℕ} {x y z : ZMod (2 ^ N)} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : x.val % 4 = 1) (hy : y.val % 4 = 1) (hz : z.val % 4 = 1) :
    AddDissociated (({x, y, z} : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N))) := by
  have hN := two_le_of_ne_mod_four hxy hx hy
  rw [addDissociated_zmod_iff]
  intro c hc hd
  have hcx := hc x (by simp)
  have hcy := hc y (by simp)
  have hcz := hc z (by simp)
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hd
  have h4 : (4 : ℤ) ∣ c x * x.val + (c y * y.val + c z * z.val) :=
    dvd_trans (four_dvd_two_pow hN) hd
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hcx with h1 | h1 | h1 <;> rcases hcy with h2 | h2 | h2 <;>
    rcases hcz with h3 | h3 | h3 <;> rw [h1, h2, h3] at h4 hd <;>
    first
    | (rcases hw with rfl | rfl | rfl <;> assumption)
    | (exfalso; omega)
    | (exfalso; apply hxy; apply eq_of_dvd_sub_val; convert hd using 1; ring1)
    | (exfalso; apply hxy.symm; apply eq_of_dvd_sub_val; convert hd using 1; ring1)
    | (exfalso; apply hxz; apply eq_of_dvd_sub_val; convert hd using 1; ring1)
    | (exfalso; apply hxz.symm; apply eq_of_dvd_sub_val; convert hd using 1; ring1)
    | (exfalso; apply hyz; apply eq_of_dvd_sub_val; convert hd using 1; ring1)
    | (exfalso; apply hyz.symm; apply eq_of_dvd_sub_val; convert hd using 1; ring1)

/-- `COL(1,N)` for every `N`. -/
theorem COL_one (N : ℕ) : COL 1 N := by
  intro R hR hdis
  show R.card ≤ 1
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  have h := hdis {x, y} (Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩)
    (addDissociated_two hxy (hR x hx) (hR y hy))
  rw [Finset.card_pair hxy] at h
  omega

/-- `COL(2,N)` for every `N`. -/
theorem COL_two (N : ℕ) : COL 2 N := by
  intro R hR hdis
  show R.card ≤ 2
  by_contra hlt
  obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ R.card by omega)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hT
  have h := hdis _ hTR (addDissociated_three hxy hxz hyz (hR x (hTR (by simp)))
    (hR y (hTR (by simp))) (hR z (hTR (by simp))))
  omega

/-- **Bridge.**  If `COL(d,N)` holds for every `N`, then every set of positive odd integers
without a dissociated `(d+1)`-subset has at most `2 ^ (d - 1)` elements.  (Each `o` is replaced
by `±o ≡ 1 (mod 4)` and reduced modulo `2 ^ N`, with `2 ^ N` larger than twice the sum of the
set; the map is injective and a relation among the integers stays a relation among the
residues.) -/
theorem odd_bound_of_COL (d : ℕ) (hCOL : ∀ N, COL d N) (O : Finset ℤ)
    (hpos : ∀ y ∈ O, 0 < y) (hodd : ∀ y ∈ O, y % 2 = 1)
    (hO : ∀ C ⊆ O, AddDissociated (C : Set ℤ) → C.card ≤ d) : O.card ≤ 2 ^ (d - 1) := by
  classical
  set B : ℕ := (2 * ∑ y ∈ O, y).toNat with hB
  set N : ℕ := B + 2 with hN
  have hle : ∀ y ∈ O, y ≤ ∑ y ∈ O, y := fun y hy =>
    Finset.single_le_sum (fun z hz => (hpos z hz).le) hy
  have hsum0 : 0 ≤ ∑ y ∈ O, y := Finset.sum_nonneg fun y hy => (hpos y hy).le
  have hBeq : (B : ℤ) = 2 * ∑ y ∈ O, y := Int.toNat_of_nonneg (by linarith)
  have hBlt : (B : ℤ) < 2 ^ N := by
    have h1 : B < 2 ^ B := Nat.lt_two_pow_self
    have h2 : 2 ^ B ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hpair : ∀ y ∈ O, ∀ y' ∈ O, y + y' < 2 ^ N := by
    intro y hy y' hy'
    have := hle y hy
    have := hle y' hy'
    linarith
  -- sign normalisation into the class `1 (mod 4)`
  let σ : ℤ → ℤ := fun y => if y % 4 = 1 then y else -y
  have hσ4 : ∀ y ∈ O, σ y % 4 = 1 := by
    intro y hy
    have := hodd y hy
    simp only [σ]
    split_ifs with h <;> omega
  let φ : ℤ → ZMod (2 ^ N) := fun y => ((σ y : ℤ) : ZMod (2 ^ N))
  have h4N : (4 : ℤ) ∣ ((2 ^ N : ℕ) : ℤ) := ⟨2 ^ B, by rw [hN]; push_cast; ring⟩
  have hval : ∀ y ∈ O, (φ y).val % 4 = 1 := by
    intro y hy
    have e : (((φ y).val : ℕ) : ℤ) = σ y % ((2 ^ N : ℕ) : ℤ) := ZMod.val_intCast (σ y)
    have e2 : (((φ y).val : ℕ) : ℤ) % 4 = 1 := by
      rw [e, Int.emod_emod_of_dvd _ h4N]
      exact hσ4 y hy
    omega
  have hinj : Set.InjOn φ O := by
    intro y hy y' hy' h
    have h1 : ((2 ^ N : ℕ) : ℤ) ∣ σ y' - σ y :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (σ y) (σ y') (2 ^ N)).1 h
    have hb := hpair y hy y' hy'
    have hy0 := hpos y hy
    have hy0' := hpos y' hy'
    have h2 : σ y' - σ y = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h1
      rw [abs_lt]
      push_cast
      simp only [σ]
      constructor <;> split_ifs <;> linarith
    simp only [σ] at h2
    split_ifs at h2 <;> omega
  have hRc : (O.image φ).card = O.card := Finset.card_image_of_injOn hinj
  have hRval : ∀ x ∈ O.image φ, x.val % 4 = 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hval y hy
  have hRdis : ∀ C ⊆ O.image φ, AddDissociated (C : Set (ZMod (2 ^ N))) → C.card ≤ d := by
    intro C hC hCd
    set Bs := O.filter (fun y => φ y ∈ C) with hBs
    have hBsO : Bs ⊆ O := Finset.filter_subset _ _
    have hinjB : Set.InjOn φ Bs := hinj.mono (Finset.coe_subset.2 hBsO)
    have hBC : Bs.image φ = C := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact (Finset.mem_filter.1 hy).2
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hC hx)
        rw [← hyx] at hx ⊢
        exact Finset.mem_image_of_mem φ (Finset.mem_filter.2 ⟨hy, hx⟩)
    have hCd' : AddDissociated ((Bs.image φ : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N))) := by
      rw [hBC]; exact hCd
    rw [addDissociated_image_iff Bs φ hinjB] at hCd'
    have hBd : AddDissociated (Bs : Set ℤ) := by
      rw [addDissociated_iff_coeff_grp]
      intro c hc hsum
      let s : ℤ → ℤ := fun y => if y % 4 = 1 then 1 else -1
      have hsσ : ∀ y, s y * σ y = y := by
        intro y
        simp only [s, σ]
        split_ifs <;> ring
      have h1 := hCd' (fun y => c y * s y) (by
        intro y hy
        show c y * s y = -1 ∨ c y * s y = 0 ∨ c y * s y = 1
        simp only [s]
        rcases hc y hy with h | h | h <;> rw [h] <;> split_ifs <;> norm_num) (by
        show ∑ y ∈ Bs, (c y * s y) • φ y = 0
        have e : ∑ y ∈ Bs, (c y * s y) • φ y = ((∑ y ∈ Bs, c y * y : ℤ) : ZMod (2 ^ N)) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hy' : c y * s y * σ y = c y * y := by rw [mul_assoc, hsσ y]
          show (c y * s y) • ((σ y : ℤ) : ZMod (2 ^ N)) = ((c y * y : ℤ) : ZMod (2 ^ N))
          rw [zsmul_eq_mul, ← Int.cast_mul, hy']
        rw [e]
        have h0 : ∑ y ∈ Bs, c y * y = 0 := by simpa only [smul_eq_mul] using hsum
        rw [h0, Int.cast_zero])
      intro y hy
      have h2 : c y * s y = 0 := h1 y hy
      simp only [s] at h2
      split_ifs at h2 <;> omega
    have h3 := hO Bs hBsO hBd
    rw [← hBC, Finset.card_image_of_injOn hinjB]
    exact h3
  have h4 := hCOL N (O.image φ) hRval hRdis
  omega

/-- **Bridge to `parts.ii`, truncated.**  `COL(d,N)` for `1 ≤ d ≤ K` and every `N` gives
`erdos_963.parts.ii` for every `1 ≤ n < 2 ^ (K + 2)`. -/
theorem parts_ii_le_of_COL (K : ℕ) : (∀ d, 1 ≤ d → d ≤ K → ∀ N, COL d N) → ∀ n : ℕ, 1 ≤ n → n < 2 ^ (K + 2) → Nat.log 2 n ≤ Erdos963.f n := by
  intro hCOL
  apply parts_ii_le_of_odd_bound K
  intro k hk O hpos hodd hO
  have h := odd_bound_of_COL (k + 1) (hCOL (k + 1) (by omega) hk) O hpos hodd hO
  simpa using h

/-- **Bridge to `parts.ii`.**  `COL(d,N)` for every `d ≥ 1` and every `N` implies
`erdos_963.parts.ii`. -/
theorem parts_ii_of_COL : (∀ d N, 1 ≤ d → COL d N) → ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ Erdos963.f n := by
  intro hCOL
  apply parts_ii_of_odd_bound
  intro k O hpos hodd hO
  have h := odd_bound_of_COL (k + 1) (fun N => hCOL (k + 1) N (by omega)) O hpos hodd hO
  simpa using h

/-- `parts.ii` for `1 ≤ n < 16`, through the bridge from `COL(1,·)` and `COL(2,·)`. -/
theorem parts_ii_lt_16_via_COL : ∀ n : ℕ, 1 ≤ n → n < 16 → Nat.log 2 n ≤ Erdos963.f n := by
  intro n hn h16
  refine parts_ii_le_of_COL 2 (fun d hd1 hd2 N => ?_) n hn (by norm_num; omega)
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · exact COL_one N
  · exact COL_two N

/-! ## Small facts -/

/-- A `{-1,0,1}`-coefficient sum is at most the number of terms in absolute value. -/
theorem sum_coeff_bound {α : Type*} (Y : Finset α) (c : α → ℤ)
    (hc : ∀ y ∈ Y, c y = -1 ∨ c y = 0 ∨ c y = 1) :
    -(Y.card : ℤ) ≤ ∑ y ∈ Y, c y ∧ ∑ y ∈ Y, c y ≤ Y.card := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := ih (fun y hy => hc y (Finset.mem_insert_of_mem hy))
    have h2 := hc a (Finset.mem_insert_self a s)
    push_cast
    omega

/-- If every representative is `≡ 1 (mod m)`, a relation modulo a multiple of `m` has
coefficient sum `≡ 0 (mod m)`. -/
theorem dvd_sum_coeff {α : Type*} (m : ℤ) (D : Finset α) (v c : α → ℤ)
    (hv : ∀ x ∈ D, m ∣ v x - 1) (h : m ∣ ∑ x ∈ D, c x * v x) : m ∣ ∑ x ∈ D, c x := by
  have e : ∑ x ∈ D, c x = ∑ x ∈ D, c x * v x - ∑ x ∈ D, c x * (v x - 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  exact dvd_sub h (Finset.dvd_sum fun x hx => Dvd.dvd.mul_left (hv x hx) _)

/-- `COL(0,N)`: residues `≡ 1 (mod 4)` are nonzero, so a set without dissociated 1-subsets is
empty. -/
theorem COL_zero (N : ℕ) : COL 0 N := by
  intro R hR hdis
  rcases R.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exfalso
    have hx0 : x ≠ 0 := by
      intro h
      have := hR x hx
      rw [h, ZMod.val_zero] at this
      omega
    have := hdis {x} (Finset.singleton_subset_iff.2 hx) (by
      rw [Finset.coe_singleton, addDissociated_singleton]; exact hx0)
    simp at this

/-! ## The valuation tree (`ronda-1/3`, Lemma 3.1 and Corollary 3.2) -/

/-- `p`-independence modulo `2 ^ N`: no `{-1,0,1}`-combination of the differences `y - p`
(`y ∈ Y`, integer representatives) is `≡ 0 (mod 2 ^ N)` unless its coefficients at every
`y ≠ p` vanish. -/
def PIndep (N : ℕ) (p : ZMod (2 ^ N)) (Y : Finset (ZMod (2 ^ N))) : Prop :=
  ∀ c : ZMod (2 ^ N) → ℤ, (∀ y ∈ Y, c y = -1 ∨ c y = 0 ∨ c y = 1) →
    (2 ^ N : ℤ) ∣ ∑ y ∈ Y, c y * ((y.val : ℤ) - p.val) → ∀ y ∈ Y, y ≠ p → c y = 0

/-- Lemma 3.1, one step: adjoining a point at a strictly lower level keeps `p`-independence. -/
theorem pindep_insert {N t : ℕ} (htN : t + 1 ≤ N) {p b : ZMod (2 ^ N)}
    {Y : Finset (ZMod (2 ^ N))} (hY : PIndep N p Y)
    (hYt : ∀ y ∈ Y, (2 ^ (t + 1) : ℤ) ∣ (y.val : ℤ) - p.val)
    (hb : ¬ (2 ^ (t + 1) : ℤ) ∣ (b.val : ℤ) - p.val) : PIndep N p (insert b Y) := by
  have hbY : b ∉ Y := fun h => hb (hYt b h)
  intro c hc hdvd
  rw [Finset.sum_insert hbY] at hdvd
  have hdiv : (2 ^ (t + 1) : ℤ) ∣ (2 ^ N : ℤ) := pow_dvd_pow 2 htN
  have hYdvd : (2 ^ (t + 1) : ℤ) ∣ ∑ y ∈ Y, c y * ((y.val : ℤ) - p.val) :=
    Finset.dvd_sum fun y hy => Dvd.dvd.mul_left (hYt y hy) _
  have hcb : c b = 0 := by
    have h1 : (2 ^ (t + 1) : ℤ) ∣ c b * ((b.val : ℤ) - p.val) := by
      have h2 := dvd_sub (dvd_trans hdiv hdvd) hYdvd
      rwa [add_sub_cancel_right] at h2
    rcases hc b (Finset.mem_insert_self b Y) with h | h | h
    · rw [h, neg_one_mul, dvd_neg] at h1
      exact absurd h1 hb
    · exact h
    · rw [h, one_mul] at h1
      exact absurd h1 hb
  rw [hcb, zero_mul, zero_add] at hdvd
  intro y hy hyp
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hcb
  · exact hY c (fun z hz => hc z (Finset.mem_insert_of_mem hz)) hdvd y hy hyp

/-- **Valuation tree** (Lemma 3.1 + Corollary 3.2 of `ronda-1/3`, in inductive form).  If the
representatives of a nonempty `I ⊆ ZMod (2 ^ N)` are pairwise congruent modulo `2 ^ t`, then `I`
contains a point `p` and a `p`-independent set `Y ∋ p` with `|I| ≤ 2 ^ (|Y| - 1)`.  (Split `I`
by the next binary digit; keep the larger half and add one point of the other half.) -/
theorem tree_zmod (N : ℕ) : ∀ m t : ℕ, t + m = N → ∀ I : Finset (ZMod (2 ^ N)), I.Nonempty →
    (∀ x ∈ I, ∀ y ∈ I, (2 ^ t : ℤ) ∣ (x.val : ℤ) - y.val) →
    ∃ p ∈ I, ∃ Y ⊆ I, p ∈ Y ∧ I.card ≤ 2 ^ (Y.card - 1) ∧ PIndep N p Y := by
  classical
  intro m
  induction m with
  | zero =>
    intro t ht I hI hcong
    obtain ⟨p, hp⟩ := hI
    have hsingle : I = {p} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun x hx => ?_⟩
      apply eq_of_dvd_sub_val
      have := hcong x hx p hp
      rwa [show t = N by omega] at this
    refine ⟨p, hp, {p}, Finset.singleton_subset_iff.2 hp, Finset.mem_singleton_self p, ?_, ?_⟩
    · rw [hsingle]; simp
    · intro c _ _ y hy hyp
      exact absurd (Finset.mem_singleton.1 hy) hyp
  | succ m ih =>
    intro t ht I hI hcong
    have htN : t + 1 ≤ N := by omega
    obtain ⟨a, ha⟩ := hI
    have hcard : (I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val)).card +
        (I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val)).card = I.card :=
      Finset.card_filter_add_card_filter_not _
    have haI0 : a ∈ I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val) :=
      Finset.mem_filter.2 ⟨ha, by simp⟩
    have hI0c : ∀ x ∈ I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val),
        ∀ y ∈ I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val),
        (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - y.val := by
      intro x hx y hy
      have h1 := (Finset.mem_filter.1 hx).2
      have h2 := (Finset.mem_filter.1 hy).2
      have := dvd_sub h1 h2
      rwa [sub_sub_sub_cancel_right] at this
    have hodd : ∀ x ∈ I, ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val →
        ∃ u : ℤ, (x.val : ℤ) - a.val = 2 ^ t * u ∧ u % 2 = 1 := by
      intro x hx hnd
      obtain ⟨u, hu⟩ := hcong x hx a ha
      refine ⟨u, hu, ?_⟩
      rcases Int.emod_two_eq_zero_or_one u with h | h
      · exfalso
        apply hnd
        obtain ⟨r, hr⟩ : ∃ r, u = 2 * r := ⟨u / 2, by omega⟩
        exact ⟨r, by rw [hu, hr]; ring⟩
      · exact h
    have hI1c : ∀ x ∈ I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val),
        ∀ y ∈ I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val),
        (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - y.val := by
      intro x hx y hy
      obtain ⟨u, hu, hu2⟩ := hodd x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      obtain ⟨w, hw, hw2⟩ := hodd y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2
      obtain ⟨s, hs⟩ : ∃ s, u - w = 2 * s := ⟨(u - w) / 2, by omega⟩
      refine ⟨s, ?_⟩
      have e : (x.val : ℤ) - y.val = ((x.val : ℤ) - a.val) - ((y.val : ℤ) - a.val) := by ring
      rw [e, hu, hw]
      linear_combination (2 : ℤ) ^ t * hs
    by_cases hI1e : I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val) = ∅
    · -- one half only: all of `I` is congruent modulo `2 ^ (t + 1)`
      have hII0 : I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val) = I := by
        apply Finset.filter_true_of_mem
        intro x hx
        by_contra hx'
        have hx1 : x ∈ I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val) :=
          Finset.mem_filter.2 ⟨hx, hx'⟩
        rw [hI1e] at hx1
        exact Finset.notMem_empty x hx1
      have := ih (t + 1) (by omega) _ ⟨a, haI0⟩ hI0c
      rwa [hII0] at this
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hI1e
      rcases le_total (I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val)).card
          (I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val)).card with hle | hle
      · -- keep the half of `a`, add `b`
        obtain ⟨p, hp, Y, hYI, hpY, hcardY, hY⟩ := ih (t + 1) (by omega) _ ⟨a, haI0⟩ hI0c
        have hbY : b ∉ Y := fun h => (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 (hYI h)).2
        refine ⟨p, (Finset.mem_filter.1 hp).1, insert b Y,
          Finset.insert_subset (Finset.mem_filter.1 hb).1 (hYI.trans (Finset.filter_subset _ _)),
          Finset.mem_insert_of_mem hpY, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hbY]
          have hY1 : 1 ≤ Y.card := Finset.card_pos.2 ⟨p, hpY⟩
          have h2 : 2 ^ (Y.card + 1 - 1) = 2 * 2 ^ (Y.card - 1) := by
            rw [show Y.card + 1 - 1 = (Y.card - 1) + 1 by omega, pow_succ]
            ring
          rw [h2]
          omega
        · refine pindep_insert htN hY (fun y hy => hI0c y (hYI hy) p hp) ?_
          intro h
          apply (Finset.mem_filter.1 hb).2
          have := dvd_add h (Finset.mem_filter.1 hp).2
          rwa [sub_add_sub_cancel] at this
      · -- keep the half of `b`, add `a`
        obtain ⟨p, hp, Y, hYI, hpY, hcardY, hY⟩ := ih (t + 1) (by omega) _ ⟨b, hb⟩ hI1c
        have haY : a ∉ Y := fun h => (Finset.mem_filter.1 (hYI h)).2 (by simp)
        refine ⟨p, (Finset.mem_filter.1 hp).1, insert a Y,
          Finset.insert_subset ha (hYI.trans (Finset.filter_subset _ _)),
          Finset.mem_insert_of_mem hpY, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem haY]
          have hY1 : 1 ≤ Y.card := Finset.card_pos.2 ⟨p, hpY⟩
          have h2 : 2 ^ (Y.card + 1 - 1) = 2 * 2 ^ (Y.card - 1) := by
            rw [show Y.card + 1 - 1 = (Y.card - 1) + 1 by omega, pow_succ]
            ring
          rw [h2]
          omega
        · refine pindep_insert htN hY (fun y hy => hI1c y (hYI hy) p hp) ?_
          intro h
          apply (Finset.mem_filter.1 hp).2
          have := dvd_neg.2 h
          rwa [neg_sub] at this

/-- A `p`-independent set has no `{-1,0,1}`-relation with coefficient sum `0` on any subset. -/
theorem pindep_zero_sum {N : ℕ} {p : ZMod (2 ^ N)} {Y Z : Finset (ZMod (2 ^ N))}
    (hY : PIndep N p Y) (hZY : Z ⊆ Y) (c : ZMod (2 ^ N) → ℤ)
    (hc : ∀ y ∈ Z, c y = -1 ∨ c y = 0 ∨ c y = 1) (hs : ∑ y ∈ Z, c y = 0)
    (hd : (2 ^ N : ℤ) ∣ ∑ y ∈ Z, c y * (y.val : ℤ)) : ∀ y ∈ Z, c y = 0 := by
  classical
  let c' : ZMod (2 ^ N) → ℤ := fun y => if y ∈ Z then c y else 0
  have hc' : ∀ y ∈ Y, c' y = -1 ∨ c' y = 0 ∨ c' y = 1 := by
    intro y _
    simp only [c']
    split_ifs with h
    · exact hc y h
    · right; left; rfl
  have hsum : ∑ y ∈ Y, c' y * ((y.val : ℤ) - p.val) = ∑ y ∈ Z, c y * (y.val : ℤ) := by
    have e1 : ∑ y ∈ Y, c' y * ((y.val : ℤ) - p.val) =
        ∑ y ∈ Z, c y * ((y.val : ℤ) - p.val) := by
      rw [← Finset.sum_subset hZY (fun y _ hy => by simp only [c', if_neg hy, zero_mul])]
      exact Finset.sum_congr rfl fun y hy => by simp only [c', if_pos hy]
    rw [e1]
    have e2 : ∑ y ∈ Z, c y * ((y.val : ℤ) - p.val) =
        ∑ y ∈ Z, c y * (y.val : ℤ) - (∑ y ∈ Z, c y) * p.val := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e2, hs, zero_mul, sub_zero]
  have h1 := hY c' hc' (by rw [hsum]; exact hd)
  have hne : ∀ y ∈ Z, y ≠ p → c y = 0 := by
    intro y hy hyp
    have := h1 y (hZY hy) hyp
    simpa only [c', if_pos hy] using this
  intro y hy
  by_cases hyp : y = p
  · have e : c y + ∑ z ∈ Z.erase y, c z = ∑ z ∈ Z, c z := Finset.add_sum_erase Z c hy
    have h0 : ∑ z ∈ Z.erase y, c z = 0 := Finset.sum_eq_zero fun z hz =>
      hne z (Finset.mem_of_mem_erase hz)
        (fun hzp => Finset.ne_of_mem_erase hz (hzp.trans hyp.symm))
    omega
  · exact hne y hy hyp

/-- Affine independence in `ZMod (2 ^ n)`: no nonzero `{-1,0,1}`-combination with coefficient
sum `0` vanishes. -/
def AffIndep (n : ℕ) (Y : Finset (ZMod (2 ^ n))) : Prop :=
  ∀ c : ZMod (2 ^ n) → ℤ, (∀ y ∈ Y, c y = -1 ∨ c y = 0 ∨ c y = 1) → ∑ y ∈ Y, c y = 0 →
    ∑ y ∈ Y, c y • y = 0 → ∀ y ∈ Y, c y = 0

/-- **Tree lemma** (`ronda-1/3`, Lemma 3.1 + Corollary 3.2).  In `ZMod (2 ^ n)`, a set whose
affinely independent subsets have at most `k` elements has at most `2 ^ (k - 1)` elements. -/
theorem card_le_of_affIndep (n k : ℕ) (I : Finset (ZMod (2 ^ n)))
    (hI : ∀ Y ⊆ I, AffIndep n Y → Y.card ≤ k) : I.card ≤ 2 ^ (k - 1) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨p, _, Y, hYI, hpY, hcard, hY⟩ :=
    tree_zmod n n 0 (by omega) I hne (fun x _ y _ => by simp)
  have hYa : AffIndep n Y := by
    intro c hc hs hz
    have hd : (2 ^ n : ℤ) ∣ ∑ y ∈ Y, c y * (y.val : ℤ) := by
      rw [sum_zsmul_eq_cast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz
    exact pindep_zero_sum hY (Finset.Subset.refl Y) c hc hs hd
  have hk := hI Y hYI hYa
  calc I.card ≤ 2 ^ (Y.card - 1) := hcard
    _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## Lemma 3.3 and the one-class bound -/

/-- The identification `y ↦ 1 + 8 y` of `ZMod (2 ^ n)` with the class `1 (mod 8)` of
`ZMod (2 ^ (n + 3))` (on representatives). -/
def iota (n : ℕ) (y : ZMod (2 ^ n)) : ZMod (2 ^ (n + 3)) := ((1 + 8 * y.val : ℕ) : ZMod (2 ^ (n + 3)))

theorem iota_val (n : ℕ) (y : ZMod (2 ^ n)) : (iota n y).val = 1 + 8 * y.val := by
  have hy := ZMod.val_lt y
  have h8 : 2 ^ (n + 3) = 2 ^ n * 8 := by rw [pow_add]; norm_num
  exact ZMod.val_natCast_of_lt (by omega)

/-- **Lemma 3.3** (`ronda-1/3`).  For `Y ⊆ ZMod (2 ^ n)` with at most 7 elements, `1 + 8 Y` is
dissociated in `ZMod (2 ^ (n + 3))` iff `Y` is affinely independent in `ZMod (2 ^ n)`. -/
theorem dissociated_iota_iff (n : ℕ) (Y : Finset (ZMod (2 ^ n))) (hY : Y.card ≤ 7) :
    AddDissociated ((Y.image (iota n) : Finset (ZMod (2 ^ (n + 3)))) : Set (ZMod (2 ^ (n + 3)))) ↔ AffIndep n Y := by
  have hinj : Set.InjOn (iota n) Y := by
    intro y _ y' _ h
    have := congrArg ZMod.val h
    rw [iota_val, iota_val] at this
    exact ZMod.val_injective _ (by omega)
  rw [addDissociated_image_iff Y (iota n) hinj]
  have key : ∀ c : ZMod (2 ^ n) → ℤ,
      (∑ y ∈ Y, c y • iota n y = 0 ↔
        (2 ^ (n + 3) : ℤ) ∣ ∑ y ∈ Y, c y + 8 * ∑ y ∈ Y, c y * (y.val : ℤ)) := by
    intro c
    have e : ∑ y ∈ Y, c y • iota n y =
        ((∑ y ∈ Y, c y + 8 * ∑ y ∈ Y, c y * (y.val : ℤ) : ℤ) : ZMod (2 ^ (n + 3))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [zsmul_eq_mul]
      unfold iota
      push_cast
      ring
    rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have keyY : ∀ c : ZMod (2 ^ n) → ℤ,
      (∑ y ∈ Y, c y • y = 0 ↔ (2 ^ n : ℤ) ∣ ∑ y ∈ Y, c y * (y.val : ℤ)) := by
    intro c
    rw [sum_zsmul_eq_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have h8 : (2 : ℤ) ^ (n + 3) = 8 * 2 ^ n := by ring
  constructor
  · intro h c hc hs hz
    apply h c hc
    rw [key, hs, zero_add, h8]
    exact mul_dvd_mul_left 8 ((keyY c).1 hz)
  · intro h c hc hz
    rw [key] at hz
    have h8s : (8 : ℤ) ∣ ∑ y ∈ Y, c y := by
      have h1 : (8 : ℤ) ∣ ∑ y ∈ Y, c y + 8 * ∑ y ∈ Y, c y * (y.val : ℤ) :=
        dvd_trans ⟨2 ^ n, h8⟩ hz
      have h2 := dvd_sub h1 (dvd_mul_right 8 (∑ y ∈ Y, c y * (y.val : ℤ)))
      rwa [add_sub_cancel_right] at h2
    have hb := sum_coeff_bound Y c hc
    have hY' : (Y.card : ℤ) ≤ 7 := by exact_mod_cast hY
    have hs : ∑ y ∈ Y, c y = 0 := by omega
    rw [hs, zero_add, h8] at hz
    have hz' : (2 ^ n : ℤ) ∣ ∑ y ∈ Y, c y * (y.val : ℤ) :=
      (mul_dvd_mul_iff_left (by norm_num : (8 : ℤ) ≠ 0)).1 hz
    exact h c hc hs ((keyY c).2 hz')

/-- **One class mod 8** (Corollary 3.2 + Lemma 3.3; Plasma's one-class bound): a set of residues
`≡ 1 (mod 8)` in `ZMod (2 ^ N)` without a dissociated `(d+1)`-subset, `d ≤ 6`, has at most
`2 ^ (d - 1)` elements. -/
theorem one_class_bound (N d : ℕ) (hd : d ≤ 6) (A : Finset (ZMod (2 ^ N)))
    (hA : ∀ x ∈ A, x.val % 8 = 1)
    (hdis : ∀ C ⊆ A, AddDissociated (C : Set (ZMod (2 ^ N))) → C.card ≤ d) :
    A.card ≤ 2 ^ (d - 1) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hN : N < 3
  · have h1 : A.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := ZMod.val_lt x
      have hy' := ZMod.val_lt y
      have h4 : 2 ^ N ≤ 4 := by
        calc 2 ^ N ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 := by norm_num
      have := hA x hx
      have := hA y hy
      exact ZMod.val_injective _ (by omega)
    calc A.card ≤ 1 := h1
      _ ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  obtain ⟨p, _, Y, hYA, hpY, hcard, hY⟩ :=
    tree_zmod (k + 3) k 3 (by omega) A hne (fun x hx y hy => by
      have := hA x hx
      have := hA y hy
      rw [show (2 : ℤ) ^ 3 = 8 by norm_num]
      omega)
  -- every subset of `Y` with at most 7 elements is dissociated (Lemma 3.3)
  have hYd : ∀ Z ⊆ Y, Z.card ≤ 7 → AddDissociated (Z : Set (ZMod (2 ^ (k + 3)))) := by
    intro Z hZY hZ
    rw [addDissociated_zmod_iff]
    intro c hc hz
    have h8 : (8 : ℤ) ∣ ∑ y ∈ Z, c y :=
      dvd_sum_coeff 8 Z (fun y => (y.val : ℤ)) c
        (fun y hy => by
          have := hA y (hYA (hZY hy))
          show (8 : ℤ) ∣ (y.val : ℤ) - 1
          omega)
        (dvd_trans ⟨2 ^ k, by ring⟩ hz)
    have hb := sum_coeff_bound Z c hc
    have hZ' : (Z.card : ℤ) ≤ 7 := by exact_mod_cast hZ
    have hs : ∑ y ∈ Z, c y = 0 := by omega
    exact pindep_zero_sum hY hZY c hc hs hz
  have hYd' : Y.card ≤ d := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨Z, hZY, hZ⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ Y.card by omega)
    have := hdis Z (hZY.trans hYA) (hYd Z hZY (by omega))
    omega
  calc A.card ≤ 2 ^ (Y.card - 1) := hcard
    _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## Theorem A: `AB(d,N)` implies `COL(d,N)` -/

open Classical in
/-- `allowed(A)` (`ronda-1/3` §1): the residues `b ≡ 5 (mod 8)` such that no `d`-subset `W` of
`A` has `W ∪ {b}` dissociated. -/
noncomputable def allowed (d N : ℕ) (A : Finset (ZMod (2 ^ N))) : Finset (ZMod (2 ^ N)) :=
  Finset.univ.filter fun b => b.val % 8 = 5 ∧
    ∀ W ⊆ A, W.card = d → ¬ AddDissociated ((insert b W : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N)))

/-- `AB(d,N)` (`ronda-1/3` §1): every set `A` of residues `≡ 1 (mod 8)` without a dissociated
`(d+1)`-subset and with `|A| > 2 ^ (d - 2)` has `|A| + |allowed(A)| ≤ 2 ^ (d - 1)`. -/
def AB (d N : ℕ) : Prop :=
  ∀ A : Finset (ZMod (2 ^ N)), (∀ x ∈ A, x.val % 8 = 1) →
    (∀ C ⊆ A, AddDissociated (C : Set (ZMod (2 ^ N))) → C.card ≤ d) →
    2 ^ (d - 2) < A.card → A.card + (allowed d N A).card ≤ 2 ^ (d - 1)

/-- `5` is a unit modulo `2 ^ N`. -/
theorem isUnit_five (N : ℕ) : IsUnit (5 : ZMod (2 ^ N)) := by
  have h : Nat.Coprime 5 (2 ^ N) := Nat.Coprime.pow_right N (by decide)
  have := (ZMod.unitOfCoprime 5 h).isUnit
  rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this

theorem val_five_mul {N : ℕ} (hN : 3 ≤ N) (x : ZMod (2 ^ N)) :
    (5 * x).val % 8 = 5 * x.val % 8 := by
  have e : (5 * x : ZMod (2 ^ N)) = ((5 * x.val : ℕ) : ZMod (2 ^ N)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ k, by ring⟩

/-- Multiplication by a unit preserves dissociation. -/
theorem addDissociated_image_mul_unit {N : ℕ} (u : ZMod (2 ^ N)) (hu : IsUnit u)
    (S : Finset (ZMod (2 ^ N))) :
    AddDissociated ((S.image (fun x => u * x) : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N))) ↔
      AddDissociated (S : Set (ZMod (2 ^ N))) := by
  have hinj : Set.InjOn (fun x => u * x) S := fun x _ y _ h => hu.mul_left_cancel h
  rw [addDissociated_image_iff S _ hinj, addDissociated_iff_coeff_grp]
  have key : ∀ c : ZMod (2 ^ N) → ℤ, ∑ y ∈ S, c y • (u * y) = u * ∑ y ∈ S, c y • y := by
    intro c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring
  simp only [key]
  constructor
  · intro h c hc hs
    exact h c hc (by rw [hs, mul_zero])
  · intro h c hc hs
    exact h c hc (hu.mul_left_cancel (by rw [hs, mul_zero]))

/-- **Theorem A** (`ronda-1/3` §2): `AB(d,N)` implies `COL(d,N)`.  (For `d ≤ 1` the hypothesis
is not needed.) -/
theorem COL_of_AB (d N : ℕ) (hAB : AB d N) : COL d N := by
  classical
  obtain rfl | rfl | hd : d = 0 ∨ d = 1 ∨ 2 ≤ d := by omega
  · exact COL_zero N
  · exact COL_one N
  intro R hR hdis
  by_cases hN : N < 3
  · have h1 : R.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := ZMod.val_lt x
      have hy' := ZMod.val_lt y
      have h4 : 2 ^ N ≤ 4 := by
        calc 2 ^ N ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 := by norm_num
      have := hR x hx
      have := hR y hy
      exact ZMod.val_injective _ (by omega)
    calc R.card ≤ 1 := h1
      _ ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  push_neg at hN
  -- the key step, for a set split into the two classes mod 8, the class `1` not smaller
  have main : ∀ A' B' : Finset (ZMod (2 ^ N)), (∀ x ∈ A', x.val % 8 = 1) →
      (∀ x ∈ B', x.val % 8 = 5) →
      (∀ C ⊆ A' ∪ B', AddDissociated (C : Set (ZMod (2 ^ N))) → C.card ≤ d) →
      B'.card ≤ A'.card → (A' ∪ B').card ≤ 2 ^ (d - 1) := by
    intro A' B' hA' hB' hdis' hle
    have hu := Finset.card_union_le A' B'
    by_cases hsmall : A'.card ≤ 2 ^ (d - 2)
    · have h2 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
        rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
        ring
      omega
    · push_neg at hsmall
      have hAd : ∀ C ⊆ A', AddDissociated (C : Set (ZMod (2 ^ N))) → C.card ≤ d :=
        fun C hC hCd => hdis' C (hC.trans Finset.subset_union_left) hCd
      have hBsub : B' ⊆ allowed d N A' := by
        intro b hb
        simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hB' b hb, fun W hWA hWc hWd => ?_⟩
        have hbW : b ∉ W := fun hbW => by
          have h1 := hA' b (hWA hbW)
          have h2 := hB' b hb
          omega
        have := hdis' (insert b W) (Finset.insert_subset (Finset.mem_union_right _ hb)
          (hWA.trans Finset.subset_union_left)) hWd
        rw [Finset.card_insert_of_notMem hbW, hWc] at this
        omega
      have h1 := hAB A' hA' hAd hsmall
      have h2 := Finset.card_le_card hBsub
      omega
  -- the two classes of `R`
  have hA1 : ∀ x ∈ R.filter (fun x => x.val % 8 = 1), x.val % 8 = 1 :=
    fun x hx => (Finset.mem_filter.1 hx).2
  have hB5 : ∀ x ∈ R.filter (fun x => x.val % 8 = 5), x.val % 8 = 5 :=
    fun x hx => (Finset.mem_filter.1 hx).2
  have hAB_R : R.filter (fun x => x.val % 8 = 1) ∪ R.filter (fun x => x.val % 8 = 5) = R := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have := hR x h
      rcases (show x.val % 8 = 1 ∨ x.val % 8 = 5 by omega) with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
  rcases le_total (R.filter (fun x => x.val % 8 = 5)).card
      (R.filter (fun x => x.val % 8 = 1)).card with hle | hle
  · have := main _ _ hA1 hB5 (by rw [hAB_R]; exact hdis) hle
    rwa [hAB_R] at this
  · -- multiply by `5`, which swaps the two classes
    have hu5 := isUnit_five N
    have hμinj : Function.Injective (fun x : ZMod (2 ^ N) => 5 * x) :=
      fun x y h => hu5.mul_left_cancel h
    have hRμ : (R.filter (fun x => x.val % 8 = 5)).image (fun x => 5 * x) ∪
        (R.filter (fun x => x.val % 8 = 1)).image (fun x => 5 * x) =
        R.image (fun x => 5 * x) := by
      rw [← Finset.image_union, Finset.union_comm, hAB_R]
    have := main ((R.filter (fun x => x.val % 8 = 5)).image (fun x => 5 * x))
      ((R.filter (fun x => x.val % 8 = 1)).image (fun x => 5 * x))
      (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        have h1 := val_five_mul hN y
        have h2 := hB5 y hy
        omega)
      (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        have h1 := val_five_mul hN y
        have h2 := hA1 y hy
        omega)
      (by
        rw [hRμ]
        intro C hC hCd
        have hCC : (R.filter (fun y => 5 * y ∈ C)).image (fun x => 5 * x) = C := by
          ext x
          constructor
          · intro hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
            exact (Finset.mem_filter.1 hy).2
          · intro hx
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hC hx)
            rw [← hyx] at hx ⊢
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hy, hx⟩)
        have hCd' : AddDissociated
            ((R.filter (fun y => 5 * y ∈ C) : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N))) := by
          rw [← addDissociated_image_mul_unit 5 hu5, hCC]
          exact hCd
        rw [← hCC, Finset.card_image_of_injective _ hμinj]
        exact hdis _ (Finset.filter_subset _ _) hCd')
      (by
        rw [Finset.card_image_of_injective _ hμinj, Finset.card_image_of_injective _ hμinj]
        exact hle)
    rw [hRμ, Finset.card_image_of_injective _ hμinj] at this
    exact this

/-! ## `AB(3,N)`, hence `COL(3,N)` (Theorem B) -/

/-- For three distinct residues `≡ 1 (mod 8)` and one `b ≡ 5 (mod 8)`, `W ∪ {b}` is
dissociated unless `b = -(w1 + w2 + w3)`. -/
theorem dissociated_insert_three {N : ℕ} {w1 w2 w3 b : ZMod (2 ^ N)} (h12 : w1 ≠ w2)
    (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) (h1 : w1.val % 8 = 1) (h2 : w2.val % 8 = 1)
    (h3 : w3.val % 8 = 1) (hb : b.val % 8 = 5) (hsum : b + (w1 + w2 + w3) ≠ 0) :
    AddDissociated ((insert b {w1, w2, w3} : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N))) := by
  have hN : 3 ≤ N := by
    by_contra hN
    have h4 : 2 ^ N ≤ 4 := by
      calc 2 ^ N ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 := by norm_num
    have := ZMod.val_lt b
    omega
  have h8 : (8 : ℤ) ∣ 2 ^ N := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
    exact ⟨2 ^ k, by ring⟩
  have hbW : b ∉ ({w1, w2, w3} : Finset (ZMod (2 ^ N))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> omega
  have hW := addDissociated_three h12 h13 h23 (by omega) (by omega) (by omega)
  rw [addDissociated_zmod_iff] at hW ⊢
  intro c hc hd
  have hd' := hd
  rw [Finset.sum_insert hbW] at hd'
  have hd'' := hd'
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hd''
  have hcb := hc b (Finset.mem_insert_self _ _)
  have hc1 := hc w1 (by simp)
  have hc2 := hc w2 (by simp)
  have hc3 := hc w3 (by simp)
  have eb : (b.val : ℤ) = 8 * ((b.val : ℤ) / 8) + 5 := by omega
  have e1 : (w1.val : ℤ) = 8 * ((w1.val : ℤ) / 8) + 1 := by omega
  have e2 : (w2.val : ℤ) = 8 * ((w2.val : ℤ) / 8) + 1 := by omega
  have e3 : (w3.val : ℤ) = 8 * ((w3.val : ℤ) / 8) + 1 := by omega
  have h8c : (8 : ℤ) ∣ 5 * c b + c w1 + c w2 + c w3 := by
    have e : 5 * c b + c w1 + c w2 + c w3 =
        (c b * (b.val : ℤ) + (c w1 * (w1.val : ℤ) + (c w2 * (w2.val : ℤ) + c w3 * (w3.val : ℤ)))) -
        8 * (c b * ((b.val : ℤ) / 8) + c w1 * ((w1.val : ℤ) / 8) + c w2 * ((w2.val : ℤ) / 8) +
          c w3 * ((w3.val : ℤ) / 8)) := by
      linear_combination (-(c b)) * eb + (-(c w1)) * e1 + (-(c w2)) * e2 + (-(c w3)) * e3
    rw [e]
    exact dvd_sub (dvd_trans h8 hd'') (dvd_mul_right 8 _)
  have hcase : c b = 0 ∨ (c w1 = c b ∧ c w2 = c b ∧ c w3 = c b) := by
    rcases hcb with f | f | f <;> rcases hc1 with f1 | f1 | f1 <;>
      rcases hc2 with f2 | f2 | f2 <;> rcases hc3 with f3 | f3 | f3 <;>
      rw [f, f1, f2, f3] at h8c ⊢ <;> omega
  rcases hcase with h0 | ⟨f1, f2, f3⟩
  · -- `c b = 0`: a relation on the dissociated set `W`
    rw [h0, zero_mul, zero_add] at hd'
    have hz := hW c (fun x hx => hc x (Finset.mem_insert_of_mem hx)) hd'
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact h0
    · exact hz x hx
  · by_cases h0 : c b = 0
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    · exfalso
      apply hsum
      have hrel : (2 ^ N : ℤ) ∣ c b * ((b.val : ℤ) + (w1.val + w2.val + w3.val)) := by
        rw [f1, f2, f3] at hd''
        convert hd'' using 1
        ring
      have hrel' : (2 ^ N : ℤ) ∣ (b.val : ℤ) + (w1.val + w2.val + w3.val) := by
        rcases (show c b = -1 ∨ c b = 1 by omega) with e | e
        · rw [e, neg_one_mul, dvd_neg] at hrel
          exact hrel
        · rw [e, one_mul] at hrel
          exact hrel
      have e : (b + (w1 + w2 + w3) : ZMod (2 ^ N)) =
          (((b.val : ℤ) + (w1.val + w2.val + w3.val) : ℤ) : ZMod (2 ^ N)) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
      rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hrel'

/-- If `W ∪ {b}` is not dissociated (`W` three residues `≡ 1 (mod 8)`, `b ≡ 5 (mod 8)`), then
`b + Σ W = 0`. -/
theorem add_sum_eq_zero_of_not_dissociated {N : ℕ} {W : Finset (ZMod (2 ^ N))} {b : ZMod (2 ^ N)}
    (hW : W.card = 3) (hW1 : ∀ x ∈ W, x.val % 8 = 1) (hb : b.val % 8 = 5)
    (hnd : ¬ AddDissociated ((insert b W : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N)))) :
    b + ∑ x ∈ W, x = 0 := by
  obtain ⟨w1, w2, w3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.1 hW
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
    show w1 + (w2 + w3) = w1 + w2 + w3 from (add_assoc _ _ _).symm]
  by_contra h
  exact hnd (dissociated_insert_three h12 h13 h23 (hW1 w1 (by simp)) (hW1 w2 (by simp))
    (hW1 w3 (by simp)) hb h)

/-- `AB(3,N)` for every `N` (`ronda-1/3`, Theorem B). -/
theorem AB_three (N : ℕ) : AB 3 N := by
  classical
  intro A hA hdis hcard
  have h4 : A.card ≤ 4 := one_class_bound N 3 (by norm_num) A hA hdis
  have hc3 : 3 ≤ A.card := by norm_num at hcard; omega
  show A.card + (allowed 3 N A).card ≤ 4
  have key : ∀ b ∈ allowed 3 N A, ∀ W ⊆ A, W.card = 3 → b + ∑ x ∈ W, x = 0 := by
    intro b hb W hWA hW
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact add_sum_eq_zero_of_not_dissociated hW (fun x hx => hA x (hWA hx)) hb.1 (hb.2 W hWA hW)
  rcases (show A.card = 3 ∨ A.card = 4 by omega) with h3 | h4'
  · -- at most one allowed `b`, namely `-(Σ A)`
    have hsub : allowed 3 N A ⊆ {-(∑ x ∈ A, x)} := by
      intro b hb
      rw [Finset.mem_singleton]
      exact eq_neg_of_add_eq_zero_left (key b hb A (Finset.Subset.refl A) h3)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  · -- no allowed `b`: two different 3-subsets have different sums
    have hempty : allowed 3 N A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      obtain ⟨a, ha, a', ha', haa'⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
      have e1 := key b hb (A.erase a) (Finset.erase_subset a A)
        (by rw [Finset.card_erase_of_mem ha]; omega)
      have e2 := key b hb (A.erase a') (Finset.erase_subset a' A)
        (by rw [Finset.card_erase_of_mem ha']; omega)
      have s1 : ∑ x ∈ A.erase a, x + a = ∑ x ∈ A, x := Finset.sum_erase_add A _ ha
      have s2 : ∑ x ∈ A.erase a', x + a' = ∑ x ∈ A, x := Finset.sum_erase_add A _ ha'
      apply haa'
      linear_combination s1 - s2 - e1 + e2
    rw [hempty, Finset.card_empty]
    omega

/-- `COL(3,N)` for every `N` (Theorem B, through Theorem A). -/
theorem COL_three (N : ℕ) : COL 3 N := COL_of_AB 3 N (AB_three N)

/-- `erdos_963.parts.ii` for `1 ≤ n < 32`, structurally: `COL(1..3)` and the bridge (a re-proof
of `parts_ii_le_31` without case trees). -/
theorem parts_ii_lt_32_of_COL : ∀ n : ℕ, 1 ≤ n → n < 32 → Nat.log 2 n ≤ Erdos963.f n := by
  intro n hn h32
  refine parts_ii_le_of_COL 3 (fun d hd1 hd3 N => ?_) n hn (by norm_num; omega)
  obtain rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · exact COL_one N
  · exact COL_two N
  · exact COL_three N

/-! ## `AB(4,N)`, hence `COL(4,N)` (`ronda-1/3`, Theorem C)

The counting of Proposition 4.2 is reorganised: instead of the shapes of the whole valuation
tree we use one *heavy* point `p` (at every level its own half is at least as large as the
other half) and the three levels `a < b < c` seen from `p`.  Every allowed `b` gives, for each
transversal `(z, y, q)` of the three level classes, `-b - 3p ∈ {Z+Y+Q, Y+Q, Z+Q, Z+Y}`
(`Z = z - p`, etc.; Lemma 4.1), and a sumset bound in `ZMod (2 ^ N)` (`card_add_card_le_four`,
which uses only that `3` is a unit) finishes the count. -/

/-! ### Levels -/

/-- The exponent of `2` in an integer (`0` for `0`). -/
noncomputable def lev (u : ℤ) : ℕ := u.natAbs.factorization 2

theorem dvd_iff_le_lev {u : ℤ} (hu : u ≠ 0) (k : ℕ) : (2 : ℤ) ^ k ∣ u ↔ k ≤ lev u := by
  have e : (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by norm_cast
  rw [e, Int.natCast_dvd]
  exact Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hu)

/-- The level of `x` seen from `p`: the exponent of `2` in the difference of the
representatives. -/
noncomputable def lvl {N : ℕ} (p x : ZMod (2 ^ N)) : ℕ := lev ((x.val : ℤ) - p.val)

theorem dvd_iff_le_lvl {N : ℕ} {p x : ZMod (2 ^ N)} (h : x ≠ p) (k : ℕ) :
    (2 : ℤ) ^ k ∣ (x.val : ℤ) - p.val ↔ k ≤ lvl p x :=
  dvd_iff_le_lev (fun h0 => h (ZMod.val_injective _ (by omega))) k

theorem lvl_lt {N : ℕ} {p x : ZMod (2 ^ N)} (h : x ≠ p) : lvl p x < N := by
  by_contra hN
  exact h (eq_of_dvd_sub_val ((dvd_iff_le_lvl h N).2 (not_lt.1 hN)))

theorem ne_of_lvl_ne {N : ℕ} {p u v : ZMod (2 ^ N)} (h : lvl p u ≠ lvl p v) : u ≠ v := by
  rintro rfl
  exact h rfl

/-- Membership in the set of points congruent to `p` modulo `2 ^ k`, in terms of levels. -/
theorem mem_filter_dvd_iff {N : ℕ} {A : Finset (ZMod (2 ^ N))} {p : ZMod (2 ^ N)} (k : ℕ)
    (x : ZMod (2 ^ N)) :
    x ∈ A.filter (fun x => (2 ^ k : ℤ) ∣ (x.val : ℤ) - p.val) ↔
      x ∈ A ∧ (x = p ∨ k ≤ lvl p x) := by
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hd⟩
    refine ⟨hx, ?_⟩
    by_cases hxp : x = p
    · exact Or.inl hxp
    · exact Or.inr ((dvd_iff_le_lvl hxp k).1 hd)
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    by_cases hxp : x = p
    · rw [hxp, sub_self]
      exact dvd_zero _
    · rcases h with h | h
      · exact absurd h hxp
      · exact (dvd_iff_le_lvl hxp k).2 h

/-- Divisibility of a difference in `ZMod (2 ^ N)` by `2 ^ k` (`k ≤ N`) is divisibility of the
difference of the representatives. -/
theorem zmod_dvd_iff {N k : ℕ} (hk : k ≤ N) (x p : ZMod (2 ^ N)) :
    (2 : ZMod (2 ^ N)) ^ k ∣ x - p ↔ (2 : ℤ) ^ k ∣ (x.val : ℤ) - p.val := by
  have e : x - p = (((x.val : ℤ) - p.val : ℤ) : ZMod (2 ^ N)) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [e]
  constructor
  · rintro ⟨w, hw⟩
    have e2 : (((x.val : ℤ) - p.val : ℤ) : ZMod (2 ^ N)) =
        ((2 ^ k * (w.val : ℤ) : ℤ) : ZMod (2 ^ N)) := by
      rw [hw]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e2
    have h2 : (2 : ℤ) ^ k ∣ ((2 ^ N : ℕ) : ℤ) := by
      push_cast
      exact pow_dvd_pow 2 hk
    have h3 := dvd_sub (dvd_mul_right ((2 : ℤ) ^ k) (w.val : ℤ)) (dvd_trans h2 e2)
    rwa [sub_sub_cancel] at h3
  · rintro ⟨m, hm⟩
    refine ⟨(m : ZMod (2 ^ N)), ?_⟩
    rw [hm]
    first
      | (push_cast; done)
      | (push_cast; ring)

/-! ### `p`-independence along levels (Lemma 3.1) -/

theorem pindep_single {N : ℕ} (p : ZMod (2 ^ N)) : PIndep N p {p} := by
  intro c _ _ y hy hyp
  exact absurd (Finset.mem_singleton.1 hy) hyp

/-- Lemma 3.1, one step: adjoining a point strictly below every level of `Y`. -/
theorem pindep_insert_lvl {N : ℕ} {p x : ZMod (2 ^ N)} {Y : Finset (ZMod (2 ^ N))}
    (hY : PIndep N p Y) (hxp : x ≠ p) (hlt : ∀ y ∈ Y, y ≠ p → lvl p x < lvl p y) :
    PIndep N p (insert x Y) := by
  refine pindep_insert (t := lvl p x) (by have := lvl_lt hxp; omega) hY ?_ ?_
  · intro y hy
    by_cases hyp : y = p
    · rw [hyp, sub_self]
      exact dvd_zero _
    · exact (dvd_iff_le_lvl hyp _).2 (hlt y hy hyp)
  · intro h
    have := (dvd_iff_le_lvl hxp _).1 h
    omega

theorem pindep_chain3 {N : ℕ} {p w1 w2 w3 : ZMod (2 ^ N)} (h1 : w1 ≠ p) (h2 : w2 ≠ p)
    (h3 : w3 ≠ p) (h12 : lvl p w1 < lvl p w2) (h23 : lvl p w2 < lvl p w3) :
    PIndep N p {w1, w2, w3, p} := by
  have s3 : PIndep N p {w3, p} := pindep_insert_lvl (pindep_single p) h3 (by
    intro y hy hyp
    exact absurd (Finset.mem_singleton.1 hy) hyp)
  have s2 : PIndep N p {w2, w3, p} := pindep_insert_lvl s3 h2 (by
    intro y hy hyp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h
    · rw [h]; exact h23
    · exact absurd h hyp)
  exact pindep_insert_lvl s2 h1 (by
    intro y hy hyp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h
    · rw [h]; exact h12
    · rw [h]; omega
    · exact absurd h hyp)

theorem pindep_chain4 {N : ℕ} {p w1 w2 w3 w4 : ZMod (2 ^ N)} (h1 : w1 ≠ p) (h2 : w2 ≠ p)
    (h3 : w3 ≠ p) (h4 : w4 ≠ p) (h12 : lvl p w1 < lvl p w2) (h23 : lvl p w2 < lvl p w3)
    (h34 : lvl p w3 < lvl p w4) : PIndep N p {w1, w2, w3, w4, p} := by
  have s := pindep_chain3 h2 h3 h4 h23 h34
  exact pindep_insert_lvl s h1 (by
    intro y hy hyp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h
    · rw [h]; exact h12
    · rw [h]; omega
    · rw [h]; omega
    · exact absurd h hyp)

theorem card_chain3 {N : ℕ} {p w1 w2 w3 : ZMod (2 ^ N)} (h1 : w1 ≠ p) (h2 : w2 ≠ p)
    (h3 : w3 ≠ p) (h12 : lvl p w1 < lvl p w2) (h23 : lvl p w2 < lvl p w3) :
    ({w1, w2, w3, p} : Finset (ZMod (2 ^ N))).card = 4 := by
  have e1 : w1 ∉ ({w2, w3, p} : Finset (ZMod (2 ^ N))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lvl_ne (p := p) (by omega), ne_of_lvl_ne (p := p) (by omega), h1⟩
  have e2 : w2 ∉ ({w3, p} : Finset (ZMod (2 ^ N))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lvl_ne (p := p) (by omega), h2⟩
  have c1 := Finset.card_insert_of_notMem e1
  have c2 := Finset.card_insert_of_notMem e2
  have c3 := Finset.card_pair h3
  omega

theorem card_chain4 {N : ℕ} {p w1 w2 w3 w4 : ZMod (2 ^ N)} (h1 : w1 ≠ p) (h2 : w2 ≠ p)
    (h3 : w3 ≠ p) (h4 : w4 ≠ p) (h12 : lvl p w1 < lvl p w2) (h23 : lvl p w2 < lvl p w3)
    (h34 : lvl p w3 < lvl p w4) : ({w1, w2, w3, w4, p} : Finset (ZMod (2 ^ N))).card = 5 := by
  have e1 : w1 ∉ ({w2, w3, w4, p} : Finset (ZMod (2 ^ N))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lvl_ne (p := p) (by omega), ne_of_lvl_ne (p := p) (by omega), ne_of_lvl_ne (p := p) (by omega), h1⟩
  have c1 := Finset.card_insert_of_notMem e1
  have c2 := card_chain3 h2 h3 h4 h23 h34
  omega

/-- A `p`-independent set of residues `≡ 1 (mod 8)` with at most 7 elements is dissociated
(Lemma 3.3: a relation has coefficient sum `≡ 0 (mod 8)`, hence `0`). -/
theorem dissociated_of_pindep {N : ℕ} (hN : 3 ≤ N) {p : ZMod (2 ^ N)}
    {Y : Finset (ZMod (2 ^ N))} (hY : PIndep N p Y) (h8 : ∀ x ∈ Y, x.val % 8 = 1)
    (hcard : Y.card ≤ 7) : AddDissociated (Y : Set (ZMod (2 ^ N))) := by
  rw [addDissociated_zmod_iff]
  intro c hc hz
  have h8N : (8 : ℤ) ∣ 2 ^ N := by
    obtain ⟨k, hk⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
    rw [hk]
    exact ⟨2 ^ k, by ring⟩
  have h8' : (8 : ℤ) ∣ ∑ y ∈ Y, c y :=
    dvd_sum_coeff 8 Y (fun y => (y.val : ℤ)) c
      (fun y hy => by
        have := h8 y hy
        show (8 : ℤ) ∣ (y.val : ℤ) - 1
        omega)
      (dvd_trans h8N hz)
  have hb := sum_coeff_bound Y c hc
  have hY' : (Y.card : ℤ) ≤ 7 := by exact_mod_cast hcard
  have hs : ∑ y ∈ Y, c y = 0 := by omega
  exact pindep_zero_sum hY (Finset.Subset.refl Y) c hc hs hz

/-! ### A heavy point of the valuation tree -/

/-- **Heavy point.**  If the representatives of a nonempty `I ⊆ ZMod (2 ^ N)` are pairwise
congruent modulo `2 ^ t`, some `p ∈ I` has, at every level `k ≥ t`, at least as many points
congruent to it modulo `2 ^ (k+1)` as points congruent modulo `2 ^ k` but not `2 ^ (k+1)`.
(Same induction as `tree_zmod`: keep the larger half.) -/
theorem heavy_point (N : ℕ) : ∀ m t : ℕ, t + m = N → ∀ I : Finset (ZMod (2 ^ N)), I.Nonempty →
    (∀ x ∈ I, ∀ y ∈ I, (2 ^ t : ℤ) ∣ (x.val : ℤ) - y.val) →
    ∃ p ∈ I, ∀ k, t ≤ k →
      (I.filter fun x => (2 ^ k : ℤ) ∣ (x.val : ℤ) - p.val).card ≤
        2 * (I.filter fun x => (2 ^ (k + 1) : ℤ) ∣ (x.val : ℤ) - p.val).card := by
  intro m
  induction m with
  | zero =>
    intro t ht I hI hcong
    obtain ⟨p, hp⟩ := hI
    have hsingle : I = {p} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun x hx => ?_⟩
      apply eq_of_dvd_sub_val
      have := hcong x hx p hp
      rwa [show t = N by omega] at this
    refine ⟨p, hp, fun k _ => ?_⟩
    have h1 : (I.filter fun x => (2 ^ k : ℤ) ∣ (x.val : ℤ) - p.val).card ≤ 1 := by
      calc _ ≤ I.card := Finset.card_filter_le _ _
        _ = 1 := by rw [hsingle, Finset.card_singleton]
    have h2 : 1 ≤ (I.filter fun x => (2 ^ (k + 1) : ℤ) ∣ (x.val : ℤ) - p.val).card :=
      Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, by rw [sub_self]; exact dvd_zero _⟩⟩
    omega
  | succ m ih =>
    intro t ht I hI hcong
    obtain ⟨a, ha⟩ := hI
    have hcard : (I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val)).card +
        (I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val)).card = I.card :=
      Finset.card_filter_add_card_filter_not _
    have haI0 : a ∈ I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val) :=
      Finset.mem_filter.2 ⟨ha, by simp⟩
    have hI0c : ∀ x ∈ I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val),
        ∀ y ∈ I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val),
        (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - y.val := by
      intro x hx y hy
      have h1 := (Finset.mem_filter.1 hx).2
      have h2 := (Finset.mem_filter.1 hy).2
      have := dvd_sub h1 h2
      rwa [sub_sub_sub_cancel_right] at this
    have hodd : ∀ x ∈ I, ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val →
        ∃ u : ℤ, (x.val : ℤ) - a.val = 2 ^ t * u ∧ u % 2 = 1 := by
      intro x hx hnd
      obtain ⟨u, hu⟩ := hcong x hx a ha
      refine ⟨u, hu, ?_⟩
      rcases Int.emod_two_eq_zero_or_one u with h | h
      · exfalso
        apply hnd
        obtain ⟨r, hr⟩ : ∃ r, u = 2 * r := ⟨u / 2, by omega⟩
        exact ⟨r, by rw [hu, hr]; ring⟩
      · exact h
    have hI1c : ∀ x ∈ I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val),
        ∀ y ∈ I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val),
        (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - y.val := by
      intro x hx y hy
      obtain ⟨u, hu, hu2⟩ := hodd x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      obtain ⟨w, hw, hw2⟩ := hodd y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2
      obtain ⟨s, hs⟩ : ∃ s, u - w = 2 * s := ⟨(u - w) / 2, by omega⟩
      refine ⟨s, ?_⟩
      have e : (x.val : ℤ) - y.val = ((x.val : ℤ) - a.val) - ((y.val : ℤ) - a.val) := by ring
      rw [e, hu, hw]
      linear_combination (2 : ℤ) ^ t * hs
    -- a half `H` containing the heavy point of the next level
    have key : ∀ H ⊆ I, H.Nonempty → I.card ≤ 2 * H.card →
        (∀ x ∈ H, ∀ y ∈ H, (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - y.val) →
        (∀ p ∈ H, ∀ x ∈ I, (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - p.val → x ∈ H) →
        ∃ p ∈ I, ∀ k, t ≤ k →
          (I.filter fun x => (2 ^ k : ℤ) ∣ (x.val : ℤ) - p.val).card ≤
            2 * (I.filter fun x => (2 ^ (k + 1) : ℤ) ∣ (x.val : ℤ) - p.val).card := by
      intro H hHI hHne hHcard hHc hHmem
      obtain ⟨p, hpH, hp⟩ := ih (t + 1) (by omega) H hHne hHc
      refine ⟨p, hHI hpH, fun k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with hkt | hkt
      · rw [← hkt]
        have e : (I.filter fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - p.val) = H := by
          ext x
          rw [Finset.mem_filter]
          constructor
          · rintro ⟨hx, hd⟩
            exact hHmem p hpH x hx hd
          · intro hx
            exact ⟨hHI hx, hHc x hx p hpH⟩
        rw [e]
        calc _ ≤ I.card := Finset.card_filter_le _ _
          _ ≤ 2 * H.card := hHcard
      · have e : ∀ j, t + 1 ≤ j → (I.filter fun x => (2 ^ j : ℤ) ∣ (x.val : ℤ) - p.val) =
            (H.filter fun x => (2 ^ j : ℤ) ∣ (x.val : ℤ) - p.val) := by
          intro j hj
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, hd⟩
            exact ⟨hHmem p hpH x hx (dvd_trans (pow_dvd_pow 2 hj) hd), hd⟩
          · rintro ⟨hx, hd⟩
            exact ⟨hHI hx, hd⟩
        rw [e k hkt, e (k + 1) (by omega)]
        exact hp k hkt
    rcases le_total (I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val)).card
        (I.filter (fun x => (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val)).card with hle | hle
    · refine key _ (Finset.filter_subset _ _) ⟨a, haI0⟩ (by omega) hI0c ?_
      intro p hp x hx hd
      refine Finset.mem_filter.2 ⟨hx, ?_⟩
      have := dvd_add hd (Finset.mem_filter.1 hp).2
      rwa [sub_add_sub_cancel] at this
    · have hpos := Finset.card_pos.2 ⟨a, haI0⟩
      have hI1ne : (I.filter (fun x => ¬ (2 ^ (t + 1) : ℤ) ∣ (x.val : ℤ) - a.val)).Nonempty := by
        rw [← Finset.card_pos]
        omega
      refine key _ (Finset.filter_subset _ _) hI1ne (by omega) hI1c ?_
      intro p hp x hx hd
      refine Finset.mem_filter.2 ⟨hx, fun hxa => ?_⟩
      apply (Finset.mem_filter.1 hp).2
      have := dvd_sub hxa hd
      rwa [sub_sub_sub_cancel_left] at this

/-! ### Lemma 4.1 and a sumset bound -/

/-- **Lemma 4.1** (`ronda-1/3`).  If `D = {w1, w2, w3, w4}` (residues `≡ 1 (mod 8)`) is
dissociated and `D ∪ {b}` (`b ≡ 5 (mod 8)`) is not, then `b` is minus the sum of three
elements of `D`. -/
theorem rel_of_not_dissociated_four {N : ℕ} {w1 w2 w3 w4 b : ZMod (2 ^ N)}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4) (h23 : w2 ≠ w3) (h24 : w2 ≠ w4)
    (h34 : w3 ≠ w4) (h1 : w1.val % 8 = 1) (h2 : w2.val % 8 = 1) (h3 : w3.val % 8 = 1)
    (h4 : w4.val % 8 = 1) (hb : b.val % 8 = 5)
    (hW : AddDissociated (({w1, w2, w3, w4} : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N))))
    (hnd : ¬ AddDissociated
      ((insert b {w1, w2, w3, w4} : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N)))) :
    b + (w2 + w3 + w4) = 0 ∨ b + (w1 + w3 + w4) = 0 ∨ b + (w1 + w2 + w4) = 0 ∨
      b + (w1 + w2 + w3) = 0 := by
  have hN : 3 ≤ N := by
    by_contra hN
    have h4' : 2 ^ N ≤ 4 := by
      calc 2 ^ N ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 := by norm_num
    have := ZMod.val_lt b
    omega
  have h8 : (8 : ℤ) ∣ 2 ^ N := by
    obtain ⟨k, hk⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
    rw [hk]
    exact ⟨2 ^ k, by ring⟩
  have hbW : b ∉ ({w1, w2, w3, w4} : Finset (ZMod (2 ^ N))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;> rw [h] at hb <;> omega
  have key : ∀ (x y z : ZMod (2 ^ N)) (e : ℤ), (e = -1 ∨ e = 1) →
      (2 ^ N : ℤ) ∣ e * ((b.val : ℤ) + (x.val + y.val + z.val)) → b + (x + y + z) = 0 := by
    intro x y z e he hrel
    have hrel' : (2 ^ N : ℤ) ∣ (b.val : ℤ) + (x.val + y.val + z.val) := by
      rcases he with he | he
      · rw [he, neg_one_mul, dvd_neg] at hrel
        exact hrel
      · rw [he, one_mul] at hrel
        exact hrel
    have e' : (b + (x + y + z) : ZMod (2 ^ N)) =
        (((b.val : ℤ) + (x.val + y.val + z.val) : ℤ) : ZMod (2 ^ N)) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [e', ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hrel'
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨n1, n2, n3, n4⟩ := hcon
  apply hnd
  rw [addDissociated_zmod_iff] at hW ⊢
  intro c hc hd
  have hd' := hd
  rw [Finset.sum_insert hbW] at hd'
  have hd'' := hd'
  rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_pair h34] at hd''
  have hcb := hc b (Finset.mem_insert_self _ _)
  have hc1 := hc w1 (by simp)
  have hc2 := hc w2 (by simp)
  have hc3 := hc w3 (by simp)
  have hc4 := hc w4 (by simp)
  have eb : (b.val : ℤ) = 8 * ((b.val : ℤ) / 8) + 5 := by omega
  have e1 : (w1.val : ℤ) = 8 * ((w1.val : ℤ) / 8) + 1 := by omega
  have e2 : (w2.val : ℤ) = 8 * ((w2.val : ℤ) / 8) + 1 := by omega
  have e3 : (w3.val : ℤ) = 8 * ((w3.val : ℤ) / 8) + 1 := by omega
  have e4 : (w4.val : ℤ) = 8 * ((w4.val : ℤ) / 8) + 1 := by omega
  have h8c : (8 : ℤ) ∣ 5 * c b + c w1 + c w2 + c w3 + c w4 := by
    have e : 5 * c b + c w1 + c w2 + c w3 + c w4 =
        (c b * (b.val : ℤ) + (c w1 * (w1.val : ℤ) + (c w2 * (w2.val : ℤ) +
          (c w3 * (w3.val : ℤ) + c w4 * (w4.val : ℤ))))) -
        8 * (c b * ((b.val : ℤ) / 8) + c w1 * ((w1.val : ℤ) / 8) + c w2 * ((w2.val : ℤ) / 8) +
          c w3 * ((w3.val : ℤ) / 8) + c w4 * ((w4.val : ℤ) / 8)) := by
      linear_combination (-(c b)) * eb + (-(c w1)) * e1 + (-(c w2)) * e2 + (-(c w3)) * e3 +
        (-(c w4)) * e4
    rw [e]
    exact dvd_sub (dvd_trans h8 hd'') (dvd_mul_right 8 _)
  have hcase : c b = 0 ∨ (c w1 = 0 ∧ c w2 = c b ∧ c w3 = c b ∧ c w4 = c b) ∨
      (c w1 = c b ∧ c w2 = 0 ∧ c w3 = c b ∧ c w4 = c b) ∨
      (c w1 = c b ∧ c w2 = c b ∧ c w3 = 0 ∧ c w4 = c b) ∨
      (c w1 = c b ∧ c w2 = c b ∧ c w3 = c b ∧ c w4 = 0) := by
    rcases hcb with f | f | f
    · right
      rcases hc1 with f1 | f1 | f1 <;> rcases hc2 with f2 | f2 | f2 <;>
        rcases hc3 with f3 | f3 | f3 <;> rcases hc4 with f4 | f4 | f4 <;>
        rw [f, f1, f2, f3, f4] at h8c ⊢ <;> omega
    · left
      exact f
    · right
      rcases hc1 with f1 | f1 | f1 <;> rcases hc2 with f2 | f2 | f2 <;>
        rcases hc3 with f3 | f3 | f3 <;> rcases hc4 with f4 | f4 | f4 <;>
        rw [f, f1, f2, f3, f4] at h8c ⊢ <;> omega
  rcases hcase with h0 | ⟨f1, f2, f3, f4⟩ | ⟨f1, f2, f3, f4⟩ | ⟨f1, f2, f3, f4⟩ |
      ⟨f1, f2, f3, f4⟩
  · rw [h0, zero_mul, zero_add] at hd'
    have hz := hW c (fun x hx => hc x (Finset.mem_insert_of_mem hx)) hd'
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]; exact h0
    · exact hz x h
  all_goals
    by_cases h0 : c b = 0
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h | h <;> rw [h] <;> omega
    exfalso
    rw [f1, f2, f3, f4] at hd''
  · exact n1 (key w2 w3 w4 (c b) (by omega) (by convert hd'' using 1; ring))
  · exact n2 (key w1 w3 w4 (c b) (by omega) (by convert hd'' using 1; ring))
  · exact n3 (key w1 w2 w4 (c b) (by omega) (by convert hd'' using 1; ring))
  · exact n4 (key w1 w2 w3 (c b) (by omega) (by convert hd'' using 1; ring))

/-- `3` is a unit modulo `2 ^ N`. -/
theorem isUnit_three (N : ℕ) : IsUnit (3 : ZMod (2 ^ N)) := by
  have h : Nat.Coprime 3 (2 ^ N) := Nat.Coprime.pow_right N (by decide)
  have := (ZMod.unitOfCoprime 3 h).isUnit
  rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this

/-- **Sumset bound.**  In `ZMod (2 ^ N)`, if all differences `x - k` (`x ∈ X`, `k ∈ K`) lie in
a set with at most 3 elements, then `|X| + |K| ≤ 4`.  (Otherwise one of `X`, `K` has 3 elements
and two translates of it coincide; summing, `3 δ = 0` with `δ ≠ 0`.) -/
theorem card_add_card_le_four {N : ℕ} (X K P : Finset (ZMod (2 ^ N))) (hP : P.card ≤ 3)
    (hX : X.Nonempty) (hK : K.Nonempty) (h : ∀ x ∈ X, ∀ k ∈ K, x - k ∈ P) :
    X.card + K.card ≤ 4 := by
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨k0, hk0⟩ := hK
  have hXP : ∀ k ∈ K, X.image (fun x => x - k) ⊆ P := by
    intro k hk y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
    rw [← hxy]
    exact h x hx k hk
  have hKP : ∀ x ∈ X, K.image (fun k => x - k) ⊆ P := by
    intro x hx y hy
    obtain ⟨k, hk, hky⟩ := Finset.mem_image.1 hy
    rw [← hky]
    exact h x hx k hk
  have hXinj : ∀ k : ZMod (2 ^ N), Set.InjOn (fun x => x - k) (X : Set (ZMod (2 ^ N))) := by
    intro k a _ b _ hab
    exact sub_left_inj.1 hab
  have hKinj : ∀ x : ZMod (2 ^ N), Set.InjOn (fun k => x - k) (K : Set (ZMod (2 ^ N))) := by
    intro x a _ b _ hab
    exact sub_right_inj.1 hab
  have hXc : ∀ k, (X.image (fun x => x - k)).card = X.card := fun k =>
    Finset.card_image_of_injOn (hXinj k)
  have hKc : ∀ x, (K.image (fun k => x - k)).card = K.card := fun x =>
    Finset.card_image_of_injOn (hKinj x)
  have hX3 : X.card ≤ 3 := by
    have := Finset.card_le_card (hXP k0 hk0)
    rw [hXc] at this
    omega
  have hK3 : K.card ≤ 3 := by
    have := Finset.card_le_card (hKP x0 hx0)
    rw [hKc] at this
    omega
  by_contra hcon
  rcases (show K.card = 3 ∨ X.card = 3 by omega) with hK3' | hX3'
  · obtain ⟨x1, hx1, hx01⟩ : ∃ x1 ∈ X, x1 ≠ x0 := by
      by_contra hne
      simp only [not_exists, not_and, ne_eq, not_not] at hne
      have : X.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => (hne a ha).trans (hne b hb).symm
      omega
    have hs : ∀ x ∈ X, ∑ k ∈ K, (x - k) = ∑ y ∈ P, y := by
      intro x hx
      have hE : K.image (fun k => x - k) = P :=
        Finset.eq_of_subset_of_card_le (hKP x hx) (by rw [hKc]; omega)
      rw [← hE, Finset.sum_image (hKinj x)]
    have h0 := hs x0 hx0
    have h1 := hs x1 hx1
    rw [Finset.sum_sub_distrib, Finset.sum_const, hK3', nsmul_eq_mul] at h0 h1
    apply hx01
    apply (isUnit_three N).mul_left_cancel
    have h01 := h0.trans h1.symm
    linear_combination -h01
  · obtain ⟨k1, hk1, hk01⟩ : ∃ k1 ∈ K, k1 ≠ k0 := by
      by_contra hne
      simp only [not_exists, not_and, ne_eq, not_not] at hne
      have : K.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => (hne a ha).trans (hne b hb).symm
      omega
    have hs : ∀ k ∈ K, ∑ x ∈ X, (x - k) = ∑ y ∈ P, y := by
      intro k hk
      have hE : X.image (fun x => x - k) = P :=
        Finset.eq_of_subset_of_card_le (hXP k hk) (by rw [hXc]; omega)
      rw [← hE, Finset.sum_image (hXinj k)]
    have h0 := hs k0 hk0
    have h1 := hs k1 hk1
    rw [Finset.sum_sub_distrib, Finset.sum_const, hX3', nsmul_eq_mul] at h0 h1
    apply hk01
    apply (isUnit_three N).mul_left_cancel
    have h01 := h0.trans h1.symm
    linear_combination h01

/-! ### `AB(4,N)` -/

/-- `AB(4,N)` for every `N` (`ronda-1/3`, Theorem C). -/
theorem AB_four (N : ℕ) : AB 4 N := by
  classical
  intro A hA hdis hcard
  norm_num at hcard
  show A.card + (allowed 4 N A).card ≤ 8
  have hN : 3 ≤ N := by
    by_contra hN
    have h1 : A.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := ZMod.val_lt x
      have hy' := ZMod.val_lt y
      have h4 : 2 ^ N ≤ 4 := by
        calc 2 ^ N ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 := by norm_num
      have := hA x hx
      have := hA y hy
      exact ZMod.val_injective _ (by omega)
    omega
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hcong8 : ∀ x ∈ A, ∀ y ∈ A, (2 ^ 3 : ℤ) ∣ (x.val : ℤ) - y.val := by
    intro x hx y hy
    have := hA x hx
    have := hA y hy
    rw [show (2 : ℤ) ^ 3 = 8 by norm_num]
    omega
  obtain ⟨p, hpA, hheavy⟩ := heavy_point N (N - 3) 3 (by omega) A hne hcong8
  have hlv3 : ∀ x ∈ A, x ≠ p → 3 ≤ lvl p x := fun x hx hxp =>
    (dvd_iff_le_lvl hxp 3).1 (hcong8 x hx p hpA)
  have hdisP : ∀ Y ⊆ A, PIndep N p Y → Y.card ≤ 7 → AddDissociated (Y : Set (ZMod (2 ^ N))) :=
    fun Y hYA hY hc => dissociated_of_pindep hN hY (fun x hx => hA x (hYA hx)) hc
  -- the deepest level `c`, at a single point `q`
  have hR0 : (A.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hpA]
    omega
  obtain ⟨q, hqR0, hqmax⟩ := Finset.exists_max_image (A.erase p) (lvl p) hR0
  have hqp : q ≠ p := Finset.ne_of_mem_erase hqR0
  have hqA : q ∈ A := Finset.mem_of_mem_erase hqR0
  have hlec : ∀ x ∈ A, x ≠ p → lvl p x ≤ lvl p q := fun x hx hxp =>
    hqmax x (Finset.mem_erase.2 ⟨hxp, hx⟩)
  have hc3 : 3 ≤ lvl p q := hlv3 q hqA hqp
  have hSc1 : (A.filter fun x => (2 ^ (lvl p q + 1) : ℤ) ∣ (x.val : ℤ) - p.val).card ≤ 1 := by
    have hsub : (A.filter fun x => (2 ^ (lvl p q + 1) : ℤ) ∣ (x.val : ℤ) - p.val) ⊆ {p} := by
      intro x hx
      rw [mem_filter_dvd_iff] at hx
      rw [Finset.mem_singleton]
      by_contra hxp
      rcases hx.2 with h | h
      · exact hxp h
      · have := hlec x hx.1 hxp
        omega
    calc _ ≤ ({p} : Finset (ZMod (2 ^ N))).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton p
  have hltc : ∀ x ∈ A, x ≠ p → x ≠ q → lvl p x < lvl p q := by
    intro x hx hxp hxq
    by_contra hcon
    have hsub : ({p, q, x} : Finset (ZMod (2 ^ N))) ⊆
        A.filter fun x => (2 ^ (lvl p q) : ℤ) ∣ (x.val : ℤ) - p.val := by
      intro w hw
      rw [mem_filter_dvd_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · exact ⟨by rw [h]; exact hpA, Or.inl h⟩
      · rw [h]
        exact ⟨hqA, Or.inr le_rfl⟩
      · rw [h]
        exact ⟨hx, Or.inr (by omega)⟩
    have e1 : p ∉ ({q, x} : Finset (ZMod (2 ^ N))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hqp, Ne.symm hxp⟩
    have c1 := Finset.card_insert_of_notMem e1
    have c2 := Finset.card_pair (Ne.symm hxq)
    have c3 := Finset.card_le_card hsub
    have c4 := hheavy (lvl p q) hc3
    omega
  -- the next level `b`, with class `K2` (at most two points)
  have hmemR1 : ∀ x, x ∈ (A.erase p).erase q ↔ x ∈ A ∧ x ≠ p ∧ x ≠ q := by
    intro x
    simp only [Finset.mem_erase]
    tauto
  have hR1 : ((A.erase p).erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hqR0, Finset.card_erase_of_mem hpA]
    omega
  obtain ⟨y0, hy0R1, hy0max⟩ := Finset.exists_max_image ((A.erase p).erase q) (lvl p) hR1
  obtain ⟨hy0A, hy0p, hy0q⟩ := (hmemR1 y0).1 hy0R1
  have hbc : lvl p y0 < lvl p q := hltc y0 hy0A hy0p hy0q
  have hb3 : 3 ≤ lvl p y0 := hlv3 y0 hy0A hy0p
  obtain ⟨K2, hK2⟩ : ∃ K2 : Finset (ZMod (2 ^ N)),
      K2 = ((A.erase p).erase q).filter (fun x => lvl p x = lvl p y0) := ⟨_, rfl⟩
  have hmemK2 : ∀ x, x ∈ K2 ↔ x ∈ A ∧ x ≠ p ∧ x ≠ q ∧ lvl p x = lvl p y0 := by
    intro x
    rw [hK2, Finset.mem_filter, hmemR1]
    tauto
  have hy0K2 : y0 ∈ K2 := (hmemK2 y0).2 ⟨hy0A, hy0p, hy0q, rfl⟩
  have hSb1 : (A.filter fun x => (2 ^ (lvl p y0 + 1) : ℤ) ∣ (x.val : ℤ) - p.val).card ≤ 2 := by
    have hsub : (A.filter fun x => (2 ^ (lvl p y0 + 1) : ℤ) ∣ (x.val : ℤ) - p.val) ⊆ {p, q} := by
      intro x hx
      rw [mem_filter_dvd_iff] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hcon
      simp only [not_or] at hcon
      rcases hx.2 with h | h
      · exact hcon.1 h
      · have := hy0max x ((hmemR1 x).2 ⟨hx.1, hcon.1, hcon.2⟩)
        omega
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_le_two (a := p) (b := q)
    omega
  have hK2le : K2.card ≤ 2 := by
    have hsub : insert p (insert q K2) ⊆
        A.filter fun x => (2 ^ (lvl p y0) : ℤ) ∣ (x.val : ℤ) - p.val := by
      intro x hx
      rw [mem_filter_dvd_iff]
      rcases Finset.mem_insert.1 hx with h | hx
      · exact ⟨by rw [h]; exact hpA, Or.inl h⟩
      rcases Finset.mem_insert.1 hx with h | hx
      · rw [h]
        exact ⟨hqA, Or.inr (by omega)⟩
      · have := (hmemK2 x).1 hx
        exact ⟨this.1, Or.inr (by omega)⟩
    have e1 : q ∉ K2 := fun h => ((hmemK2 q).1 h).2.2.1 rfl
    have e2 : p ∉ insert q K2 := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hqp h.symm
      · exact ((hmemK2 p).1 h).2.1 rfl
    have c1 := Finset.card_insert_of_notMem e1
    have c2 := Finset.card_insert_of_notMem e2
    have c3 := Finset.card_le_card hsub
    have c4 := hheavy (lvl p y0) hb3
    omega
  -- the rest `R2`: one more level `a`, and no fourth level
  obtain ⟨R2, hR2⟩ : ∃ R2 : Finset (ZMod (2 ^ N)),
      R2 = ((A.erase p).erase q).filter (fun x => ¬ lvl p x = lvl p y0) := ⟨_, rfl⟩
  have hmemR2 : ∀ x, x ∈ R2 ↔ x ∈ A ∧ x ≠ p ∧ x ≠ q ∧ ¬ lvl p x = lvl p y0 := by
    intro x
    rw [hR2, Finset.mem_filter, hmemR1]
    tauto
  have hAsub : A ⊆ insert p (insert q (K2 ∪ R2)) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union, hmemK2, hmemR2]
    by_cases hxp : x = p
    · exact Or.inl hxp
    by_cases hxq : x = q
    · exact Or.inr (Or.inl hxq)
    by_cases hxb : lvl p x = lvl p y0
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hxp, hxq, hxb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, hxp, hxq, hxb⟩))
  have hAle1 : A.card ≤ K2.card + R2.card + 2 := by
    have c1 := Finset.card_le_card hAsub
    have c2 := Finset.card_insert_le p (insert q (K2 ∪ R2))
    have c3 := Finset.card_insert_le q (K2 ∪ R2)
    have c4 := Finset.card_union_le K2 R2
    omega
  have hR2ne : R2.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨z0, hz0R2, hz0max⟩ := Finset.exists_max_image R2 (lvl p) hR2ne
  obtain ⟨hz0A, hz0p, hz0q, hz0b⟩ := (hmemR2 z0).1 hz0R2
  have hab : lvl p z0 < lvl p y0 := by
    have := hy0max z0 ((hmemR1 z0).2 ⟨hz0A, hz0p, hz0q⟩)
    omega
  have ha3 : 3 ≤ lvl p z0 := hlv3 z0 hz0A hz0p
  have hR2a : ∀ x ∈ R2, lvl p x = lvl p z0 := by
    intro x hx
    obtain ⟨hxA, hxp, hxq, hxb⟩ := (hmemR2 x).1 hx
    have hle := hz0max x hx
    by_contra hne'
    have hlt : lvl p x < lvl p z0 := lt_of_le_of_ne hle hne'
    have hP := pindep_chain4 hxp hz0p hy0p hqp hlt hab hbc
    have hc5 := card_chain4 hxp hz0p hy0p hqp hlt hab hbc
    have hsub : ({x, z0, y0, q, p} : Finset (ZMod (2 ^ N))) ⊆ A := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h | h <;> rw [h] <;> assumption
    have := hdis _ hsub (hdisP _ hsub hP (by omega))
    omega
  have hSa1 : (A.filter fun x => (2 ^ (lvl p z0 + 1) : ℤ) ∣ (x.val : ℤ) - p.val).card ≤
      K2.card + 2 := by
    have hsub : (A.filter fun x => (2 ^ (lvl p z0 + 1) : ℤ) ∣ (x.val : ℤ) - p.val) ⊆
        insert p (insert q K2) := by
      intro x hx
      rw [mem_filter_dvd_iff] at hx
      rw [Finset.mem_insert, Finset.mem_insert, hmemK2]
      by_cases hxp : x = p
      · exact Or.inl hxp
      by_cases hxq : x = q
      · exact Or.inr (Or.inl hxq)
      refine Or.inr (Or.inr ⟨hx.1, hxp, hxq, ?_⟩)
      by_contra hxb
      have := hR2a x ((hmemR2 x).2 ⟨hx.1, hxp, hxq, hxb⟩)
      rcases hx.2 with h | h
      · exact hxp h
      · omega
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_insert_le p (insert q K2)
    have c3 := Finset.card_insert_le q K2
    omega
  have hASa : A ⊆ A.filter fun x => (2 ^ (lvl p z0) : ℤ) ∣ (x.val : ℤ) - p.val := by
    intro x hx
    rw [mem_filter_dvd_iff]
    refine ⟨hx, ?_⟩
    by_cases hxp : x = p
    · exact Or.inl hxp
    right
    by_cases hxq : x = q
    · rw [hxq]
      omega
    by_cases hxb : lvl p x = lvl p y0
    · omega
    · exact le_of_eq (hR2a x ((hmemR2 x).2 ⟨hx, hxp, hxq, hxb⟩)).symm
  have hAle2 : A.card ≤ 2 * (K2.card + 2) := by
    have c1 := Finset.card_le_card hASa
    have c2 := hheavy (lvl p z0) ha3
    omega
  -- transversals `{z, y, q, p}` are dissociated 4-subsets, so Lemma 4.1 applies
  have htrans : ∀ b' ∈ allowed 4 N A, ∀ z ∈ R2, ∀ y ∈ K2,
      b' + (y + q + p) = 0 ∨ b' + (z + q + p) = 0 ∨ b' + (z + y + p) = 0 ∨
        b' + (z + y + q) = 0 := by
    intro b' hb' z hz y hy
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
    obtain ⟨hzA, hzp, hzq, hzb⟩ := (hmemR2 z).1 hz
    obtain ⟨hyA, hyp, hyq, hyb⟩ := (hmemK2 y).1 hy
    have hza := hR2a z hz
    have hzy' : lvl p z < lvl p y := by omega
    have hyq' : lvl p y < lvl p q := by omega
    have hD := pindep_chain3 hzp hyp hqp hzy' hyq'
    have hc4 := card_chain3 hzp hyp hqp hzy' hyq'
    have hDA : ({z, y, q, p} : Finset (ZMod (2 ^ N))) ⊆ A := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h <;> rw [h] <;> assumption
    have hDd := hdisP _ hDA hD (by omega)
    exact rel_of_not_dissociated_four (ne_of_lvl_ne (p := p) (by omega)) (ne_of_lvl_ne (p := p) (by omega)) hzp
      (ne_of_lvl_ne (p := p) (by omega)) hyp hqp (hA z hzA) (hA y hyA) (hA q hqA) (hA p hpA) hb'.1 hDd
      (hb'.2 _ hDA hc4)
  -- divisibility by `2 ^ (a + 1)` separates the class of `a` from the others
  have haN : lvl p z0 + 1 ≤ N := by
    have := lvl_lt hqp
    omega
  have hDz : ∀ z ∈ R2, ¬ (2 : ZMod (2 ^ N)) ^ (lvl p z0 + 1) ∣ z - p := by
    intro z hz h
    obtain ⟨-, hzp, -, -⟩ := (hmemR2 z).1 hz
    have h1 := (dvd_iff_le_lvl hzp _).1 ((zmod_dvd_iff haN z p).1 h)
    have h2 := hR2a z hz
    omega
  have hDy : ∀ y ∈ K2, (2 : ZMod (2 ^ N)) ^ (lvl p z0 + 1) ∣ y - p := by
    intro y hy
    obtain ⟨-, hyp, -, hyb⟩ := (hmemK2 y).1 hy
    exact (zmod_dvd_iff haN y p).2 ((dvd_iff_le_lvl hyp _).2 (by omega))
  have hDq : (2 : ZMod (2 ^ N)) ^ (lvl p z0 + 1) ∣ q - p :=
    (zmod_dvd_iff haN q p).2 ((dvd_iff_le_lvl hqp _).2 (by omega))
  -- the count
  obtain ⟨G, hG⟩ : ∃ G : Finset (ZMod (2 ^ N)),
      G = (allowed 4 N A).image (fun b' => -b' - 3 * p) := ⟨_, rfl⟩
  have hGcard : G.card = (allowed 4 N A).card := by
    rw [hG]
    apply Finset.card_image_of_injective
    intro u v huv
    have huv' : -u - 3 * p = -v - 3 * p := huv
    linear_combination -huv'
  have hmemG : ∀ γ ∈ G, ∃ b' ∈ allowed 4 N A, γ = -b' - 3 * p := by
    intro γ hγ
    rw [hG] at hγ
    obtain ⟨b', hb', hγ'⟩ := Finset.mem_image.1 hγ
    exact ⟨b', hb', hγ'.symm⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset (ZMod (2 ^ N)),
      X = G.filter (fun γ => γ ≠ (y0 - p) + (q - p)) := ⟨_, rfl⟩
  obtain ⟨Kz, hKz⟩ : ∃ Kz : Finset (ZMod (2 ^ N)), Kz = R2.image (fun z => z - p) := ⟨_, rfl⟩
  have hKzcard : Kz.card = R2.card := by
    rw [hKz]
    apply Finset.card_image_of_injective
    intro u v huv
    have huv' : u - p = v - p := huv
    exact sub_left_inj.1 huv'
  have hKzne : Kz.Nonempty := by
    rw [hKz]
    exact hR2ne.image _
  have hclaimA : ∀ γ ∈ X, ∀ k ∈ Kz,
      γ - k ∈ ({(y0 - p) + (q - p), q - p, y0 - p} : Finset (ZMod (2 ^ N))) := by
    intro γ hγ k hk
    rw [hX, Finset.mem_filter] at hγ
    obtain ⟨hγG, hγne⟩ := hγ
    obtain ⟨b', hb', rfl⟩ := hmemG γ hγG
    rw [hKz] at hk
    obtain ⟨z, hz, hzk⟩ := Finset.mem_image.1 hk
    have hzk' : z - p = k := hzk
    rw [← hzk']
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases htrans b' hb' z hz y0 hy0K2 with h | h | h | h
    · exact (hγne (by linear_combination -h)).elim
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (by linear_combination -h))
    · exact Or.inl (by linear_combination -h)
  have hclaimB : 2 ≤ K2.card → (y0 - p) + (q - p) ∉ G := by
    intro hK2two hmem
    obtain ⟨b', hb', hbeq⟩ := hmemG _ hmem
    obtain ⟨y1, hy1, hy10⟩ : ∃ y1 ∈ K2, y1 ≠ y0 := by
      by_contra hcon
      simp only [not_exists, not_and, ne_eq, not_not] at hcon
      have : K2.card ≤ 1 :=
        Finset.card_le_one.2 fun u hu v hv => (hcon u hu).trans (hcon v hv).symm
      omega
    have hnz := hDz z0 hz0R2
    have hy0D := hDy y0 hy0K2
    have hy1D := hDy y1 hy1
    rcases htrans b' hb' z0 hz0R2 y1 hy1 with h | h | h | h
    · exact hy10 (by linear_combination h - hbeq)
    · apply hnz
      have e : z0 - p = y0 - p := by linear_combination h - hbeq
      rw [e]
      exact hy0D
    · apply hnz
      have e : z0 - p = (y0 - p) + (q - p) - (y1 - p) := by linear_combination h - hbeq
      rw [e]
      exact dvd_sub (dvd_add hy0D hDq) hy1D
    · apply hnz
      have e : z0 - p = (y0 - p) - (y1 - p) := by linear_combination h - hbeq
      rw [e]
      exact dvd_sub hy0D hy1D
  have hGX : G ⊆ insert ((y0 - p) + (q - p)) X := by
    intro γ hγ
    by_cases h : γ = (y0 - p) + (q - p)
    · rw [h]
      exact Finset.mem_insert_self _ _
    · rw [hX]
      exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hγ, h⟩)
  have hGle : G.card ≤ X.card + 1 :=
    (Finset.card_le_card hGX).trans (Finset.card_insert_le _ _)
  have hGle2 : 2 ≤ K2.card → G.card ≤ X.card := by
    intro h2
    apply Finset.card_le_card
    intro γ hγ
    rw [hX]
    refine Finset.mem_filter.2 ⟨hγ, ?_⟩
    intro hγe
    rw [hγe] at hγ
    exact hclaimB h2 hγ
  have hXle : X.Nonempty → X.card + R2.card ≤ 4 := by
    intro hXne
    have := card_add_card_le_four X Kz _ Finset.card_le_three hXne hKzne hclaimA
    omega
  have hK2pos : 1 ≤ K2.card := Finset.card_pos.2 ⟨y0, hy0K2⟩
  rcases X.eq_empty_or_nonempty with hX0 | hXne
  · rw [hX0, Finset.card_empty] at hGle hGle2
    rcases (show K2.card = 1 ∨ 2 ≤ K2.card by omega) with h1 | h2
    · omega
    · have := hGle2 h2
      omega
  · have := hXle hXne
    rcases (show K2.card = 1 ∨ 2 ≤ K2.card by omega) with h1 | h2
    · omega
    · have := hGle2 h2
      omega

/-- `COL(4,N)` for every `N` (Theorem C, through Theorem A). -/
theorem COL_four (N : ℕ) : COL 4 N := COL_of_AB 4 N (AB_four N)

/-- `erdos_963.parts.ii` for `1 ≤ n < 64`, structurally: `COL(1..4)` and the bridge (a re-proof
of `parts_ii_le_63` without case trees). -/
theorem parts_ii_lt_64_via_COL : ∀ n : ℕ, 1 ≤ n → n < 64 → Nat.log 2 n ≤ Erdos963.f n := by
  intro n hn h64
  refine parts_ii_le_of_COL 4 (fun d hd1 hd4 N => ?_) n hn (by norm_num; omega)
  obtain rfl | rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  · exact COL_one N
  · exact COL_two N
  · exact COL_three N
  · exact COL_four N

end Erdos963

#print axioms Erdos963.parts_ii_of_odd_bound
#print axioms Erdos963.parts_ii_le_of_odd_bound
#print axioms Erdos963.odd_bound_of_COL
#print axioms Erdos963.parts_ii_le_of_COL
#print axioms Erdos963.parts_ii_of_COL
#print axioms Erdos963.COL_one
#print axioms Erdos963.COL_two
#print axioms Erdos963.parts_ii_lt_16_via_COL
#print axioms Erdos963.tree_zmod
#print axioms Erdos963.card_le_of_affIndep
#print axioms Erdos963.dissociated_iota_iff
#print axioms Erdos963.one_class_bound
#print axioms Erdos963.COL_of_AB
#print axioms Erdos963.AB_three
#print axioms Erdos963.COL_three
#print axioms Erdos963.parts_ii_lt_32_of_COL
#print axioms Erdos963.heavy_point
#print axioms Erdos963.rel_of_not_dissociated_four
#print axioms Erdos963.card_add_card_le_four
#print axioms Erdos963.AB_four
#print axioms Erdos963.COL_four
#print axioms Erdos963.parts_ii_lt_64_via_COL
