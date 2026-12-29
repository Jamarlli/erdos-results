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

/-!
# Erdős #963: the bridge from the cyclic odd layer `COL` to `erdos_963.parts.ii`

Self-contained file (imports only Mathlib modules; Lean files here cannot import each other).

`COL(d,N)`: every set `R` of residues `≡ 1 (mod 4)` in `ZMod (2 ^ N)` with no dissociated
`(d+1)`-subset has at most `2 ^ (d - 1)` elements.

Contents.
1. Copied verbatim from `SmallCases63.lean` (checked in round 1): the definition `Erdos963.f` and
   the lemmas `le_f`, `f_le` (themselves copied verbatim from
   `FormalConjectures/ErdosProblems/963.lean`, Apache-2.0, The Formal Conjectures Authors), the
   reduction of `parts.ii` to positive sets (`parts_ii_of_positive_le`, `parts_ii_of_positive`),
   the integer layer (integer realisation, integer model, divisor split
   `card_le_of_odd_and_lower`) and the odd-layer reduction `parts_ii_of_odd_bound`.  The case
   trees are left out; `positive_bound_zero` is re-proved without them.
2. New: a truncated odd-layer reduction, the coefficient form of dissociation in an abelian
   group and in `ZMod (2 ^ N)`, the bridge `odd_bound_of_COL`, the consequences
   `parts_ii_le_of_COL`, `parts_ii_of_COL`, and `COL_one`, `COL_two` (any two, resp. three,
   distinct residues `≡ 1 (mod 4)` are dissociated), hence `parts.ii` for `n < 16` through COL.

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

end Erdos963

#print axioms Erdos963.parts_ii_of_odd_bound
#print axioms Erdos963.parts_ii_le_of_odd_bound
#print axioms Erdos963.odd_bound_of_COL
#print axioms Erdos963.parts_ii_le_of_COL
#print axioms Erdos963.parts_ii_of_COL
#print axioms Erdos963.COL_one
#print axioms Erdos963.COL_two
#print axioms Erdos963.parts_ii_lt_16_via_COL
