import Mathlib

/-!
# Erdős #963: reduction of `erdos_963.parts.ii` to sets of positive reals

Self-contained file (imports only Mathlib).  The definition `Erdos963.f` and the lemmas `le_f`,
`f_le` are copied verbatim (proofs included) from
`FormalConjectures/ErdosProblems/963.lean` (Apache-2.0, The Formal Conjectures Authors), without
the FC-specific attributes.  Everything else is new.

Main results.
* `parts_ii_of_positive`: if every finite set `P` of positive reals whose dissociated subsets have
  at most `k` elements satisfies `P.card + 1 ≤ 2 ^ k`, then `erdos_963.parts.ii` holds.
* `parts_ii_of_positive_le`: the truncated version (hypothesis only for `k ≤ K`, conclusion for
  `1 ≤ n < 2 ^ (K + 2)`).
* `positive_of_parts_ii`: the converse, so the reduction loses nothing.
-/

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

/-- Converse of the reduction: `parts.ii` implies the bound for positive sets. -/
theorem positive_of_parts_ii (hpart : ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ f n) :
    ∀ k : ℕ, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k := by
  classical
  intro k P hpos hP
  by_contra hlt
  push_neg at hlt
  -- `A = P ∪ (-P)` has `2 |P| ≥ 2 ^ (k + 1)` elements and the same dissociated sizes as `P`
  set A := P ∪ P.image Neg.neg with hAdef
  have hdisj : Disjoint P (P.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
    have := hpos y hy
    have := hpos (-y) hx
    linarith
  have hnegc : (P.image Neg.neg).card = P.card :=
    Finset.card_image_of_injective _ neg_injective
  have hAc : A.card = 2 * P.card := by
    rw [hAdef, Finset.card_union_of_disjoint hdisj, hnegc]; ring
  have hfA : f A.card ≤ k := by
    refine f_le A rfl fun B hBA hBd => ?_
    have habs : ∀ x ∈ B, |x| = x ∨ |x| = -x := fun x _ => abs_choice x
    obtain ⟨hinj, hdis⟩ := addDissociated_image_of_sign hBd abs habs
    have hsub : B.image abs ⊆ P := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rcases Finset.mem_union.1 (hBA hx) with h | h
      · rw [abs_of_pos (hpos x h)]; exact h
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
        rw [abs_neg, abs_of_pos (hpos y hy)]; exact hy
    have := hP _ hsub hdis
    rwa [Finset.card_image_of_injOn hinj] at this
  have hlog : k + 1 ≤ Nat.log 2 A.card := by
    apply Nat.le_log_of_pow_le (by norm_num)
    rw [hAc, pow_succ]
    omega
  have := hpart A.card (by rw [hAc]; have := Nat.one_le_two_pow (n := k); omega)
  omega

/-- The reduction is an equivalence. -/
theorem parts_ii_iff_positive :
    (∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ f n) ↔
      ∀ k : ℕ, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
        (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k :=
  ⟨positive_of_parts_ii, parts_ii_of_positive⟩

end Erdos963

#print axioms Erdos963.parts_ii_of_positive
#print axioms Erdos963.parts_ii_of_positive_le
#print axioms Erdos963.parts_ii_iff_positive
