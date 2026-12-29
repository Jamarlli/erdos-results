# Erdős #963 -- Lean layer (round 1, item 4)

All files are self-contained: each imports only Mathlib and is checked on its own with
`herramientas/lean1.sh <file> [seconds]` (Lean v4.33.1 with the Mathlib of formal-conjectures).
Lean files cannot import each other here (they are not built as modules), so later files
contain verbatim copies of earlier ones. No `sorry`, no `native_decide`; every file ends with
`#print axioms` for its main theorems, and every check below printed only
`[propext, Classical.choice, Quot.sound]`.

Provenance. The definition `Erdos963.f` and the lemmas `le_f`, `f_le` are copied verbatim
(proofs included, FC attributes and docstrings dropped) from
`formal-conjectures/FormalConjectures/ErdosProblems/963.lean` (Apache-2.0, The Formal
Conjectures Authors). Everything else is ours; no code from other Lean developments was used.

## Status

| File | Main theorems | Check (log in `insignia/ronda-1/4/data/`) |
|---|---|---|
| `Reduction.lean` | `parts_ii_of_positive`, `parts_ii_of_positive_le`, `positive_of_parts_ii`, `parts_ii_iff_positive` | OK, `log_Reduction_20261228-185551.txt` |
| `SmallCases.lean` | `positive_bound_le_3`, `parts_ii_le_31` (and the reduction) | OK, `log_SmallCases_20261228-192809.txt` |
| `SmallCases63.lean` | `odd_bound_4`, `bound_4`, `positive_bound_le_4`, **`parts_ii_le_63`**, `parts_ii_of_odd_bound` (and everything above, plus the integer layer) | OK, `log_SmallCases63_20261229-022809.txt` (556 s, peak 2.1 GB) |
| `IntLayer.lean` | `exists_int_realisation`, `exists_int_hom`, `exists_int_hom_closure`, `exists_int_model`, `card_le_of_odd_and_lower` | OK, `log_IntLayer_20261229-024628.txt` (38 s, peak 1.7 GB) |

Hashes of the checked files: `SmallCases63.lean` sha256 `9ded655dc786847e...`, `IntLayer.lean`
`2aba21d573d09fb7...` (full values in the logs). The log `log_IntLayer_20261228-232302.txt` is
of an older, different `IntLayer.lean` (kept in `data/old_unverified_2026-12-28/`): that check
was killed by the out-of-memory killer and proves nothing.

So `erdos_963.parts.ii` is proved in Lean for every `1 ≤ n ≤ 63`, in one file
(`SmallCases63.lean`), with the FC definition of `f`.

Imports. `Reduction.lean` and `SmallCases.lean` use `import Mathlib`. `SmallCases63.lean` and
`IntLayer.lean` import a list of 17 Mathlib modules instead (the list is at the top of each
file): with `import Mathlib` the check spent its time loading 6 GB of `.olean` files on a
machine with less free memory than that, and did not finish. The statements do not depend on
the import list; whether the proofs also go through under `import Mathlib` (a larger simp set)
has not been checked.

Notation (as in `insignia/ESTADO.md`): `M(k)` = largest size of a finite set of positive reals
with no dissociated `(k+1)`-subset; `F(k)` = the same for positive odd integers.

## Statements (verbatim)

### Reduction.lean (also in SmallCases.lean and SmallCases63.lean)

```lean
theorem parts_ii_of_positive (H : ∀ k : ℕ, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
    (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k) :
    ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ Erdos963.f n

theorem parts_ii_of_positive_le (K : ℕ)
    (H : ∀ k ≤ K, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k) :
    ∀ n : ℕ, 1 ≤ n → n < 2 ^ (K + 2) → Nat.log 2 n ≤ f n

theorem positive_of_parts_ii (hpart : ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ f n) :
    ∀ k : ℕ, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k

theorem parts_ii_iff_positive :
    (∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ f n) ↔
      ∀ k : ℕ, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
        (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k
```

### SmallCases.lean

```lean
theorem positive_bound_le_3 : ∀ k ≤ 3, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
    (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k

theorem parts_ii_le_31 : ∀ n : ℕ, 1 ≤ n → n ≤ 31 → Nat.log 2 n ≤ f n
```
(The case trees prove more: 2, 4, 7 positive reals already contain a dissociated subset with
2, 3, 4 elements, i.e. `M(1), M(2), M(3) <= 1, 3, 6`.)

### SmallCases63.lean (besides everything above and the integer layer below)

```lean
theorem odd_bound_4 (O : Finset ℤ) (hpos : ∀ y ∈ O, 0 < y) (hodd : ∀ y ∈ O, y % 2 = 1)
    (hO : ∀ C ⊆ O, AddDissociated (C : Set ℤ) → C.card ≤ 4) : O.card ≤ 8

theorem bound_4_of_bound_3
    (hb3 : ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ 3) → P.card + 1 ≤ 2 ^ 3) :
    ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ 4) → P.card + 1 ≤ 2 ^ 4

theorem bound_4 (P : Finset ℝ) (hpos : ∀ x ∈ P, 0 < x)
    (hP : ∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ 4) : P.card + 1 ≤ 2 ^ 4

theorem positive_bound_le_4 : ∀ k ≤ 4, ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
    (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card + 1 ≤ 2 ^ k

theorem parts_ii_le_63 : ∀ n : ℕ, 1 ≤ n → n ≤ 63 → Nat.log 2 n ≤ f n

theorem parts_ii_of_odd_bound
    (hF : ∀ k : ℕ, ∀ O : Finset ℤ, (∀ y ∈ O, 0 < y) → (∀ y ∈ O, y % 2 = 1) →
      (∀ C ⊆ O, AddDissociated (C : Set ℤ) → C.card ≤ k + 1) → O.card ≤ 2 ^ k) :
    ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ f n
```

### Integer layer (IntLayer.lean; all but `exists_int_hom_closure` also in SmallCases63.lean)

```lean
theorem exists_int_realisation (A : Finset ℝ) :
    ∃ g : ℝ → ℤ, ∀ c : ℝ → ℤ, (∀ x ∈ A, c x = -1 ∨ c x = 0 ∨ c x = 1) →
      ((∑ x ∈ A, (c x : ℝ) * x = 0) ↔ ∑ x ∈ A, c x * g x = 0)

theorem exists_int_hom (A : Finset ℝ) :
    ∃ φ : ℝ →+ ℚ, (∀ v ∈ AddSubgroup.closure (A : Set ℝ), ∃ n : ℤ, φ v = n) ∧
      ∀ c : ℝ → ℤ, (∀ x ∈ A, c x = -1 ∨ c x = 0 ∨ c x = 1) →
        ∑ x ∈ A, (c x : ℝ) * x ≠ 0 → φ (∑ x ∈ A, (c x : ℝ) * x) ≠ 0

theorem exists_int_hom_closure (A : Finset ℝ) :
    ∃ ψ : AddSubgroup.closure (A : Set ℝ) →+ ℤ,
      (∀ x y : AddSubgroup.closure (A : Set ℝ), (x : ℝ) ∈ A → (y : ℝ) ∈ A → ψ x = ψ y →
        x = y) ∧
      ∀ v : AddSubgroup.closure (A : Set ℝ), ∀ c : ℝ → ℤ,
        (∀ x ∈ A, c x = -1 ∨ c x = 0 ∨ c x = 1) → (v : ℝ) = ∑ x ∈ A, (c x : ℝ) * x →
        (v : ℝ) ≠ 0 → ψ v ≠ 0

theorem exists_int_model (P : Finset ℝ) (hpos : ∀ x ∈ P, 0 < x) (hne : P.Nonempty) :
    ∃ Q : Finset ℤ, Q.card = P.card ∧ (∀ y ∈ Q, 0 < y) ∧ (∃ y ∈ Q, y % 2 = 1) ∧
      ∀ C ⊆ Q, AddDissociated (C : Set ℤ) →
        ∃ B ⊆ P, B.card = C.card ∧ AddDissociated (B : Set ℝ)

theorem card_le_of_odd_and_lower (k a b : ℕ)
    (hodd : ∀ O : Finset ℤ, (∀ y ∈ O, 0 < y) → (∀ y ∈ O, y % 2 = 1) →
      (∀ C ⊆ O, AddDissociated (C : Set ℤ) → C.card ≤ k + 1) → O.card ≤ a)
    (hlow : ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k) → P.card ≤ b) :
    ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
      (∀ B ⊆ P, AddDissociated (B : Set ℝ) → B.card ≤ k + 1) → P.card ≤ a + b
```

## How the proofs go

* Reduction (R1 of ESTADO): for `|A| = n`, `l = Nat.log 2 n`, the set `P` of absolute values of
  the nonzero elements has `2|P| + 1 >= n`, so `|P| >= 2^(l-1)`; the bound for positive sets
  gives a dissociated `l`-subset of `P`; a preimage of each element gives one in `A` (sign
  changes keep dissociation: `addDissociated_image_of_sign`). Converse: `P ∪ -P`.
* Small cases `k <= 3`: sort the set (`Finset.orderEmbOfFin`); for `m = k + 1` sorted positive
  reals, "not dissociated" is equivalent to a disjunction of the order-viable relations (1, 6
  relations for m = 3, 4; lemma `rel_m`, a `3^m`-case split closed by `linarith`); then a case
  tree over the m-subsets of `N` sorted reals (`N = 2, 4, 7`), every leaf closed by `linarith`.
* Integer realisation (R2): a `ℚ`-linear functional `ψ : ℝ →ₗ[ℚ] ℚ` vanishing at no nonzero
  `{-1,0,1}`-combination of `A` exists (induction over the finite set of such combinations: if
  `g` works for `S` but `g w = 0`, take `g + t f` with `f w ≠ 0`, `f` a coordinate of a basis of
  `ℝ` over `ℚ`, and `t` outside a finite set of rationals); clear denominators.
  `exists_int_hom_closure` takes the integer values of `D ψ` on the subgroup generated by `A`.
* Integer model: realise, divide by the gcd of the values (`Finset.extract_gcd`) so that some
  value is odd, take absolute values (signs do not matter for dissociation).
* Divisor split (R3): in the integer model `Q`, the odd part `O` and the even part `E`;
  adjoining an odd element to a dissociated set of even integers keeps it dissociated
  (`addDissociated_insert_odd`), so `E` has no dissociated `(k+1)`-subset; `E` is cast back to
  the reals (`addDissociated_image_intCast`).
* `F(4) <= 8`: for 9 sorted positive odd integers, a relation inside a 5-subset has support 4
  (parity) and is one of 10 order-viable patterns (lemma `rel_5_odd`, 243 cases closed by
  `omega`); a case tree of 242 nodes over the 5-subsets of 9 sorted odd integers (12 lemmas),
  2069 leaves closed by `omega` because the relations so far contradict the order, and 11
  because they force an even element (`omega` with the hypotheses `x i % 2 = 1`).
* `M(4) <= F(4) + M(3) <= 8 + 7 = 15`, and `parts_ii_of_positive_le 4` gives `n <= 63`.
* Odd-layer reduction: `M(k+1) <= F(k+1) + M(k)` and `M(0) = 0` give `M(k) <= 2^k - 1` from
  `F(k+1) <= 2^k` for all `k`, then `parts_ii_of_positive`. So `parts.ii` follows from a
  statement about positive odd integers only (known values `F(1..5) = 1, 2, 4, 7, 14`).

## Generators

In `insignia/ronda-1/4/code/`: `gen_small.py` + `assemble_small.py` (SmallCases.lean);
`gen_odd.py` (odd case tree, exact rational LP and exact integer lattice test), `gen_k4.py`
(full text with `import Mathlib`), `splice_narrow.sh` (narrow imports and the integer layer of
`int_layer_hand2.lean`; this produced `SmallCases63.lean`), `make_intlayer.sh` (IntLayer.lean).
`gen_odd2.py`, `farkas.py`, `gen_k4b.py`: an alternative with explicit Farkas certificates at
the dead leaves (`linear_combination`), generated and certificate-checked in Python; the full
file was not checked by Lean. In the timing test T34 (`insignia/ronda-1/4/NOTES.md` section 6)
one sub-lemma in this style checked about 1.4 times faster than with `omega` (`clear` + `omega`:
1.5 times); no leaf style changes the order of magnitude.

## Check logs and axioms

Logs (`insignia/ronda-1/4/data/log_<file>_<timestamp>.txt`) record the sha256 of the checked
file and the full Lean output including `#print axioms`; the 2026-12-29 logs also record the
time Lean actually started (after the machine-wide lock and the memory wait), its wall time and
peak memory. `#print axioms` output of the checks:

```
-- log_SmallCases63_20261229-022809.txt
'Erdos963.parts_ii_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_iff_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.positive_bound_le_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_le_31' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.exists_int_realisation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.exists_int_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.card_le_of_odd_and_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.odd_bound_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.bound_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.positive_bound_le_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_le_63' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_of_odd_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-- log_IntLayer_20261229-024628.txt
'Erdos963.exists_int_realisation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.exists_int_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.exists_int_hom_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.exists_int_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.card_le_of_odd_and_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-- log_SmallCases_20261228-192809.txt
'Erdos963.parts_ii_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_iff_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.positive_bound_le_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_le_31' depends on axioms: [propext, Classical.choice, Quot.sound]
-- log_Reduction_20261228-185551.txt
'Erdos963.parts_ii_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_of_positive_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_iff_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What remains

* `n <= 127` (i.e. `M(5) <= 31`) in Lean: by `card_le_of_odd_and_lower` it needs `F(5) <= 16`
  for positive odd integers. Our exact odd trees for k = 5 have about 1e6 nodes (`problemas/963/NOTES.md` S3.3);
  at the measured cost (the 242-node k = 4 tree took most of a 9-minute check) a case tree is
  out of reach. A structural argument or a much shorter certificate is needed.
* The flagship: by `parts_ii_of_odd_bound`, a proof of `F(k+1) <= 2^k` for every `k` finishes
  `parts.ii` in Lean; the real-number layer, the integer model and the divisor split are done.
  Any other route that ends in "positive reals: `|P| <= 2^d(P) - 1`" finishes it through
  `parts_ii_of_positive`.
* Before any submission in the FC environment: re-check under `import Mathlib` (ESTADO Q7) and
  state the final theorem with the exact FC name and form.

---

# Round 2, item 4 -- the COL bridge, the valuation tree, Theorem A, `COL(d,N)` for `d ≤ 4`

Three new self-contained files (the files above are unchanged). Same rules: checked one at a
time with `herramientas/lean1.sh`, no `sorry`, no `native_decide`, every `#print axioms` prints
only `[propext, Classical.choice, Quot.sound]`. Worker notes, logs and the assembly script are
in `insignia/ronda-2/4/` (`NOTES.md`, `data/`, `code/`).

## Status (round 2, item 4)

| File | Main theorems | Check (log in `insignia/ronda-2/4/data/`) |
|---|---|---|
| `COLBridge.lean` (1183 lines) | `odd_bound_of_COL`, `parts_ii_le_of_COL`, `parts_ii_of_COL`, `COL_one`, `COL_two`, `parts_ii_lt_16_via_COL`, `parts_ii_le_of_odd_bound` | OK, `log_COLBridge_try2.txt` (18 s, peak 2.1 GB), sha256 `c8323cf46507a078f5cbcce70dbd6268c048136b5312f80a9fb8eae670e5ddcc` |
| `COLTree.lean` (1874 lines; contains the code of `COLBridge.lean` verbatim) | `tree_zmod`, `card_le_of_affIndep` (tree lemma), `dissociated_iota_iff` (Lemma 3.3), `one_class_bound`, `COL_of_AB` (Theorem A), `AB_three`, `COL_three`, `parts_ii_lt_32_of_COL` | OK, `log_COLTree_try2.txt` (24 s, peak 2.1 GB), sha256 `e7e43eed8ebfb75178728be5f05b39d1074ca79c7bcd223a20e99388ca778bd8` |
| `COL4.lean` (2736 lines; contains the code of `COLTree.lean` verbatim) | `heavy_point`, `rel_of_not_dissociated_four` (Lemma 4.1), `card_add_card_le_four`, `AB_four`, **`COL_four`**, **`parts_ii_lt_64_via_COL`** | OK, `log_COL4_try1.txt` (52 s, peak 2.3 GB), sha256 `92c4ec281a706e6a7b53ed687ae51f616811d176de435a68e7af16e2e1e06bd4` |

What is new. `parts.ii` now follows in Lean from `COL(d,N)` for all `d ≥ 1` and `N`
(`parts_ii_of_COL`), and for `n < 2^(K+2)` from `COL(1..K)` (`parts_ii_le_of_COL`). `COL(d,N)`
is proved for `d ≤ 4` and every `N` (`COL_four` is Theorem C of `insignia/ronda-1/3`, with a
reorganised count, see below). `parts_ii_lt_16_via_COL`, `parts_ii_lt_32_of_COL` and
`parts_ii_lt_64_via_COL` re-prove `parts.ii` for `n < 16`, `n < 32` and `n < 64` with no case
tree; this is not a new range (`parts_ii_le_63` above already covers `n ≤ 63`), but the proof of
`n < 64` checks in 52 s instead of 556 s and goes through the route that would give all `n`.

Provenance. The three files are assembled by `insignia/ronda-2/4/code/assemble.sh` from line
ranges of `SmallCases63.lean` (imports; `f`, `le_f`, `f_le`; the reduction, lines 37-278; the
integer layer and divisor split, lines 972-1184 and 1228-1489; `parts_ii_of_odd_bound`, lines
4505-4526; the script checks the sha256 of `SmallCases63.lean` first) plus the new parts in
`insignia/ronda-2/4/code/parts/`. No case tree is copied. Imports: the 17 modules of
`SmallCases63.lean` plus `Mathlib.Data.ZMod.Basic` (and, in `COL4.lean`,
`Mathlib.Data.Nat.Factorization.Basic`); not checked under `import Mathlib`.

## Definitions (verbatim)

```lean
def COL (d N : ℕ) : Prop := ∀ R : Finset (ZMod (2 ^ N)), (∀ x ∈ R, x.val % 4 = 1) → (∀ C ⊆ R, AddDissociated (C : Set (ZMod (2 ^ N))) → C.card ≤ d) → R.card ≤ 2 ^ (d - 1)

def PIndep (N : ℕ) (p : ZMod (2 ^ N)) (Y : Finset (ZMod (2 ^ N))) : Prop :=
  ∀ c : ZMod (2 ^ N) → ℤ, (∀ y ∈ Y, c y = -1 ∨ c y = 0 ∨ c y = 1) →
    (2 ^ N : ℤ) ∣ ∑ y ∈ Y, c y * ((y.val : ℤ) - p.val) → ∀ y ∈ Y, y ≠ p → c y = 0

def AffIndep (n : ℕ) (Y : Finset (ZMod (2 ^ n))) : Prop :=
  ∀ c : ZMod (2 ^ n) → ℤ, (∀ y ∈ Y, c y = -1 ∨ c y = 0 ∨ c y = 1) → ∑ y ∈ Y, c y = 0 →
    ∑ y ∈ Y, c y • y = 0 → ∀ y ∈ Y, c y = 0

def iota (n : ℕ) (y : ZMod (2 ^ n)) : ZMod (2 ^ (n + 3)) := ((1 + 8 * y.val : ℕ) : ZMod (2 ^ (n + 3)))

open Classical in
noncomputable def allowed (d N : ℕ) (A : Finset (ZMod (2 ^ N))) : Finset (ZMod (2 ^ N)) :=
  Finset.univ.filter fun b => b.val % 8 = 5 ∧
    ∀ W ⊆ A, W.card = d → ¬ AddDissociated ((insert b W : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N)))

def AB (d N : ℕ) : Prop :=
  ∀ A : Finset (ZMod (2 ^ N)), (∀ x ∈ A, x.val % 8 = 1) →
    (∀ C ⊆ A, AddDissociated (C : Set (ZMod (2 ^ N))) → C.card ≤ d) →
    2 ^ (d - 2) < A.card → A.card + (allowed d N A).card ≤ 2 ^ (d - 1)

-- COL4.lean only
noncomputable def lev (u : ℤ) : ℕ := u.natAbs.factorization 2

noncomputable def lvl {N : ℕ} (p x : ZMod (2 ^ N)) : ℕ := lev ((x.val : ℤ) - p.val)
```

`COL` is the definition given in the task, unchanged. `AffIndep` is "affinely dissociated"
(no nonzero `{-1,0,1}` relation with coefficient sum 0); `iota` identifies `ZMod (2^n)` with the
class `1 mod 8` of `ZMod (2^(n+3))`; `allowed` and `AB` are `ronda-1/3` §1. One difference:
`2^(d-2)` and `2^(d-1)` use truncated subtraction on `ℕ`, so for `d ≤ 1` the Lean `AB d N` is
not the notes' `AB(d,N)`; this does not matter, since `COL_of_AB` handles `d ≤ 1` without using
`AB` (via `COL_zero`, `COL_one`). `lvl p x` is the 2-adic valuation of `x - p` (on
representatives); only `dvd_iff_le_lvl` (`2^k ∣ x - p ↔ k ≤ lvl p x` for `x ≠ p`) is used.

## Statements (verbatim)

### COLBridge.lean (also in COLTree.lean)

```lean
theorem parts_ii_le_of_odd_bound (K : ℕ)
    (hF : ∀ k : ℕ, k + 1 ≤ K → ∀ O : Finset ℤ, (∀ y ∈ O, 0 < y) → (∀ y ∈ O, y % 2 = 1) →
      (∀ C ⊆ O, AddDissociated (C : Set ℤ) → C.card ≤ k + 1) → O.card ≤ 2 ^ k) :
    ∀ n : ℕ, 1 ≤ n → n < 2 ^ (K + 2) → Nat.log 2 n ≤ f n

theorem odd_bound_of_COL (d : ℕ) (hCOL : ∀ N, COL d N) (O : Finset ℤ)
    (hpos : ∀ y ∈ O, 0 < y) (hodd : ∀ y ∈ O, y % 2 = 1)
    (hO : ∀ C ⊆ O, AddDissociated (C : Set ℤ) → C.card ≤ d) : O.card ≤ 2 ^ (d - 1)

theorem parts_ii_le_of_COL (K : ℕ) : (∀ d, 1 ≤ d → d ≤ K → ∀ N, COL d N) → ∀ n : ℕ, 1 ≤ n → n < 2 ^ (K + 2) → Nat.log 2 n ≤ Erdos963.f n

theorem parts_ii_of_COL : (∀ d N, 1 ≤ d → COL d N) → ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ Erdos963.f n

theorem COL_one (N : ℕ) : COL 1 N

theorem COL_two (N : ℕ) : COL 2 N

theorem parts_ii_lt_16_via_COL : ∀ n : ℕ, 1 ≤ n → n < 16 → Nat.log 2 n ≤ Erdos963.f n
```

### COLTree.lean

```lean
theorem COL_zero (N : ℕ) : COL 0 N

theorem tree_zmod (N : ℕ) : ∀ m t : ℕ, t + m = N → ∀ I : Finset (ZMod (2 ^ N)), I.Nonempty →
    (∀ x ∈ I, ∀ y ∈ I, (2 ^ t : ℤ) ∣ (x.val : ℤ) - y.val) →
    ∃ p ∈ I, ∃ Y ⊆ I, p ∈ Y ∧ I.card ≤ 2 ^ (Y.card - 1) ∧ PIndep N p Y

theorem card_le_of_affIndep (n k : ℕ) (I : Finset (ZMod (2 ^ n)))
    (hI : ∀ Y ⊆ I, AffIndep n Y → Y.card ≤ k) : I.card ≤ 2 ^ (k - 1)

theorem dissociated_iota_iff (n : ℕ) (Y : Finset (ZMod (2 ^ n))) (hY : Y.card ≤ 7) :
    AddDissociated ((Y.image (iota n) : Finset (ZMod (2 ^ (n + 3)))) : Set (ZMod (2 ^ (n + 3)))) ↔ AffIndep n Y

theorem one_class_bound (N d : ℕ) (hd : d ≤ 6) (A : Finset (ZMod (2 ^ N)))
    (hA : ∀ x ∈ A, x.val % 8 = 1)
    (hdis : ∀ C ⊆ A, AddDissociated (C : Set (ZMod (2 ^ N))) → C.card ≤ d) :
    A.card ≤ 2 ^ (d - 1)

theorem COL_of_AB (d N : ℕ) (hAB : AB d N) : COL d N

theorem AB_three (N : ℕ) : AB 3 N

theorem COL_three (N : ℕ) : COL 3 N

theorem parts_ii_lt_32_of_COL : ∀ n : ℕ, 1 ≤ n → n < 32 → Nat.log 2 n ≤ Erdos963.f n
```

### COL4.lean (besides everything in COLTree.lean)

```lean
theorem heavy_point (N : ℕ) : ∀ m t : ℕ, t + m = N → ∀ I : Finset (ZMod (2 ^ N)), I.Nonempty →
    (∀ x ∈ I, ∀ y ∈ I, (2 ^ t : ℤ) ∣ (x.val : ℤ) - y.val) →
    ∃ p ∈ I, ∀ k, t ≤ k →
      (I.filter fun x => (2 ^ k : ℤ) ∣ (x.val : ℤ) - p.val).card ≤
        2 * (I.filter fun x => (2 ^ (k + 1) : ℤ) ∣ (x.val : ℤ) - p.val).card

theorem rel_of_not_dissociated_four {N : ℕ} {w1 w2 w3 w4 b : ZMod (2 ^ N)}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4) (h23 : w2 ≠ w3) (h24 : w2 ≠ w4)
    (h34 : w3 ≠ w4) (h1 : w1.val % 8 = 1) (h2 : w2.val % 8 = 1) (h3 : w3.val % 8 = 1)
    (h4 : w4.val % 8 = 1) (hb : b.val % 8 = 5)
    (hW : AddDissociated (({w1, w2, w3, w4} : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N))))
    (hnd : ¬ AddDissociated
      ((insert b {w1, w2, w3, w4} : Finset (ZMod (2 ^ N))) : Set (ZMod (2 ^ N)))) :
    b + (w2 + w3 + w4) = 0 ∨ b + (w1 + w3 + w4) = 0 ∨ b + (w1 + w2 + w4) = 0 ∨
      b + (w1 + w2 + w3) = 0

theorem card_add_card_le_four {N : ℕ} (X K P : Finset (ZMod (2 ^ N))) (hP : P.card ≤ 3)
    (hX : X.Nonempty) (hK : K.Nonempty) (h : ∀ x ∈ X, ∀ k ∈ K, x - k ∈ P) :
    X.card + K.card ≤ 4

theorem AB_four (N : ℕ) : AB 4 N

theorem COL_four (N : ℕ) : COL 4 N

theorem parts_ii_lt_64_via_COL : ∀ n : ℕ, 1 ≤ n → n < 64 → Nat.log 2 n ≤ Erdos963.f n
```

## How the proofs go (round 2, item 4)

* `odd_bound_of_COL`: given positive odd integers `O`, take `N = 2 Σ O + 2` and send `y` to
  `±y mod 2^N`, with the sign chosen so the image is `≡ 1 (mod 4)`. The map is injective and a
  `{-1,0,1}` relation mod `2^N` among images is an exact relation among the `±y` (all sums are
  smaller than `2^N`), so dissociated subsets correspond and `COL(d,N)` gives the bound. Then
  `parts_ii_le_of_odd_bound` (the divisor split of `SmallCases63.lean` cut at `K`) gives
  `parts_ii_le_of_COL`, and `K → ∞` gives `parts_ii_of_COL`.
* `COL_one`, `COL_two`: two distinct residues `≡ 1 (mod 4)` are dissociated, and so are three
  (`addDissociated_three`, a check of the coefficient patterns mod 4).
* `tree_zmod` is the valuation tree: induction on the number of remaining levels; split `I` by
  the next binary digit, keep the larger half by induction, add one point of the other half
  (`pindep_insert`). `card_le_of_affIndep` (the tree lemma: `|I| ≤ 2^(k-1)` if every affinely
  dissociated subset has at most `k` elements) follows with `pindep_zero_sum`.
* `dissociated_iota_iff` (Lemma 3.3): for at most 7 elements, a `{-1,0,1}` relation among
  `1 + 8y` forces coefficient sum `0` (sum `≡ 0 mod 8` and `|sum| ≤ 7`), and then it is a relation
  among the `y`. `one_class_bound` (`d ≤ 6`) combines it with the tree lemma.
* `COL_of_AB` (Theorem A): split `R` into the classes `1` and `5 mod 8`; if the class-1 part is
  large, use `AB`; otherwise multiply by `5` (a unit, swapping the classes and preserving
  dissociation) and use `AB` on the other side, or `one_class_bound` when both parts are small.
* `AB_three`: `|A| ≤ 4` by `one_class_bound`. For `b` allowed and any 3-subset `W ⊆ A`, the
  only possible relation on `W ∪ {b}` is `b + Σ W = 0` (`dissociated_insert_three`, a mod-8
  check of the coefficients). So there is at most one allowed `b` if `|A| = 3`, and none if
  `|A| = 4` (two different 3-subsets of `A` have different sums).
* `AB_four` (Theorem C of `ronda-1/3`; the count of its Proposition 4.2 is reorganised, the
  five-point step and the tree shapes are not needed). Let `A ≡ 1 (mod 8)`, no dissociated
  5-subset, `|A| ≥ 5`. `heavy_point` gives `p ∈ A` with `|S_k| ≤ 2 |S_{k+1}|` for all `k ≥ 3`,
  where `S_k` is the set of points `≡ p (mod 2^k)`. Points at distinct levels from `p`, with `p`,
  form a dissociated set (`pindep_insert_lvl`, `dissociated_of_pindep`). Take `q` of largest
  level `c`: `S_{c+1} = {p}` forces `q` to be alone at level `≥ c`. Take `y0` of largest level `b`
  among the rest, `K2` its level class: `|K2| ≤ 2` from `S_{b+1} ⊆ {p,q}`. The rest `R2` lies at
  one level `a` (a fourth level would give a dissociated 5-set), and `S_{a+1} ⊆ {p,q} ∪ K2`
  gives `|A| ≤ 2 (|K2| + 2)`. For `b' ∈ allowed(A)` and `z ∈ R2`, `y ∈ K2`, the transversal
  `{z,y,q,p}` is dissociated, so by Lemma 4.1 `γ = -b' - 3p` is one of `Y+Q, Z+Q, Z+Y, Z+Y+Q`
  (`Z = z - p` etc.). Outside the single value `Y0+Q` (which is excluded when `|K2| = 2`, by
  divisibility by `2^(a+1)`), this says `γ - Z ∈ {Y0+Q, Q, Y0}` for all `z ∈ R2`, and
  `card_add_card_le_four` (two translates of a 3-set cannot coincide since `3` is a unit) gives
  that the number of such `γ` plus `|R2|` is at most 4. Adding up: `|A| + |allowed(A)| ≤ 8`.

## Check logs and axioms (round 2, item 4)

```
-- log_COLTree_try2.txt (COLTree.lean, sha256 e7e43eed..., 24 s, exit 0)
'Erdos963.parts_ii_of_odd_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_le_of_odd_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.odd_bound_of_COL' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_le_of_COL' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_of_COL' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.COL_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.COL_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_lt_16_via_COL' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.tree_zmod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.card_le_of_affIndep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.dissociated_iota_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.one_class_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.COL_of_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.AB_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.COL_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_lt_32_of_COL' depends on axioms: [propext, Classical.choice, Quot.sound]
-- log_COLBridge_try2.txt (COLBridge.lean, sha256 c8323cf4..., 18 s, exit 0): the first eight lines above
-- log_COL4_try1.txt (COL4.lean, sha256 92c4ec28..., 52 s, peak 2.3 GB, exit 0): the sixteen lines above and
'Erdos963.heavy_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.rel_of_not_dissociated_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.card_add_card_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.AB_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.COL_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos963.parts_ii_lt_64_via_COL' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Warnings in the three logs: `push_neg` deprecation notices (also in the copied code) and one
`haveI` lint; no errors. Failed attempts (logs kept): `log_COLBridge_try1.txt` and
`log_COLTree_try1.txt` (tactic errors, fixed; see `insignia/ronda-2/4/NOTES.md`).

## What remains (round 2, item 4)

* The flagship: by `parts_ii_of_COL` it is enough to prove `COL(d,N)` for every `d ≥ 5` and
  every `N`; by `COL_of_AB` it is enough to prove `AB(d,N)` (stronger than COL, and open for
  `d ≥ 5`; see `insignia/ronda-1/3/NOTES.md` §16.5).
* The re-check under `import Mathlib` (ESTADO Q7) applies to these files too.
