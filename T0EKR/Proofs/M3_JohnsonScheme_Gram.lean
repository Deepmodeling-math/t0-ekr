import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import T0EKR.Spec

/-!
# T0EKR.Proofs.M3_JohnsonScheme_Gram — the matrix elements of `W_{i,k}ᵀ W_{i,k}` (M3.2)

Blueprint `w7/BLUEPRINT_M32.md` §3.1 item 1, promoted from a counting statement to a
**matrix-element identity** on the inclusion matrix `W_{i,k}` of the Johnson scheme.

For `|S| = |T| = i` and `|S ∪ T| ≤ k`:

```
((W_{i,k})ᵀ * W_{i,k}) S T = #(star S ∩ star T) = C(n − |S ∪ T|, k − |S ∪ T|) ,
```

i.e. the `(S,T)` entry of the star Gram matrix is the number of `k`-sets containing `S ∪ T`.
This is blueprint §3.1 item 1 (Wilson's formula), the explicit Gram matrix `G_i` of the
filtration `F_i = span{u_S : |S| = i}`.

Conventions: `W_{i,k}` has rows indexed by `k`-subsets and columns by `i`-subsets, with
`(W_{i,k})_{A,S} = 1` iff `S ⊆ A` (paper §Appendix A).  Then `(Wᵀ W)_{S,T} = Σ_A (W)_{A,S}(W)_{A,T}`
counts the `k`-sets `A` containing both `S` and `T`, as claimed.

Everything is `private`: M3.2 is not assembled and `scripts/verify_pr.py` forbids unregistered
public declarations in `Proofs/`.  No milestone binding is declared.
-/

open scoped Matrix

namespace T0EKR.Proofs

/-! ## 1. The counting engine (star families and Wilson's formula) -/

/-- The `i`-star at `S`: all `k`-subsets of `Fin n` containing `S` (support of `u_S`). -/
private def starFamily (n k : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (T0EKR.uniformSubsets n k).filter (fun A => S ⊆ A)

/-- Membership in a star family. -/
private theorem mem_starFamily {n k : ℕ} {S A : Finset (Fin n)} :
    A ∈ starFamily n k S ↔ A.card = k ∧ S ⊆ A := by
  simp [starFamily, T0EKR.uniformSubsets, Finset.mem_powersetCard]

/-- Membership in the `k`-th layer. -/
private theorem mem_uniformSubsets {n k : ℕ} {A : Finset (Fin n)} :
    A ∈ T0EKR.uniformSubsets n k ↔ A.card = k := by
  simp [T0EKR.uniformSubsets, Finset.mem_powersetCard]

/-- The star at `S` is the containment filter inside the `k`-th layer. -/
private theorem starFamily_eq_filter (n k : ℕ) (S : Finset (Fin n)) :
    starFamily n k S =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => S ⊆ A) := rfl

/-- **Wilson's formula (diagonal case).**  `#(star S) = C(n − |S|, k − |S|)` for `|S| ≤ k`. -/
private theorem card_starFamily {n k : ℕ} {S : Finset (Fin n)} (hSk : S.card ≤ k) :
    (starFamily n k S).card = Nat.choose (n - S.card) (k - S.card) := by
  have h := Finset.card_filter_powersetCard_subset S (Finset.univ : Finset (Fin n)) k
    (Finset.subset_univ S) hSk
  simpa [starFamily_eq_filter, Finset.card_univ, Fintype.card_fin] using h

/-- Intersecting two stars is containing their union. -/
private theorem starFamily_inter_eq (n k : ℕ) (S T : Finset (Fin n)) :
    starFamily n k S ∩ starFamily n k T
      = (T0EKR.uniformSubsets n k).filter (fun A => S ∪ T ⊆ A) := by
  ext A
  rw [Finset.mem_inter, mem_starFamily, mem_starFamily, Finset.mem_filter, mem_uniformSubsets,
    Finset.union_subset_iff]
  tauto

/-- **Wilson's formula / the star Gram entry.**  For `|S ∪ T| ≤ k`,
`#(star S ∩ star T) = C(n − |S ∪ T|, k − |S ∪ T|)`. -/
private theorem card_starFamily_inter {n k : ℕ} {S T : Finset (Fin n)}
    (hST : (S ∪ T).card ≤ k) :
    (starFamily n k S ∩ starFamily n k T).card
      = Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) := by
  have h := Finset.card_filter_powersetCard_subset (S ∪ T) (Finset.univ : Finset (Fin n)) k
    (Finset.subset_univ (S ∪ T)) hST
  simpa [starFamily_inter_eq, T0EKR.uniformSubsets, Finset.card_univ, Fintype.card_fin] using h

/-! ## 2. The inclusion matrix `W_{i,k}` -/

/-- The `(i,k)`-inclusion matrix: rows indexed by `k`-subsets, columns by `i`-subsets,
with `(W_{i,k})_{A,S} = 1` iff `S ⊆ A` (and `S` is an `i`-set, `A` a `k`-set). -/
private def inclMatrix (n k i : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ :=
  fun A S => if S.card = i ∧ A.card = k ∧ S ⊆ A then 1 else 0

/-- The Gram entry of the inclusion matrix is the star-intersection count. -/
private theorem inclMatrix_transpose_mul_apply {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) :
    ((inclMatrix n k i)ᵀ * inclMatrix n k i) S T
      = ((starFamily n k S ∩ starFamily n k T).card : ℚ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ A : Finset (Fin n),
      (inclMatrix n k i)ᵀ S A * (inclMatrix n k i) A T
        = if A.card = k ∧ S ⊆ A ∧ T ⊆ A then (1 : ℚ) else 0 := by
    intro A
    rw [Matrix.transpose_apply]
    by_cases h : A.card = k <;> by_cases hs : S ⊆ A <;> by_cases ht : T ⊆ A <;>
      simp [inclMatrix, hS, hT, h, hs, ht]
  rw [Finset.sum_congr rfl (fun A _ => hterm A), Finset.sum_boole]
  norm_cast
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, mem_starFamily]
  tauto

/-- **Goal 1 — the matrix-element identity of `W_{i,k}ᵀ W_{i,k}`.**
For `i`-sets `S, T` with `|S ∪ T| ≤ k`,
```
((W_{i,k})ᵀ * W_{i,k}) S T = C(n − |S ∪ T|, k − |S ∪ T|) ,
```
the number of `k`-sets containing `S ∪ T` (blueprint §3.1 item 1). -/
private theorem inclMatrix_transpose_mul_apply_choose {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) (hST : (S ∪ T).card ≤ k) :
    ((inclMatrix n k i)ᵀ * inclMatrix n k i) S T
      = (Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) : ℚ) := by
  rw [inclMatrix_transpose_mul_apply hS hT, card_starFamily_inter hST]

/-- The same identity in the "distance-regular" form: for `i`-sets the entry depends only on
`|S ∩ T|`, namely `C(n − (2i − |S ∩ T|), k − (2i − |S ∩ T|))`.  This is what makes the Gram
matrix `G_i` a matrix function of the intersection size (association-scheme structure). -/
private theorem inclMatrix_transpose_mul_apply_choose_inter {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) (hST : 2 * i - (S ∩ T).card ≤ k) :
    ((inclMatrix n k i)ᵀ * inclMatrix n k i) S T
      = (Nat.choose (n - (2 * i - (S ∩ T).card)) (k - (2 * i - (S ∩ T).card)) : ℚ) := by
  have hcard : (S ∪ T).card = 2 * i - (S ∩ T).card := by
    rw [Finset.card_union, hS, hT]; omega
  rw [inclMatrix_transpose_mul_apply_choose hS hT (by omega), hcard]

/-- Diagonal case: `((W_{i,k})ᵀ W_{i,k}) S S = C(n − i, k − i)` for `|S| = i ≤ k`. -/
private theorem inclMatrix_transpose_mul_apply_self {n k i : ℕ} {S : Finset (Fin n)}
    (hS : S.card = i) (hik : i ≤ k) :
    ((inclMatrix n k i)ᵀ * inclMatrix n k i) S S = (Nat.choose (n - i) (k - i) : ℚ) := by
  rw [inclMatrix_transpose_mul_apply_choose hS hS (by rw [Finset.union_self, hS]; exact hik),
    Finset.union_self, hS]

/-- The left-hand side is symmetric in `S, T`, matching the symmetry of the binomial. -/
private theorem inclMatrix_gram_symm {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) :
    ((inclMatrix n k i)ᵀ * inclMatrix n k i) S T
      = ((inclMatrix n k i)ᵀ * inclMatrix n k i) T S := by
  rw [inclMatrix_transpose_mul_apply hS hT, inclMatrix_transpose_mul_apply hT hS,
    Finset.inter_comm]

end T0EKR.Proofs
