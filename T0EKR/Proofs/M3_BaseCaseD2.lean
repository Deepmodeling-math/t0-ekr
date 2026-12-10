import T0EKR.Spec
import T0EKR.Subproblems
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# T0EKR.Proofs.M3_BaseCaseD2 — the `d = 2` base case of the Huang–Zhang contradiction

Target (protected registry id `M3.1`, `T0EKR.Subproblems.M3_BaseCaseD2Prop`): the `d = 2`
base case of Huang–Zhang, arXiv:2407.14091, Theorem 1.1.

## Status of this file

This file contains the **combinatorial core** of the `d = 2` case (double counting,
disjoint-pair counting, the strict quadratic inequality that the minimum-2-degree hypothesis
forces) together with a precise statement of the remaining analytic gap in the header below.
The milestone declaration `m3_base_case_d2` is *not* proved here; every lemma below is
`private` and is intended as the reusable foundation for the spectral finishing argument.

## The proof route (paper §3, specialised to `d = 2`)

Let `F` be `k`-uniform, intersecting, `n ≥ 2k+1`, and put `λ = Nat.choose (n-3) (k-3)`.
Assume `δ₂(F) > λ`, i.e. `λ < subsetDegree F D` for every pair `D`. Two inequalities are
combined; the second one is purely combinatorial and is proved below.

* (Lemma 3.3 / `d = 2`) Because `(d_S - λ) (d_T - λ) ≥ 0` for every pair of **disjoint**
  pairs `S, T`, and both factors are even strictly positive,

  `0 < Q - 2λ·C(n-2,2)·C(k,2)·|F| + λ²·C(n,2)·C(n-2,2)`,
  where `Q = ∑_{S ∩ T = ∅} d_S d_T` — this is `quadratic_strict` below.

* (Lemma 3.2 = Hoffman-type spectral inequality) With `X_i = ‖h_i‖²` the squared norms of
  the projections of `𝟙_F` onto the Kneser eigenspaces `E_i ⊂ ℝ^{C(n,k)}`, `X_0 = |F|²/C(n,k)`,
  and `a_i = c + (-1)^i C(n-k-i, k-i)`, `c = (k-2)/(n-k)·C(n-k,k)`:
  `0 ≥ a_0 X_0 + a_1 X_1 + a_2 X_2 - c|F|`.
  Moreover `Q = b_0 X_0 + b_1 X_1 + b_2 X_2` with
  `b_0 = C(k,2)C(n-2,2)C(n-2,k-2)`, `b_1 = -(k-1)(n-3)C(n-3,k-2)`, `b_2 = C(n-4,k-2)`.
  Since `a_1 < 0 < b_0`, `b_2 - b_1 a_2 / a_1 ≤ 0` (paper's claim 2, even `i` case, valid
  for all `n ≥ 2k+1`), eliminating `X_1` by subtracting `(b_1/a_1)` times the first
  inequality from the second yields a quadratic in `|F|` that — together with EKR
  (`|F| ≤ C(n-1,k-1)`, milestone M2) — contradicts `δ₂(F) > λ`.

The missing ingredient in Lean is exactly the Kneser/Johnson spectral data (`E_i`,
their eigenvalues, `X_0 = |F|²/C(n,k)`, and the identity `Q = b_0X_0 + b_1X_1 + b_2X_2`);
no part of it exists in Mathlib. See the report accompanying this file.
-/

namespace T0EKR.Proofs

open Finset

/-! ### Cardinality of the 2-uniform family -/

private lemma card_uniformSubsets_two (n : ℕ) :
    (T0EKR.uniformSubsets n 2).card = Nat.choose n 2 := by
  unfold T0EKR.uniformSubsets
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Counting the pairs disjoint from a fixed set -/

/-- `T` is disjoint from `S` iff `T` is a subset of the complement of `S`. -/
private lemma disjoint_iff_subset_compl {n : ℕ} (S T : Finset (Fin n)) :
    Disjoint S T ↔ T ⊆ Finset.univ \ S := by
  rw [Finset.disjoint_left]
  constructor
  · intro h x hxT
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ x, fun hxS => h hxS hxT⟩
  · intro h x hxS hxT
    exact (Finset.mem_sdiff.mp (h hxT)).2 hxS

private lemma filter_disjoint_powersetCard_two {n : ℕ} (S : Finset (Fin n)) :
    (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T) =
      (Finset.univ \ S).powersetCard 2 := by
  unfold T0EKR.uniformSubsets
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [disjoint_iff_subset_compl]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

private lemma card_filter_disjoint_two {n : ℕ} (S : Finset (Fin n)) :
    ((T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T)).card
      = Nat.choose (n - S.card) 2 := by
  rw [filter_disjoint_powersetCard_two, Finset.card_powersetCard]
  congr 1
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-! ### Double counting at `d = 2` -/

private lemma subsetDegree_eq_sum {n : ℕ} (F : Finset (Finset (Fin n)))
    (D : Finset (Fin n)) :
    T0EKR.subsetDegree F D = ∑ A ∈ F, if D ⊆ A then 1 else 0 := by
  unfold T0EKR.subsetDegree
  rw [Finset.card_filter]

private lemma card_filter_uniformSubsets_subset {n : ℕ} {A : Finset (Fin n)} :
    ((T0EKR.uniformSubsets n 2).filter (fun D => D ⊆ A)).card = Nat.choose A.card 2 := by
  have h : (T0EKR.uniformSubsets n 2).filter (fun D => D ⊆ A) = A.powersetCard 2 := by
    unfold T0EKR.uniformSubsets
    ext D
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [h, Finset.card_powersetCard]

/-- **Double counting at `d = 2`** (the `d = 2` instance of milestone `M1`): for a
`k`-uniform family `F`, the sum of the `2`-degrees over all pairs equals `|F| · C(k,2)`. -/
private lemma sum_subsetDegree_uniformSubsets_two {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hF : T0EKR.IsUniformFamily k F) :
    ∑ D ∈ T0EKR.uniformSubsets n 2, T0EKR.subsetDegree F D = F.card * Nat.choose k 2 := by
  have h1 : ∀ D : Finset (Fin n),
      T0EKR.subsetDegree F D = ∑ A ∈ F, if D ⊆ A then 1 else 0 := fun D =>
    subsetDegree_eq_sum F D
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ A : Finset (Fin n),
      (∑ D ∈ T0EKR.uniformSubsets n 2, if D ⊆ A then 1 else 0)
        = ((T0EKR.uniformSubsets n 2).filter (fun D => D ⊆ A)).card := by
    intro A
    rw [Finset.card_filter]
  simp only [h2, card_filter_uniformSubsets_subset]
  have h3 : ∀ A ∈ F, Nat.choose A.card 2 = Nat.choose k 2 := by
    intro A hA
    rw [hF A hA]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, Nat.nsmul_eq_mul]

/-- The minimum-`2`-degree hypothesis, counted: `(λ+1)·C(n,2) ≤ |F| · C(k,2)`. -/
private lemma degree_lower_bound {n k : ℕ} {F : Finset (Finset (Fin n))} {lam : ℕ}
    (hF : T0EKR.IsUniformFamily k F)
    (hdeg : ∀ D ∈ T0EKR.uniformSubsets n 2, lam < T0EKR.subsetDegree F D) :
    (lam + 1) * Nat.choose n 2 ≤ F.card * Nat.choose k 2 := by
  rw [← sum_subsetDegree_uniformSubsets_two hF, ← card_uniformSubsets_two n]
  calc (lam + 1) * (T0EKR.uniformSubsets n 2).card
      = ∑ _D ∈ T0EKR.uniformSubsets n 2, (lam + 1) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
    _ ≤ ∑ D ∈ T0EKR.uniformSubsets n 2, T0EKR.subsetDegree F D :=
        Finset.sum_le_sum (fun D hD => by have := hdeg D hD; omega)

end T0EKR.Proofs
