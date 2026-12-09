import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import T0EKR.Spec

/-!
# T0EKR.Proofs.M1_BasicDefs — Verified Milestone M1 (0 `sorry`)

Combinatorial setup and degree double counting:

* `m1_double_counting`: summing `subsetDegree F D` over all `d`-subsets `D` counts every
  member `A ∈ F` of a `k`-uniform family exactly `Nat.choose k d` times.
* `m1_degree_upper_bound`: for a `k`-uniform `F` and `D.card = d`,
  `subsetDegree F D ≤ Nat.choose (n - d) (k - d)`.
-/

namespace T0EKR.Proofs

/-- The `d`-element subsets of `Fin n` that are contained in `A` are exactly the
`d`-element subsets of `A`. -/
private lemma filter_univ_powersetCard_subset {n : ℕ} (A : Finset (Fin n)) (d : ℕ) :
    ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun D => D ⊆ A) = A.powersetCard d := by
  ext D
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

/-- A `k`-element set `A ⊆ Fin n` contains exactly `Nat.choose k d` `d`-subsets. -/
private lemma card_filter_uniformSubsets_subset {n k d : ℕ} {A : Finset (Fin n)}
    (hA : A.card = k) :
    ((uniformSubsets n d).filter (fun D => D ⊆ A)).card = Nat.choose k d := by
  unfold uniformSubsets
  rw [filter_univ_powersetCard_subset, Finset.card_powersetCard, hA]

/-- Helper for `m1_double_counting`: swapping the order of summation over the
`d`-subsets `D` and the family members `A ∈ F`. -/
private lemma sum_subsetDegree_eq_sum_filterCard {n d : ℕ} (F : Finset (Finset (Fin n))) :
    ∑ D ∈ uniformSubsets n d, subsetDegree F D
      = ∑ A ∈ F, ((uniformSubsets n d).filter (fun D => D ⊆ A)).card := by
  have hD : ∀ D ∈ uniformSubsets n d, subsetDegree F D
      = ∑ A ∈ F, if D ⊆ A then (1 : ℕ) else 0 := by
    intro D _
    unfold subsetDegree
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_congr rfl hD, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro A _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- **M1.1**: Double counting of `d`-subset degrees in a `k`-uniform family. -/
theorem m1_double_counting : M1_DoubleCountingProp := by
  intro n k d F hF
  calc ∑ D ∈ uniformSubsets n d, subsetDegree F D
      = ∑ A ∈ F, ((uniformSubsets n d).filter (fun D => D ⊆ A)).card :=
        sum_subsetDegree_eq_sum_filterCard F
    _ = ∑ _A ∈ F, Nat.choose k d :=
        Finset.sum_congr rfl (fun A hA => card_filter_uniformSubsets_subset (hF A hA))
    _ = F.card * Nat.choose k d := by
        rw [Finset.sum_const]; simp

/-- **M1.2**: Trivial upper bound `subsetDegree F D ≤ Nat.choose (n - d) (k - d)`. -/
theorem m1_degree_upper_bound : M1_DegreeUpperBoundProp := by
  intro n k d F D hF hD
  unfold subsetDegree
  have htarget : (((Finset.univ : Finset (Fin n)) \ D).powersetCard (k - d)).card
      = Nat.choose (n - d) (k - d) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, Fintype.card_fin, hD]
  have hmaps : Set.MapsTo (fun A : Finset (Fin n) => A \ D)
      ↑(F.filter (fun A => D ⊆ A))
      ↑(((Finset.univ : Finset (Fin n)) \ D).powersetCard (k - d)) := by
    intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter] at hA
    obtain ⟨hAF, hDA⟩ := hA
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, by rw [Finset.card_sdiff_of_subset hDA, hF A hAF, hD]⟩
    intro x hx
    exact (Finset.mem_sdiff).2 ⟨Finset.mem_univ x, ((Finset.mem_sdiff).1 hx).2⟩
  have hinj : ((F.filter (fun A => D ⊆ A) : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).InjOn (fun A => A \ D) := by
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_filter] at hA hB
    change A \ D = B \ D at hAB
    calc A = D ∪ (A \ D) := (Finset.union_sdiff_of_subset hA.2).symm
      _ = D ∪ (B \ D) := by rw [hAB]
      _ = B := Finset.union_sdiff_of_subset hB.2
  have hle := Finset.card_le_card_of_injOn (fun A : Finset (Fin n) => A \ D) hmaps hinj
  rwa [htarget] at hle

end T0EKR.Proofs
