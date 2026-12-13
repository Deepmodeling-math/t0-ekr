import T0EKR.Spec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.Basic

/-!
# The degree bound in Huang–Zhang, Lemma 3.3

We keep the linear term on the left of the inequality so that the entire
argument takes place in ℕ. The only differences are degrees minus a known
lower bound. No intersection hypothesis on the family is needed.
-/

namespace T0EKR.Proofs

open Finset

/-- Sum over ordered disjoint pairs of d-sets. The filter uses the underlying
disjointness relation of T0EKR.IsDisjointPair. -/
def disjointPairSum (n d : ℕ) (f : Finset (Fin n) → Finset (Fin n) → ℕ) : ℕ :=
  ∑ S ∈ uniformSubsets n d,
    ∑ T ∈ (uniformSubsets n d).filter (fun T => Disjoint S T), f S T

/-- In coordinates this product sum is the quadratic form of the disjointness
matrix. Taking w to be subsetDegree F gives the quadratic term in Lemma 3.3. -/
theorem disjointPairSum_mul_eq_quadratic (n d : ℕ) (w : Finset (Fin n) → ℕ) :
    disjointPairSum n d (fun S T => w S * w T) =
      ∑ S ∈ uniformSubsets n d, w S *
        ∑ T ∈ uniformSubsets n d, (if Disjoint S T then 1 else 0) * w T := by
  simp only [disjointPairSum, Finset.sum_filter, Finset.mul_sum, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero]

/-- The neighbors of S are the d-sets in its complement. -/
theorem card_disjoint_uniformSubsets {n d : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ uniformSubsets n d) :
    ((uniformSubsets n d).filter (fun T => Disjoint S T)).card = Nat.choose (n - d) d := by
  have he : (uniformSubsets n d).filter (fun T => Disjoint S T) =
      (univ \ S).powersetCard d := by
    ext T
    simp only [uniformSubsets, mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and]
    rw [disjoint_comm, and_comm]
  rw [he, card_powersetCard, card_sdiff_of_subset (subset_univ S), card_fin,
    (mem_powersetCard.mp hS).2]

theorem disjointPairSum_swap (n d : ℕ) (f : Finset (Fin n) → Finset (Fin n) → ℕ) :
    disjointPairSum n d (fun S T => f T S) = disjointPairSum n d f := by
  unfold disjointPairSum
  refine Finset.sum_comm' (f := fun S T => f T S) ?_
  intro S T
  simp only [mem_filter]
  exact ⟨fun ⟨hS, hT, h⟩ => ⟨⟨hS, h.symm⟩, hT⟩,
    fun ⟨⟨hS, h⟩, hT⟩ => ⟨hS, hT, h.symm⟩⟩

theorem disjointPairSum_left (n d : ℕ) (w : Finset (Fin n) → ℕ) :
    disjointPairSum n d (fun S _ => w S) =
      Nat.choose (n - d) d * ∑ S ∈ uniformSubsets n d, w S := by
  unfold disjointPairSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro S hS
  rw [sum_const, Nat.nsmul_eq_mul, card_disjoint_uniformSubsets hS]

theorem disjointPairSum_right (n d : ℕ) (w : Finset (Fin n) → ℕ) :
    disjointPairSum n d (fun _ T => w T) =
      Nat.choose (n - d) d * ∑ T ∈ uniformSubsets n d, w T :=
  (disjointPairSum_swap n d (fun S _ => w S)).trans (disjointPairSum_left n d w)

theorem disjointPairSum_const (n d c : ℕ) :
    disjointPairSum n d (fun _ _ => c) = c * Nat.choose n d * Nat.choose (n - d) d := by
  rw [disjointPairSum_left n d (fun _ => c), sum_const, Nat.nsmul_eq_mul,
    uniformSubsets, card_powersetCard, card_fin]
  ring1

private theorem disjointPairSum_add (n d : ℕ) (f g : Finset (Fin n) → Finset (Fin n) → ℕ) :
    disjointPairSum n d (fun S T => f S T + g S T) =
      disjointPairSum n d f + disjointPairSum n d g := by
  simp only [disjointPairSum, sum_add_distrib]

/-- Double-count incidences of d-sets with members of the uniform family. -/
theorem disjointPairSum_degree_total {n k : ℕ} (d : ℕ) {F : Finset (Finset (Fin n))}
    (hu : IsUniformFamily k F) :
    ∑ S ∈ uniformSubsets n d, subsetDegree F S = F.card * Nat.choose k d := by
  calc
    _ = ∑ A ∈ F, (A.powersetCard d).card := by
      simp only [subsetDegree, card_eq_sum_ones]
      refine Finset.sum_comm' (f := fun _ _ => (1 : ℕ)) ?_
      intro S A
      simp only [uniformSubsets, mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun ⟨hd, hA, hSA⟩ => ⟨⟨hSA, hd⟩, hA⟩,
        fun ⟨⟨hSA, hd⟩, hA⟩ => ⟨hd, hA, hSA⟩⟩
    _ = _ := by
      refine Finset.sum_const_nat ?_
      intro A hA
      rw [card_powersetCard, hu A hA]

private theorem degree_product_identity {t x y : ℕ} (hx : t ≤ x) (hy : t ≤ y) :
    x * y + t ^ 2 = (t * x + t * y) + (x - t) * (y - t) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hy
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring1

/-- The exact remainder in the elementary part of Lemma 3.3 is the sum of
products of the excess degrees at both ends of each ordered disjoint pair. -/
theorem disjointDegreeProduct_expansion {n k d t : ℕ} {F : Finset (Finset (Fin n))}
    (hu : IsUniformFamily k F)
    (hmin : ∀ S ∈ uniformSubsets n d, t ≤ subsetDegree F S) :
    disjointPairSum n d (fun S T => subsetDegree F S * subsetDegree F T) +
        t ^ 2 * Nat.choose n d * Nat.choose (n - d) d =
      2 * t * Nat.choose (n - d) d * Nat.choose k d * F.card +
        disjointPairSum n d (fun S T => (subsetDegree F S - t) * (subsetDegree F T - t)) := by
  calc
    _ = disjointPairSum n d (fun S T => subsetDegree F S * subsetDegree F T + t ^ 2) := by
      rw [disjointPairSum_add, disjointPairSum_const]
    _ = disjointPairSum n d (fun S T =>
          (t * subsetDegree F S + t * subsetDegree F T) +
            (subsetDegree F S - t) * (subsetDegree F T - t)) := by
      unfold disjointPairSum
      refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
      exact degree_product_identity (hmin S hS) (hmin T (mem_filter.mp hT).1)
    _ = _ := by
      rw [disjointPairSum_add, disjointPairSum_add,
        disjointPairSum_left n d (fun S => t * subsetDegree F S),
        disjointPairSum_right n d (fun T => t * subsetDegree F T),
        ← two_mul, ← Finset.mul_sum, disjointPairSum_degree_total d hu]
      ring1

/-- A uniform excess of at least u contributes at least u² per ordered pair. -/
theorem disjointDegreeProduct_lower_bound {n k d t u : ℕ} {F : Finset (Finset (Fin n))}
    (hu : IsUniformFamily k F)
    (hmin : ∀ S ∈ uniformSubsets n d, t + u ≤ subsetDegree F S) :
    2 * t * Nat.choose (n - d) d * Nat.choose k d * F.card +
        u ^ 2 * Nat.choose n d * Nat.choose (n - d) d ≤
      disjointPairSum n d (fun S T => subsetDegree F S * subsetDegree F T) +
        t ^ 2 * Nat.choose n d * Nat.choose (n - d) d := by
  have ht : ∀ S ∈ uniformSubsets n d, t ≤ subsetDegree F S :=
    fun S hS => (Nat.le_add_right t u).trans (hmin S hS)
  have he : ∀ S ∈ uniformSubsets n d, u ≤ subsetDegree F S - t := by
    intro S hS
    have := hmin S hS
    omega
  rw [disjointDegreeProduct_expansion hu ht]
  apply Nat.add_le_add_left
  rw [← disjointPairSum_const]
  unfold disjointPairSum
  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => ?_
  rw [pow_two]
  exact Nat.mul_le_mul (he S hS) (he T (mem_filter.mp hT).1)

/-- Lemma 3.3 at the star threshold, before diagonalizing the quadratic term. -/
theorem lemma33_degree_le {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hu : IsUniformFamily k F)
    (hmin : ∀ S ∈ uniformSubsets n d,
      Nat.choose (n - d - 1) (k - d - 1) ≤ subsetDegree F S) :
    2 * Nat.choose (n - d - 1) (k - d - 1) * Nat.choose (n - d) d * Nat.choose k d * F.card ≤
      disjointPairSum n d (fun S T => subsetDegree F S * subsetDegree F T) +
        Nat.choose (n - d - 1) (k - d - 1) ^ 2 * Nat.choose n d * Nat.choose (n - d) d := by
  rw [disjointDegreeProduct_expansion hu hmin]
  exact Nat.le_add_right _ _

/-- The strict form under the numerical and degree assumptions of M3. -/
theorem lemma33_degree_lt {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hd : 2 ≤ d) (hdk : d < k) (hn : 2 * k + 2 * d - 3 ≤ n)
    (hu : IsUniformFamily k F)
    (hhigh : ∀ S ∈ uniformSubsets n d,
      Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F S) :
    2 * Nat.choose (n - d - 1) (k - d - 1) * Nat.choose (n - d) d * Nat.choose k d * F.card <
      disjointPairSum n d (fun S T => subsetDegree F S * subsetDegree F T) +
        Nat.choose (n - d - 1) (k - d - 1) ^ 2 * Nat.choose n d * Nat.choose (n - d) d := by
  have hbound := disjointDegreeProduct_lower_bound (d := d)
    (t := Nat.choose (n - d - 1) (k - d - 1)) (u := 1) hu hhigh
  have hpos : 0 < 1 ^ 2 * Nat.choose n d * Nat.choose (n - d) d := by
    rw [one_pow, one_mul]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) hbound

end T0EKR.Proofs
