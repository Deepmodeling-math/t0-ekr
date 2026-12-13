import T0EKR.Proofs.DegreeSpectrum
import T0EKR.Proofs.DisjointPairs
import T0EKR.Proofs.HuangZhangScalar
import T0EKR.Proofs.KneserTail
import T0EKR.Subproblems
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace T0EKR.Proofs

/-- Split the contradiction at degree two, retaining the sharp bound on `n` in both cases. -/
theorem M3_reduce :
    T0EKR.Subproblems.M3_BaseCaseD2Prop →
    T0EKR.Subproblems.M3_HigherDegreeProp →
    T0EKR.M3_NoHighMinDDegreeProp := by
  intro hbase hhigher n k d F hd hdk hn hF hI hhigh
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hn2 : 2 * k + 1 ≤ n := by omega
    apply hbase n k F hdk hn2 hF hI
    simpa only [Nat.sub_sub] using hhigh
  · exact hhigher n k d F hd3 hdk hn hF hI hhigh

open Finset
noncomputable section

variable {n k d : ℕ}

private theorem bridge_B_formula (n k d i : ℕ) :
    hzB n k d i = (-1 : ℝ) ^ i * (hzChoose (k - i) (d - i) *
      hzK n d i * hzChoose (n - d - i) (k - d)) := by
  rfl

variable {F : Finset (Finset (Fin n))}

theorem hzBridge_weight_zero (hkn : k ≤ n) (hu : IsUniformFamily k F) :
    hzChoose n k * familyWeight k F 0 = (F.card : ℝ)^2 := by
  have h : hzChoose n k ≠ 0 := by
    unfold hzChoose
    exact_mod_cast (Nat.choose_pos hkn).ne'
  unfold hzChoose at h ⊢
  rw [familyWeight_zero hu, mul_div_cancel₀ _ h]

private theorem bridge_tail {i : ℕ} (hd : 2 ≤ d) (hdi : d < i) (hik : i ≤ k)
    (hn : 2*k + 2*d - 3 ≤ n) : 0 ≤ hzA n k d i := by
  have hp : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast (show k < n by omega))
  have h := mul_nonneg hp.le (kneser_tail_shift_nonneg hd hdi hik hn)
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne'] at h
  unfold hzA hzC hzK hzChoose
  simp only [Nat.sub_zero]
  exact h.trans_eq (by ring)

/-- Lemma 3.2 with the positive factor n-k cleared. -/
theorem hzBridge_lemma32 (hd : 2 ≤ d) (hdk : d < k) (hn : 2*k + 2*d - 3 ≤ n)
    (hu : IsUniformFamily k F) (hi : IsIntersecting F) :
    (∑ i ∈ range (d+1), hzA n k d i * familyWeight k F i) ≤ hzC n k d * F.card := by
  calc
    _ ≤ ∑ i ∈ range (k+1), hzA n k d i * familyWeight k F i := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hdk.le))
      intro i hik hid
      have hdi : d < i := Nat.lt_of_not_ge fun h => hid (mem_range.mpr (Nat.succ_le_succ h))
      exact mul_nonneg (bridge_tail hd hdi (Nat.le_of_lt_succ (mem_range.mp hik)) hn)
        (familyWeight_nonneg k F i)
    _ = hzC n k d * (∑ i ∈ range (k+1), familyWeight k F i) +
        ((n : ℝ) - k) * (∑ i ∈ range (k+1), ekrKneserCoeff n k i * familyWeight k F i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i _
      unfold hzA hzK hzChoose ekrKneserCoeff
      ring
    _ = _ := by rw [sum_familyWeight hu, intersecting_kneser_weight_sum hi, mul_zero, add_zero]

private theorem bridge_cast_slice_sum (n d : ℕ) (f : Finset (Fin n) → ℕ) :
    ((∑ S ∈ uniformSubsets n d, f S : ℕ) : ℝ) = ∑ S : EkrSlice n d, (f S.val : ℝ) := by
  rw [Nat.cast_sum]
  exact (Finset.sum_coe_sort (uniformSubsets n d) (fun S => (f S : ℝ))).symm

/-- The ordered disjoint pair sum is the Kneser quadratic form of the degree vector. -/
theorem hzBridge_degree_form (d : ℕ) (F : Finset (Finset (Fin n))) :
    (disjointPairSum n d (fun S T => subsetDegree F S * subsetDegree F T) : ℝ) =
      inner ℝ (ekrDegreeVector d F) (ekrKneser n d (ekrDegreeVector d F)) := by
  have hv (S : EkrSlice n d) : ekrDegreeVector d F S = (subsetDegree F S.val : ℝ) := rfl
  rw [disjointPairSum_mul_eq_quadratic n d (subsetDegree F), bridge_cast_slice_sum,
    PiLp.inner_apply]
  refine sum_congr rfl ?_
  intro S _
  rw [Nat.cast_mul, bridge_cast_slice_sum, Real.inner_apply, hv, ekrKneser_apply,
    PiLp.inner_apply]
  apply congrArg (fun x : ℝ => (subsetDegree F S.val : ℝ) * x)
  refine sum_congr rfl ?_
  intro T _
  rw [Nat.cast_mul, Real.inner_apply, hv, avoidVector_apply]
  by_cases h : Disjoint S.val T.val <;> simp [h, disjoint_comm (a := T.val) (b := S.val)]

theorem hzBridge_degree_coeff (n k d i : ℕ) :
    ekrDegreeCoeff n k d i = hzB n k d i := by
  rw [bridge_B_formula]
  unfold ekrDegreeCoeff hzK hzChoose
  ring

/-- Strict Lemma 3.3 with exactly the weights used in Lemma 3.2. -/
theorem hzBridge_lemma33 (hd : 2 ≤ d) (hdk : d < k) (hn : 2*k + 2*d - 3 ≤ n)
    (hu : IsUniformFamily k F)
    (hhigh : ∀ D ∈ uniformSubsets n d, Nat.choose (n-d-1) (k-d-1) < subsetDegree F D) :
    0 < (∑ i ∈ range (d+1), hzB n k d i * familyWeight k F i) -
      hzF n k d * F.card + hzG n k d := by
  have h : hzF n k d * F.card <
      (disjointPairSum n d (fun S T => subsetDegree F S * subsetDegree F T) : ℝ) +
        hzG n k d := by
    unfold hzF hzG hzT hzK hzChoose
    simp only [Nat.sub_zero]
    exact_mod_cast lemma33_degree_lt hd hdk hn hu hhigh
  rw [hzBridge_degree_form, degree_form_weight_sum hu hdk.le] at h
  simp only [hzBridge_degree_coeff] at h
  linarith only [h]

theorem m3_no_high_min_d_degree : M3_NoHighMinDDegreeProp := by
  intro n k d F hd hdk hn hu hi hhigh
  exact hz_scalar_contradiction hd hdk hn hu hi hhigh (familyWeight k F)
    (fun i _ => familyWeight_nonneg k F i) (hzBridge_weight_zero (by omega) hu)
    (hzBridge_lemma32 hd hdk hn hu hi) (hzBridge_lemma33 hd hdk hn hu hhigh)

end
end T0EKR.Proofs
