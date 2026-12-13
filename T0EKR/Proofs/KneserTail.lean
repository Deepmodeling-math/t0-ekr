import T0EKR.Spec
import Mathlib.Basic.Real.Basic

/-!
# Huang–Zhang, Lemma 3.1

Put m = n - k and r = m - k - 1. Clearing the denominator and then
multiplying both sides by m - k leaves the common factor (k - d) * m
times the two binomial coefficients C(m - d - 1, r) and C(m - 1, r).
-/

namespace T0EKR.Proofs

private theorem choose_eq_iff_lower_zero {a b r : ℕ} (hra : r ≤ a) (hab : a < b) :
    Nat.choose a r = Nat.choose b r ↔ r = 0 := by
  constructor
  · intro he
    by_contra hn
    have hstep : Nat.choose a r < Nat.choose (a + 1) r := by
      rw [Nat.choose_succ_left a r (Nat.pos_of_ne_zero hn)]
      have hp : 0 < Nat.choose a (r - 1) := Nat.choose_pos (by omega)
      omega
    have hle := Nat.choose_le_choose r (show a + 1 ≤ b by omega)
    exact (lt_of_lt_of_le hstep hle).ne he
  · rintro rfl
    simp only [Nat.choose_zero_right]

/-- Lemma 3.1 with the positive denominator cleared, including the equality case. -/
theorem huangZhang_lemma31_nat {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (hn : 2 * k + 1 ≤ n) :
    Nat.choose (n - k - d - 1) (k - d - 1) * (n - k) ≤ (k - d) * Nat.choose (n - k) k ∧
    (Nat.choose (n - k - d - 1) (k - d - 1) * (n - k) = (k - d) * Nat.choose (n - k) k ↔
      n = 2 * k + 1) := by
  generalize hm : n - k = m
  have hmk : 0 < m - k := by omega
  have htop : m - d - 1 < m - 1 := by omega
  have hboundary : m - k - 1 = 0 ↔ n = 2 * k + 1 := by omega
  -- Move one step in the lower index on the left and in the upper index on the right.
  have hl := Nat.choose_succ_right_eq (m - d - 1) (k - d - 1)
  rw [show k - d - 1 + 1 = k - d by omega,
      show m - d - 1 - (k - d - 1) = m - k by omega,
      Nat.choose_symm_of_eq_add (show m - d - 1 = k - d + (m - k - 1) by omega)] at hl
  have hr := Nat.choose_mul_succ_eq (m - 1) k
  rw [show m - 1 + 1 = m by omega,
      Nat.choose_symm_of_eq_add (show m - 1 = k + (m - k - 1) by omega)] at hr
  have left_scale :
      Nat.choose (m - d - 1) (k - d - 1) * m * (m - k) =
        (k - d) * (Nat.choose (m - d - 1) (m - k - 1) * m) := by
    rw [Nat.mul_right_comm, ← hl, Nat.mul_comm _ (k - d), Nat.mul_assoc]
  have right_scale :
      (k - d) * Nat.choose m k * (m - k) =
        (k - d) * (Nat.choose (m - 1) (m - k - 1) * m) := by
    rw [Nat.mul_assoc, ← hr]
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ hmk
    rw [left_scale, right_scale]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ htop.le))
  · rw [← mul_right_cancel_iff_of_pos hmk, left_scale, right_scale,
        mul_left_cancel_iff_of_pos (show 0 < k - d by omega),
        mul_right_cancel_iff_of_pos (show 0 < m by omega),
        choose_eq_iff_lower_zero (show m - k - 1 ≤ m - d - 1 by omega) htop]
    exact hboundary

/-- The real coefficient in Lemma 3.1, with equality precisely at the boundary. -/
theorem huangZhang_lemma31 {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (hn : 2 * k + 1 ≤ n) :
    (Nat.choose (n - k - d - 1) (k - d - 1) : ℝ) ≤
      ((k : ℝ) - d) / ((n : ℝ) - k) * (Nat.choose (n - k) k : ℝ) ∧
    ((Nat.choose (n - k - d - 1) (k - d - 1) : ℝ) =
      ((k : ℝ) - d) / ((n : ℝ) - k) * (Nat.choose (n - k) k : ℝ) ↔ n = 2 * k + 1) := by
  have hp : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Nat.cast_sub (R := ℝ) hdk.le, ← Nat.cast_sub (R := ℝ) (show k ≤ n by omega),
      div_mul_eq_mul_div₀, le_div_iff₀ hp, eq_div_iff hp.ne',
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le, Nat.cast_inj]
  exact huangZhang_lemma31_nat hd hdk hn

/-- At the M3/M5 threshold, equality of the scaled counts forces degree two. -/
theorem huangZhang_lemma31_uniformSubsets {n k d : ℕ} (hd : 2 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    (uniformSubsets (n - k - d - 1) (k - d - 1)).card * (n - k) ≤
      (k - d) * (uniformSubsets (n - k) k).card ∧
    ((uniformSubsets (n - k - d - 1) (k - d - 1)).card * (n - k) =
      (k - d) * (uniformSubsets (n - k) k).card ↔ d = 2 ∧ n = 2 * k + 1) := by
  have h := huangZhang_lemma31_nat (by omega : 1 ≤ d) hdk (by omega : 2 * k + 1 ≤ n)
  simp only [uniformSubsets, Finset.card_powersetCard, Finset.card_fin]
  exact ⟨h.1, h.2.trans (by omega)⟩

/-- All indices discarded in Lemma 3.2 satisfy the same magnitude bound. -/
theorem kneser_tail_choose_le {n k d i : ℕ} (hd : 1 ≤ d) (hdi : d < i) (hik : i ≤ k)
    (hn : 2 * k + 1 ≤ n) :
    (Nat.choose (n - k - i) (k - i) : ℝ) ≤
      ((k : ℝ) - d) / ((n : ℝ) - k) * (Nat.choose (n - k) k : ℝ) := by
  refine le_trans ?_ (huangZhang_lemma31 hd (lt_of_lt_of_le hdi hik) hn).1
  rw [Nat.cast_le,
      Nat.choose_symm_of_eq_add (show n - k - i = k - i + (n - 2 * k) by omega),
      Nat.choose_symm_of_eq_add (show n - k - d - 1 = k - d - 1 + (n - 2 * k) by omega)]
  exact Nat.choose_le_choose _ (by omega)

/-- The shifted Kneser eigenvalues are nonnegative above degree d in the M3/M5 range. -/
theorem kneser_tail_shift_nonneg {n k d i : ℕ} (hd : 2 ≤ d) (hdi : d < i) (hik : i ≤ k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    0 ≤ ((k : ℝ) - d) / ((n : ℝ) - k) * (Nat.choose (n - k) k : ℝ) +
      (-1 : ℝ) ^ i * (Nat.choose (n - k - i) (k - i) : ℝ) := by
  have h := kneser_tail_choose_le (by omega : 1 ≤ d) hdi hik (by omega : 2 * k + 1 ≤ n)
  have hzero : 0 ≤ (Nat.choose (n - k - i) (k - i) : ℝ) := Nat.cast_nonneg _
  rcases neg_one_pow_eq_or ℝ i with hs | hs
  · rw [hs, one_mul]
    exact add_nonneg (hzero.trans h) hzero
  · rw [hs, neg_one_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr h

end T0EKR.Proofs
