import T0EKR.Spec

/-!
# T0EKR.Proofs.Compact.m4_compact — compact re-proof of Milestone M4

Independent Mathlib-style re-proof of `T0EKR.M4_BinomialBoundsProp` (task T0-L4.2); it does
**not** import `T0EKR/Proofs/M4_TechInequalities.lean`. The second conjunct is the Pascal step
`a.choose b ≤ (a+1).choose (b+1)`, the first is `Nat.choose_pos`; the three arithmetic side
conditions follow from the hypotheses by `omega`.
-/

namespace T0EKR.Proofs

/-- Pascal step: `a.choose b ≤ (a + 1).choose (b + 1)` (half of `Nat.choose_succ_succ'`). -/
private lemma choose_le_choose_succ_succ (a b : ℕ) : a.choose b ≤ (a + 1).choose (b + 1) := by
  rw [Nat.choose_succ_succ']
  exact Nat.le_add_right _ _

/-- Compact re-proof of `T0EKR.M4_BinomialBoundsProp` (same type as `m4_binomial_bounds`). -/
theorem m4_binomial_bounds_compact : M4_BinomialBoundsProp := by
  rintro n k d hd hdk hn
  have h : (k - d - 1 ≤ n - d - 1) ∧ n - d - 1 + 1 = n - d ∧ k - d - 1 + 1 = k - d := by omega
  exact ⟨Nat.choose_pos h.1,
    by simpa only [h.2.1, h.2.2] using choose_le_choose_succ_succ (n - d - 1) (k - d - 1)⟩

end T0EKR.Proofs
