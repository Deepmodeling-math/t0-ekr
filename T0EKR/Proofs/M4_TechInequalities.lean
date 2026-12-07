import T0EKR.Spec

/-!
# T0EKR.Proofs.M4_TechInequalities — Verified Milestone M4 (0 `sorry`)

Proves `T0EKR.M4_BinomialBoundsProp`: under `2 ≤ d`, `d < k`, and `2 * k + 2 * d - 3 ≤ n`,
the star threshold `Nat.choose (n - d - 1) (k - d - 1)` is strictly positive and at most
`Nat.choose (n - d) (k - d)`.
-/

namespace T0EKR.Proofs

/-- Verified proof of Milestone M4 (`M4_BinomialBoundsProp`) with zero `sorry`. -/
theorem m4_binomial_bounds : M4_BinomialBoundsProp := by
  intro n k d hd hdk hn
  have hle : k - d - 1 ≤ n - d - 1 := by omega
  have hpos : 0 < Nat.choose (n - d - 1) (k - d - 1) := Nat.choose_pos hle
  have hnd : n - d = (n - d - 1) + 1 := by omega
  have hkd : k - d = (k - d - 1) + 1 := by omega
  have hmono : Nat.choose (n - d - 1) (k - d - 1) ≤ Nat.choose (n - d) (k - d) := by
    rw [hnd, hkd, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  exact ⟨hpos, hmono⟩

end T0EKR.Proofs
