import T0EKR.Spec

/-!
# T0EKR.Proofs.Warmup — Calibration Lemmas (Verified, 0 `sorry`)

Minimal verified lemmas included at repository initialization so that `lake build T0EKR`
and the CI axiom-whitelist verifier run end-to-end on a clean `main` branch.
-/

namespace T0EKR.Proofs

/-- Every subset degree in `F` is at most the total cardinality of `F`. -/
theorem subsetDegree_le_card {n : ℕ} (F : Finset (Finset (Fin n))) (D : Finset (Fin n)) :
    subsetDegree F D ≤ F.card := by
  unfold subsetDegree
  exact Finset.card_filter_le F (fun A => D ⊆ A)

/-- The empty subset is contained in every member of `F`, so its degree equals `F.card`. -/
theorem subsetDegree_empty {n : ℕ} (F : Finset (Finset (Fin n))) :
    subsetDegree F ∅ = F.card := by
  unfold subsetDegree
  simp

end T0EKR.Proofs
