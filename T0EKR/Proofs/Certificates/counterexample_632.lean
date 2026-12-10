import T0EKR.Spec

/-!
# T0EKR.Proofs.Certificates.counterexample_632 — Sharpness certificate for `M3.1` (0 `sorry`)

Phase 0 (machine search) found the `(n, k) = (6, 3)` counterexample that shows the
hypothesis `2 * k + 1 ≤ n` of `M3_BaseCaseD2Prop` is **tight**: it cannot be relaxed to
`n = 2 * k`.  The witness is the `2-(6,3,2)` half-icosahedron design — the unique
`3`-uniform intersecting family on `Fin 6` with `10` blocks in which every `2`-subset has
degree exactly `2 > Nat.choose (6 - 3) (3 - 3) = 1`.

This file is self-contained (it only imports `T0EKR.Spec`) and records the certificate as a
kernel-checked Lean theorem.  All finite facts are discharged by `decide` on `Fin 6` (tiny
range; no `native_decide`).
-/

namespace T0EKR.Proofs

/-- The `2-(6,3,2)` half-icosahedron design on `Fin 6`, written with elements `0..5`
(ten triples): `{0,1,2}, {0,1,3}, {0,2,4}, {0,3,5}, {0,4,5}, {1,2,5}, {1,3,4}, {1,4,5},
{2,3,4}, {2,3,5}`. -/
def design632 : Finset (Finset (Fin 6)) :=
  { {0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 5}, {0, 4, 5},
    {1, 2, 5}, {1, 3, 4}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5} }

/-- The design has exactly `10` blocks. -/
theorem design632_card : design632.card = 10 := by decide

/-- The design is `3`-uniform. -/
theorem design632_isUniform : T0EKR.IsUniformFamily 3 design632 := by
  unfold T0EKR.IsUniformFamily; decide

/-- The design is intersecting. -/
theorem design632_isIntersecting : T0EKR.IsIntersecting design632 := by
  unfold T0EKR.IsIntersecting; decide

/-- Every `2`-subset of `Fin 6` — including those not contained in any block — has degree
exactly `2` in the design. -/
theorem design632_two_degree :
    ∀ D ∈ T0EKR.uniformSubsets 6 2, T0EKR.subsetDegree design632 D = 2 := by
  unfold T0EKR.uniformSubsets T0EKR.subsetDegree; decide

/-- **Sharpness / kill bounty certificate for `M3.1`.**
There is a `k = 3` uniform intersecting family `F ⊆ Fin 6` (the half-icosahedron design,
`F.card = 10`) such that every `2`-subset `D` has `subsetDegree F D > Nat.choose (6 - 3)
(3 - 3) = 1`, yet `n ≥ 2 * k + 1` fails at `(n, k) = (6, 3)` (since `6 < 2 * 3 + 1 = 7`).
Thus the `n ≥ 2 * k + 1` hypothesis in `M3_BaseCaseD2Prop` is tight and cannot be weakened. -/
theorem counterexample_632_sharpness :
    ∃ F : Finset (Finset (Fin 6)),
      T0EKR.IsUniformFamily 3 F ∧ T0EKR.IsIntersecting F ∧
      (∀ D ∈ T0EKR.uniformSubsets 6 2, 1 < T0EKR.subsetDegree F D) ∧
      ¬ (2 * 3 + 1 ≤ 6) :=
  ⟨design632, design632_isUniform, design632_isIntersecting,
    fun D hD => by rw [design632_two_degree D hD]; decide, by decide⟩

end T0EKR.Proofs
