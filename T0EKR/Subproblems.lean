import T0EKR.Spec

/-!
# T0EKR.Subproblems — Maintainer-Protected Subproblem Registry (DO NOT MODIFY IN PROOF PRs)

This file defines frozen, `sorry`-free subproblem propositions (`Prop`) approved by
maintainers for decomposition reductions (`Mx_reduce`) in `Deepmodeling-math/t0-ekr`.

Security Policy (P1 Anti-Cheat):
- Proof and reduction PRs MUST NOT define ad-hoc subproblems in `T0EKR/Proofs/` and
  register them as reduction `children` in `roadmap.json`.
- Every `child` listed in `roadmap.json` under `milestones[*].reductions[*].children`
  must be pre-registered in `scripts/subproblems.json`, verified by SHA-256 in
  `scripts/spec_checksums.json`, and definitionally matched (`rfl`) in Lean 4 against
  this protected file (or an authorized upstream milestone target in `T0EKR/Spec.lean`).
- To propose new decomposition subproblems, open a dedicated proposal Issue / PR for
  maintainer review; once approved, maintainers add the subproblem here and regenerate
  `scripts/spec_checksums.json`.
-/

namespace T0EKR.Subproblems

/--
**M1.1 Subproblem (Double-Counting Summation Order Swap)**:
Summing `subsetDegree F D` over all `d`-subsets `D` equals summing over `A ∈ F` the
number of `d`-subsets contained in `A`.
-/
def M1_DoubleCounting_FiberSwapProp : Prop :=
  ∀ (n d : ℕ) (F : Finset (Finset (Fin n))),
    ∑ D ∈ T0EKR.uniformSubsets n d, T0EKR.subsetDegree F D =
      ∑ A ∈ F, ((T0EKR.uniformSubsets n d).filter (fun D => D ⊆ A)).card

/--
**M1.2 Subproblem (Per-Set `d`-Subset Count)**:
Any `k`-element subset `A ⊆ Fin n` contains exactly `Nat.choose k d` `d`-subsets.
-/
def M1_DoubleCounting_SubsetCountProp : Prop :=
  ∀ (n k d : ℕ) (A : Finset (Fin n)),
    A.card = k →
    ((T0EKR.uniformSubsets n d).filter (fun D => D ⊆ A)).card = Nat.choose k d

/--
**M3.1 Subproblem (Base Case `d = 2` No High Minimum 2-Degree Contradiction)**:
The `d = 2` case of `M3_NoHighMinDDegreeProp` (`k > 2`, `n ≥ 2k + 1`).
-/
def M3_BaseCaseD2Prop : Prop :=
  ∀ (n k : ℕ) (F : Finset (Finset (Fin n))),
    2 < k →
    2 * k + 1 ≤ n →
    T0EKR.IsUniformFamily k F →
    T0EKR.IsIntersecting F →
    (∀ D ∈ T0EKR.uniformSubsets n 2, Nat.choose (n - 3) (k - 3) < T0EKR.subsetDegree F D) →
    False

/--
**M3.2 Subproblem (Higher Degree `d ≥ 3` No High Minimum `d`-Degree Contradiction)**:
The `d ≥ 3` case of `M3_NoHighMinDDegreeProp` (`3 ≤ d < k`, `n ≥ 2k + 2d - 3`).
-/
def M3_HigherDegreeProp : Prop :=
  ∀ (n k d : ℕ) (F : Finset (Finset (Fin n))),
    3 ≤ d →
    d < k →
    2 * k + 2 * d - 3 ≤ n →
    T0EKR.IsUniformFamily k F →
    T0EKR.IsIntersecting F →
    (∀ D ∈ T0EKR.uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1) < T0EKR.subsetDegree F D) →
    False

end T0EKR.Subproblems
