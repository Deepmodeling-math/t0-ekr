import T0EKR.Spec

/-!
# T0EKR.Suggested — Milestone Targets (Reference Stubs Only)

Inspired by the Tau Ceti Roadmap + Suggested pattern.
This file lists the target theorem signatures corresponding to `ROADMAP.md` (`M1`–`M5`).

IMPORTANT:
- `sorry` is ONLY allowed in this specification stub file.
- `T0EKR.Suggested` is NOT imported by `T0EKR.lean`.
- Contributors and agents MUST implement 0-`sorry` proofs in `T0EKR/Proofs/M*.lean`
  and import their completed module in `T0EKR.lean`.
- Proof PRs MUST NOT modify `T0EKR/Spec.lean` or `T0EKR/Suggested.lean`.
-/

namespace T0EKR.Suggested

/-- **M1.1**: Double counting of `d`-subset degrees in a `k`-uniform family. -/
theorem m1_double_counting : M1_DoubleCountingProp := by
  sorry

/-- **M1.2**: Trivial upper bound `subsetDegree F D ≤ Nat.choose (n - d) (k - d)`. -/
theorem m1_degree_upper_bound : M1_DegreeUpperBoundProp := by
  sorry

/-- **M2**: Classic EKR / Kneser `KG(n, k)` independence bound via spectral method. -/
theorem m2_kneser_independence : M2_KneserIndependenceProp := by
  sorry

/--
**M3**: Spectral / pseudo-adjacency operator bridge (open helper interface).
Implement the Huang–Zhang weighted pseudo-adjacency matrix on `KG(n, k)` (connecting
minimum `d`-degree lower bounds to the eigenspace decomposition of the Johnson scheme)
in `T0EKR/Proofs/M3_DegreeMatrix.lean`.

If `F` is a `k`-uniform intersecting family where EVERY `d`-subset has degree strictly
greater than `Nat.choose (n - d - 1) (k - d - 1)`, derive a contradiction (or an upper
bound that clashes with M4).
-/
theorem m3_no_high_min_d_degree
    (n k d : ℕ) (F : Finset (Finset (Fin n)))
    (hd : 2 ≤ d) (hdk : d < k) (hn : 2 * k + 2 * d - 3 ≤ n)
    (hunif : IsUniformFamily k F) (hint : IsIntersecting F)
    (hmin : ∀ D ∈ uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D) :
    False := by
  sorry

/-- **M4**: Technical binomial inequalities needed for the Huang–Zhang spectral bound. -/
theorem m4_binomial_bounds : M4_BinomialBoundsProp := by
  sorry

/-- **M5 (Main Theorem)**: Huang–Zhang `d`-degree Erdős–Ko–Rado Theorem (arXiv:2407.14091). -/
theorem huang_zhang_d_degree_ekr : MainTheoremStatement := by
  sorry

end T0EKR.Suggested
