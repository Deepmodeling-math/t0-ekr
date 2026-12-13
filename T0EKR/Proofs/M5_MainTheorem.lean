import T0EKR.Proofs.M3_DegreeMatrix

namespace T0EKR.Proofs

/-- For any threshold, a witness of degree at most that threshold rules out
strictly larger degrees on every `d`-subset, and conversely. -/
theorem exists_subsetDegree_le_iff_not_forall_lt {n : ℕ}
    (F : Finset (Finset (Fin n))) (d b : ℕ) :
    (∃ D : Finset (Fin n), D.card = d ∧ subsetDegree F D ≤ b) ↔
      ¬ (∀ D ∈ uniformSubsets n d, b < subsetDegree F D) := by
  have mem_iff (D : Finset (Fin n)) : D ∈ uniformSubsets n d ↔ D.card = d := by
    simp [uniformSubsets, Finset.mem_powersetCard]
  constructor
  · rintro ⟨D, hD, hle⟩ hhigh
    exact (not_lt_of_ge hle) (hhigh D ((mem_iff D).mpr hD))
  · intro h
    by_contra hnone
    apply h
    intro D hD
    exact lt_of_not_ge fun hle => hnone ⟨D, (mem_iff D).mp hD, hle⟩

/-- The main statement and the no-high-minimum formulation have identical hypotheses. -/
theorem mainTheoremStatement_iff_noHighMinDDegree :
    T0EKR.MainTheoremStatement ↔ T0EKR.M3_NoHighMinDDegreeProp := by
  constructor
  · intro h n k d F hd hdk hn hF hI
    exact (exists_subsetDegree_le_iff_not_forall_lt F d _).mp (h n k d F hd hdk hn hF hI)
  · intro h n k d F hd hdk hn hF hI
    exact (exists_subsetDegree_le_iff_not_forall_lt F d _).mpr (h n k d F hd hdk hn hF hI)

/-- Assemble the existence statement from the M3 contradiction. -/
theorem M5_reduce : T0EKR.M3_NoHighMinDDegreeProp → T0EKR.MainTheoremStatement :=
  mainTheoremStatement_iff_noHighMinDDegree.mpr

/-- Huang–Zhang, Theorem 1.1, with the full range of parameters. -/
theorem huang_zhang_d_degree_ekr : T0EKR.MainTheoremStatement :=
  M5_reduce m3_no_high_min_d_degree

end T0EKR.Proofs
