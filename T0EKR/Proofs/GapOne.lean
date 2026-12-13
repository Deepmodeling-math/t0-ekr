import T0EKR.Spec
import Mathlib.Data.Fintype.Card

namespace T0EKR.Proofs

/-- If an extension of D by one point meets A and D avoids A, the new point lies in A. -/
private theorem gapOne_extension {n d : ℕ} {A B D : Finset (Fin n)}
    (hD : D.card = d) (hB : B.card = d + 1) (hDB : D ⊆ B)
    (hDA : ∀ z ∈ D, z ∉ A) (hBA : (B ∩ A).Nonempty) :
    ∃ x ∈ A, B = insert x D := by
  have hcard : (B \ D).card = 1 := by
    rw [Finset.card_sdiff_of_subset hDB, hB, hD]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨z, hz⟩ := hBA
  obtain ⟨hzB, hzA⟩ := Finset.mem_inter.mp hz
  have hzx : z ∈ B \ D := Finset.mem_sdiff.mpr ⟨hzB, fun hzD => hDA z hzD hzA⟩
  rw [hx, Finset.mem_singleton] at hzx
  refine ⟨x, hzx ▸ hzA, ?_⟩
  rw [Finset.insert_eq, ← hx, Finset.sdiff_union_of_subset hDB]

/-- Two disjoint d-sets outside a member suffice to find one of degree at most one. -/
theorem exists_subsetDegree_le_one_of_gapOne (n d : ℕ) (F : Finset (Finset (Fin n)))
    (hn : 3 * d + 1 ≤ n) (hu : IsUniformFamily (d + 1) F) (hi : IsIntersecting F) :
    ∃ D : Finset (Fin n), D.card = d ∧ subsetDegree F D ≤ 1 := by
  obtain rfl | ⟨A, hA⟩ := F.eq_empty_or_nonempty
  · have hroom : d ≤ (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_fin]
      omega
    obtain ⟨D, hD⟩ := Finset.powersetCard_nonempty.mpr hroom
    exact ⟨D, (Finset.mem_powersetCard.mp hD).2, by simp [subsetDegree]⟩
  -- Removing A leaves room for both D and E.
  have hroom : 2 * d ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin, hu A hA]
    omega
  have hd : d ≤ (Finset.univ \ A).card := by omega
  obtain ⟨D, hD⟩ := Finset.powersetCard_nonempty.mpr hd
  obtain ⟨hDsub, hDcard⟩ := Finset.mem_powersetCard.mp hD
  have he : d ≤ ((Finset.univ \ A) \ D).card := by
    rw [Finset.card_sdiff_of_subset hDsub, hDcard]
    omega
  obtain ⟨E, hE⟩ := Finset.powersetCard_nonempty.mpr he
  obtain ⟨hEsub, hEcard⟩ := Finset.mem_powersetCard.mp hE
  have hDA : ∀ z ∈ D, z ∉ A := fun _ hz => (Finset.mem_sdiff.mp (hDsub hz)).2
  have hEA : ∀ z ∈ E, z ∉ A := fun _ hz =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hEsub hz)).1).2
  have hED : ∀ z ∈ E, z ∉ D := fun _ hz => (Finset.mem_sdiff.mp (hEsub hz)).2
  by_cases hlow : subsetDegree F E ≤ 1
  · exact ⟨E, hEcard, hlow⟩
  -- Fix an extension of E. Every extension of D must meet it at its extra point y.
  have hpos : 0 < subsetDegree F E := by omega
  unfold subsetDegree at hpos
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
  obtain ⟨hCF, hEC⟩ := Finset.mem_filter.mp hC
  obtain ⟨y, hyA, hCy⟩ :=
    gapOne_extension hEcard (hu C hCF) hEC hEA (hi C hCF A hA)
  have hforced : ∀ B ∈ F, D ⊆ B → B = insert y D := by
    intro B hBF hDB
    obtain ⟨x, hxA, hBx⟩ :=
      gapOne_extension hDcard (hu B hBF) hDB hDA (hi B hBF A hA)
    obtain ⟨z, hz⟩ := hi B hBF C hCF
    rw [hBx, hCy] at hz
    obtain ⟨hzB, hzC⟩ := Finset.mem_inter.mp hz
    have hxy : x = y := by
      rcases Finset.mem_insert.mp hzB with rfl | hzD
      · exact (Finset.mem_insert.mp hzC).resolve_right (fun hxE => hEA _ hxE hxA)
      · rcases Finset.mem_insert.mp hzC with rfl | hzE
        · exact (hDA _ hzD hyA).elim
        · exact (hED _ hzE hzD).elim
    rw [hBx, hxy]
  refine ⟨D, hDcard, ?_⟩
  unfold subsetDegree
  apply Finset.card_le_one.mpr
  intro B hB B' hB'
  obtain ⟨hBF, hDB⟩ := Finset.mem_filter.mp hB
  obtain ⟨hB'F, hDB'⟩ := Finset.mem_filter.mp hB'
  exact (hforced B hBF hDB).trans (hforced B' hB'F hDB').symm

/-- The original degree bound for k = d + 1 under the numerical hypotheses of M5. -/
theorem mainTheorem_gapOne (n k d : ℕ) (F : Finset (Finset (Fin n)))
    (hd : 2 ≤ d) (hk : k = d + 1) (hn : 2 * k + 2 * d - 3 ≤ n)
    (hu : IsUniformFamily k F) (hi : IsIntersecting F) :
    ∃ D : Finset (Fin n), D.card = d ∧
      subsetDegree F D ≤ Nat.choose (n - d - 1) (k - d - 1) := by
  subst k
  rw [show d + 1 - d - 1 = 0 by omega, Nat.choose_zero_right]
  exact exists_subsetDegree_le_one_of_gapOne n d F (by omega) hu hi

/-- The no-high-minimum-degree contradiction of M3 for k = d + 1. -/
theorem M3_noHighMinDDegree_gapOne (n k d : ℕ) (F : Finset (Finset (Fin n)))
    (hd : 2 ≤ d) (hk : k = d + 1) (hn : 2 * k + 2 * d - 3 ≤ n)
    (hu : IsUniformFamily k F) (hi : IsIntersecting F)
    (hhigh : ∀ D ∈ uniformSubsets n d,
      Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D) : False := by
  obtain ⟨D, hD, hlow⟩ := mainTheorem_gapOne n k d F hd hk hn hu hi
  have hmem : D ∈ uniformSubsets n d :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, hD⟩
  exact (Nat.not_lt_of_ge hlow) (hhigh D hmem)

end T0EKR.Proofs
