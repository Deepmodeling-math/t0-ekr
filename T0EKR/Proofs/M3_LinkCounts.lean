import T0EKR.Spec
import T0EKR.Subproblems
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Card

namespace T0EKR.Proofs

open Finset

/-- Count incidences between the d-sets extending S inside U and the members
of F containing S. Members of F may extend outside U. -/
theorem link_incidence_bound {n k d L : ℕ} {F : Finset (Finset (Fin n))}
    (hu : IsUniformFamily k F) {S U : Finset (Fin n)}
    (hs : S ⊆ U) (hsd : S.card ≤ d)
    (hmin : ∀ D ∈ U.powersetCard d, S ⊆ D → L ≤ subsetDegree F D) :
    Nat.choose (U.card - S.card) (d - S.card) * L ≤
      subsetDegree F S * Nat.choose (k - S.card) (d - S.card) := by
  rw [← card_filter_powersetCard_subset S U d hs hsd]
  unfold subsetDegree at hmin ⊢
  apply Finset.card_mul_le_card_mul (fun D A : Finset (Fin n) => D ⊆ A)
  · intro D hD
    obtain ⟨hDU, hSD⟩ := mem_filter.mp hD
    refine (hmin D hDU hSD).trans (card_le_card ?_)
    intro A hA
    obtain ⟨hAF, hDA⟩ := mem_filter.mp hA
    exact (mem_bipartiteAbove _).mpr ⟨mem_filter.mpr ⟨hAF, hSD.trans hDA⟩, hDA⟩
  · intro A hA
    obtain ⟨hAF, hSA⟩ := mem_filter.mp hA
    have hc := card_filter_powersetCard_subset S A d hSA hsd
    rw [hu A hAF] at hc
    rw [← hc]
    apply card_le_card
    intro D hD
    obtain ⟨hDS, hDA⟩ := (mem_bipartiteBelow _).mp hD
    obtain ⟨hDU, hSD⟩ := mem_filter.mp hDS
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDA, (mem_powersetCard.mp hDU).2⟩, hSD⟩

/-- Each (d-1)-set has this many incidences in its link, including the
integral improvement by one at every extension. -/
theorem high_min_link_bound {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hu : IsUniformFamily k F) (hd : 1 ≤ d)
    (hhigh : ∀ D ∈ uniformSubsets n d,
      Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D)
    {S : Finset (Fin n)} (hs : S.card = d - 1) :
    (n - (d - 1)) * (Nat.choose (n - d - 1) (k - d - 1) + 1) ≤
      subsetDegree F S * (k - (d - 1)) := by
  have h := link_incidence_bound (d := d)
    (L := Nat.choose (n - d - 1) (k - d - 1) + 1)
    hu (subset_univ S) (by omega) (fun D hD _ => hhigh D hD)
  rw [card_fin, hs, show d - (d - 1) = 1 by omega, Nat.choose_one_right,
    Nat.choose_one_right] at h
  exact h

/-- Exact cost of reaching the preceding star threshold. Here a = n-d-1
and b = k-d-1. The last summand is the deficit before rounding. -/
theorem link_star_identity (a b : ℕ) :
    Nat.choose (a + 1) (b + 1) * (b + 2) =
      (a + 2) * Nat.choose a b + Nat.choose a (b + 1) := by
  change Nat.choose (a + 1) (b + 1) * (b + 1 + 1) =
    (a + 1 + 1) * Nat.choose a b + Nat.choose a (b + 1)
  rw [Nat.mul_add, Nat.mul_one, ← Nat.add_one_mul_choose_eq, Nat.add_mul (a + 1) 1,
    Nat.one_mul, Nat.choose_succ_succ', Nat.add_assoc]

/-- In the M3 range the rounded count alone forces strict descent exactly
for b = 0, i.e. k = d+1. This only characterizes the numerical test. -/
theorem link_star_test_iff (a b : ℕ) (ha : 4 ≤ a) (hab : 2 * (b + 1) ≤ a) :
    Nat.choose (a + 1) (b + 1) * (b + 2) <
      (a + 2) * (Nat.choose a b + 1) ↔ b = 0 := by
  rw [link_star_identity, Nat.mul_add, Nat.mul_one]
  suffices htest : Nat.choose a (b + 1) < a + 2 ↔ b = 0 by omega
  constructor
  · intro h
    by_contra hb
    have htwo : a + 2 ≤ Nat.choose a 2 := by
      rw [Nat.choose_two_right]
      have hmul := Nat.mul_le_mul_left a (show 3 ≤ a - 1 by omega)
      omega
    have hmono : ∀ j : ℕ, 2 ≤ j → j ≤ a / 2 → Nat.choose a 2 ≤ Nat.choose a j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih =>
        intro hj'
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact (Nat.not_lt_of_ge (htwo.trans (hmono (b + 1) (by omega) (by omega)))) h
  · intro hb
    rw [hb, Nat.zero_add, Nat.choose_one_right]
    omega

/-- The exact arithmetic obstruction expressed in the original parameters. -/
theorem high_min_link_test_iff {n k d : ℕ} (hd : 3 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    Nat.choose (n - (d - 1) - 1) (k - (d - 1) - 1) * (k - (d - 1)) <
      (n - (d - 1)) * (Nat.choose (n - d - 1) (k - d - 1) + 1) ↔ k = d + 1 := by
  have h := link_star_test_iff (n - d - 1) (k - d - 1) (by omega) (by omega)
  rw [show n - (d - 1) - 1 = n - d - 1 + 1 by omega,
      show k - (d - 1) - 1 = k - d - 1 + 1 by omega,
      show k - (d - 1) = k - d - 1 + 2 by omega,
      show n - (d - 1) = n - d - 1 + 2 by omega, h]
  omega

/-- For k = d+1 the very same family violates the bound at d-1.
Keeping the family unchanged preserves intersection. -/
theorem high_min_descends_of_eq_succ {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hd : 3 ≤ d) (hk : k = d + 1) (hn : 2 * k + 2 * d - 3 ≤ n)
    (hu : IsUniformFamily k F)
    (hhigh : ∀ D ∈ uniformSubsets n d,
      Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D) :
    ∀ S ∈ uniformSubsets n (d - 1),
      Nat.choose (n - (d - 1) - 1) (k - (d - 1) - 1) < subsetDegree F S := by
  intro S hS
  have hcount := high_min_link_bound hu (by omega : 1 ≤ d) hhigh
    (S := S) (mem_powersetCard.mp hS).2
  have ht := (high_min_link_test_iff hd (by omega : d < k) hn).mpr hk
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le ht hcount)

/-- Conditional reduction of the higher-degree branch. It suffices to handle
the base case and the remaining higher degrees with k at least d+2.
The base case is used only for the descent from (k,d) = (4,3). -/
theorem higher_degree_of_gap_two
    (hbase : Subproblems.M3_BaseCaseD2Prop)
    (hgap : ∀ (n k d : ℕ) (F : Finset (Finset (Fin n))),
      3 ≤ d → d + 2 ≤ k → 2 * k + 2 * d - 3 ≤ n →
      IsUniformFamily k F → IsIntersecting F →
      (∀ D ∈ uniformSubsets n d,
        Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D) → False) :
    Subproblems.M3_HigherDegreeProp := by
  intro n k d F hd hdk hn hu hi hhigh
  by_cases hk : k = d + 1
  · have hprev := high_min_descends_of_eq_succ hd hk hn hu hhigh
    by_cases hthree : d = 3
    · rw [show d - 1 = 2 by omega, show n - 2 - 1 = n - 3 by omega,
        show k - 2 - 1 = k - 3 by omega] at hprev
      exact hbase n k F (by omega) (by omega) hu hi hprev
    · exact hgap n k (d - 1) F (by omega) (by omega) (by omega) hu hi hprev
  · exact hgap n k d F hd (by omega) hn hu hi hhigh

/-- High minimum degree forces all d-sets avoiding x to remain covered
after all members through x have been removed. -/
theorem high_min_after_deletion {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hu : IsUniformFamily k F) (hdk : d < k)
    (hhigh : ∀ D ∈ uniformSubsets n d,
      Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D)
    (x : Fin n) (D : Finset (Fin n)) (hD : D.card = d) (hx : x ∉ D) :
    1 ≤ subsetDegree (F.filter (fun A => x ∉ A)) D := by
  have hpos := hhigh D (mem_powersetCard.mpr ⟨subset_univ D, hD⟩)
  by_contra hzero
  have hsub : F.filter (fun A => D ⊆ A) ⊆
      ((univ : Finset (Fin n)).powersetCard k).filter (fun A => insert x D ⊆ A) := by
    intro A hA
    obtain ⟨hAF, hDA⟩ := mem_filter.mp hA
    have hxA : x ∈ A := by
      by_contra hmiss
      apply hzero
      unfold subsetDegree
      apply Finset.card_pos.mpr
      exact ⟨A, mem_filter.mpr ⟨mem_filter.mpr ⟨hAF, hmiss⟩, hDA⟩⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ A, hu A hAF⟩,
      insert_subset_iff.mpr ⟨hxA, hDA⟩⟩
  have hc : (insert x D).card = d + 1 := by rw [card_insert_of_notMem hx, hD]
  have hb := card_le_card hsub
  rw [card_filter_powersetCard_subset (insert x D) univ k (subset_univ _) (by omega),
    card_fin, hc, show n - (d + 1) = n - d - 1 by omega,
    show k - (d + 1) = k - d - 1 by omega] at hb
  exact (Nat.not_lt_of_ge hb) hpos

/-- Quantitative spread in every link. Even after deleting any one vertex
outside S, the surviving members through S must cover all d-extensions. -/
theorem high_min_link_after_deletion {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hu : IsUniformFamily k F) (hdk : d < k)
    (hhigh : ∀ D ∈ uniformSubsets n d,
      Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D)
    {S : Finset (Fin n)} (hs : S.card ≤ d) {x : Fin n} (hx : x ∉ S) :
    Nat.choose (n - 1 - S.card) (d - S.card) ≤
      subsetDegree (F.filter (fun A => x ∉ A)) S * Nat.choose (k - S.card) (d - S.card) := by
  have hu' : IsUniformFamily k (F.filter (fun A => x ∉ A)) :=
    fun A hA => hu A (mem_filter.mp hA).1
  have hsub : S ⊆ univ.erase x := subset_erase.mpr ⟨subset_univ S, hx⟩
  have h := link_incidence_bound (L := 1) hu' hsub hs (by
    intro D hD _
    obtain ⟨hDU, hd⟩ := mem_powersetCard.mp hD
    exact high_min_after_deletion hu hdk hhigh x D hd (subset_erase.mp hDU).2)
  rw [card_erase_of_mem (mem_univ x), card_fin, Nat.mul_one] at h
  exact h

end T0EKR.Proofs
