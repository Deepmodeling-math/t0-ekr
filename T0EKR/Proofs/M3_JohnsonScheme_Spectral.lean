import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import T0EKR.Spec

/-!
# T0EKR.Proofs.M3_JohnsonScheme_Spectral — the Kneser operator on the star filtration (M3.2)

Blueprint `w7/BLUEPRINT_M32.md` §3.1 items 2–3.  Mathlib has no Johnson scheme / Kneser graph
spectral infrastructure, so this file builds the minimal replacement:

* **§1** copies (as `private` re-declarations) the star-family / Wilson-Gram / Kneser-pairing
  counting engine already kernel-verified in `w7/t0m3f/T0EKR/Proofs/M3_JohnsonScheme.lean`
  (branch `feat/t0-m3-f`, commit `cf42532`).
* **§2** packages the two matrices of blueprints §3.1 item 2:
  the star Gram matrix `GramFun n k S T = #(star S ∩ star T) = C(n−|S∪T|, k−|S∪T|)` (or `0` when
  `|S∪T| > k`) and the Kneser pairing `KneserFun n k i S T = ⟨A u_S, u_T⟩`
  `= C(n−2i, k−i)·C(n−k−i, k−i)` for disjoint `i`-sets and `0` otherwise.
* **§3** proves the **engine identity** of the whole spectral route:
  ```
  A u_S = C(n−k−|S|, k−|S|) · Σ_{R ⊆ S} (−1)^{|R|} u_R          (|S| ≤ k)
  ```
  as an identity of functions on the `k`-th layer.  Its `R = S` term has coefficient
  `(−1)^{|S|} C(n−k−|S|, k−|S|)`, and all other terms are supported on *proper* subsets of `S`;
  this is exactly the statement that `A` acts on `F_i / F_{i−1}` as the scalar
  `(−1)^i C(n−k−i, k−i)` — the §0 spectral input of the blueprint.
* **§4** lifts this to the linear-algebra layer: the filtration
  `V i = span{u_S : |S| ≤ i}` (contained in the blueprint's `F_i = span{u_S : |S| = i}`, the
  equality being a binomial fact recorded as a TODO in §5), `A` as a `ℚ`-linear map, invariance
  `A (V i) ≤ V i`, and the "scalar modulo `V (i−1)`" statement.

Everything is `private`: M3.2 is not assembled, and `scripts/verify_pr.py` forbids unregistered
public declarations in `Proofs/`.  No milestone binding is declared.
-/

namespace T0EKR.Proofs

/-! ## 1. Counting engine (copied from `w7/t0m3f`, kernel-verified there) -/

/-- The `i`-star at `S`: all `k`-subsets of `Fin n` containing `S`. -/
private def starFamily (n k : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (T0EKR.uniformSubsets n k).filter (fun A => S ⊆ A)

private theorem mem_starFamily {n k : ℕ} {S A : Finset (Fin n)} :
    A ∈ starFamily n k S ↔ A.card = k ∧ S ⊆ A := by
  simp [starFamily, T0EKR.uniformSubsets, Finset.mem_powersetCard]

private theorem mem_uniformSubsets {n k : ℕ} {A : Finset (Fin n)} :
    A ∈ T0EKR.uniformSubsets n k ↔ A.card = k := by
  simp [T0EKR.uniformSubsets, Finset.mem_powersetCard]

private theorem starFamily_subset_uniformSubsets (n k : ℕ) (S : Finset (Fin n)) :
    starFamily n k S ⊆ T0EKR.uniformSubsets n k :=
  Finset.filter_subset _ _

private theorem card_starFamily {n k : ℕ} {S : Finset (Fin n)} (hSk : S.card ≤ k) :
    (starFamily n k S).card = Nat.choose (n - S.card) (k - S.card) := by
  have h := Finset.card_filter_powersetCard_subset S (Finset.univ : Finset (Fin n)) k
    (Finset.subset_univ S) hSk
  simpa [starFamily, T0EKR.uniformSubsets, Finset.card_univ, Fintype.card_fin] using h

private theorem starFamily_inter_eq (n k : ℕ) (S T : Finset (Fin n)) :
    starFamily n k S ∩ starFamily n k T
      = (T0EKR.uniformSubsets n k).filter (fun A => S ∪ T ⊆ A) := by
  ext A
  rw [Finset.mem_inter, mem_starFamily, mem_starFamily, Finset.mem_filter, mem_uniformSubsets,
    Finset.union_subset_iff]
  tauto

private theorem card_starFamily_inter {n k : ℕ} {S T : Finset (Fin n)}
    (hST : (S ∪ T).card ≤ k) :
    (starFamily n k S ∩ starFamily n k T).card
      = Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) := by
  have h := Finset.card_filter_powersetCard_subset (S ∪ T) (Finset.univ : Finset (Fin n)) k
    (Finset.subset_univ (S ∪ T)) hST
  simpa [starFamily_inter_eq, T0EKR.uniformSubsets, Finset.card_univ, Fintype.card_fin] using h

private theorem card_starFamily_inter_of_card {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) (hST : 2 * i - (S ∩ T).card ≤ k) :
    (starFamily n k S ∩ starFamily n k T).card
      = Nat.choose (n - (2 * i - (S ∩ T).card)) (k - (2 * i - (S ∩ T).card)) := by
  have hcard : (S ∪ T).card = 2 * i - (S ∩ T).card := by
    rw [Finset.card_union, hS, hT]; omega
  rw [card_starFamily_inter (by omega), hcard]

/-- The `B`'s in the star at `T` that are disjoint from a fixed `A` form the star of `T` inside
the complement of `A`. -/
private theorem filter_starFamily_disjoint_eq {n k : ℕ} {A T : Finset (Fin n)}
    (_hAT : Disjoint A T) :
    (starFamily n k T).filter (fun B => Disjoint A B)
      = (((Finset.univ : Finset (Fin n)) \ A).powersetCard k).filter (fun B => T ⊆ B) := by
  ext B
  simp only [Finset.mem_filter, mem_starFamily, Finset.mem_powersetCard, Finset.subset_sdiff,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨⟨hcard, hTB⟩, hAB⟩
    exact ⟨⟨hAB.symm, hcard⟩, hTB⟩
  · rintro ⟨⟨hBA, hcard⟩, hTB⟩
    exact ⟨⟨hcard, hTB⟩, hBA.symm⟩

/-- Number of `B ⊇ T`, `|B| = k`, `B ∩ A = ∅` for a fixed `k`-set `A` disjoint from `T`. -/
private theorem card_filter_starFamily_disjoint {n k : ℕ} {A T : Finset (Fin n)}
    (hAk : A.card = k) (hAT : Disjoint A T) (hTk : T.card ≤ k) :
    ((starFamily n k T).filter (fun B => Disjoint A B)).card
      = Nat.choose (n - k - T.card) (k - T.card) := by
  rw [filter_starFamily_disjoint_eq hAT]
  have hsub : T ⊆ (Finset.univ : Finset (Fin n)) \ A := by
    rw [Finset.subset_sdiff]
    exact ⟨Finset.subset_univ T, hAT.symm⟩
  have h := Finset.card_filter_powersetCard_subset T ((Finset.univ : Finset (Fin n)) \ A) k
    hsub hTk
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ A), hAk, Finset.card_univ,
    Fintype.card_fin]

private theorem filter_starFamily_disjoint_eq' {n k : ℕ} {S T : Finset (Fin n)}
    (_hST : Disjoint S T) :
    (starFamily n k S).filter (fun A => Disjoint A T)
      = (((Finset.univ : Finset (Fin n)) \ T).powersetCard k).filter (fun A => S ⊆ A) := by
  ext A
  simp only [Finset.mem_filter, mem_starFamily, Finset.mem_powersetCard, Finset.subset_sdiff,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨⟨hcard, hSA⟩, hAT⟩
    exact ⟨⟨hAT, hcard⟩, hSA⟩
  · rintro ⟨⟨hTA, hcard⟩, hSA⟩
    exact ⟨⟨hcard, hSA⟩, hTA⟩

private theorem card_filter_starFamily_disjoint_right {n k : ℕ} {S T : Finset (Fin n)}
    (hST : Disjoint S T) (hSk : S.card ≤ k) :
    ((starFamily n k S).filter (fun A => Disjoint A T)).card
      = Nat.choose (n - (S ∪ T).card) (k - S.card) := by
  rw [filter_starFamily_disjoint_eq' hST]
  have hsub : S ⊆ (Finset.univ : Finset (Fin n)) \ T := by
    rw [Finset.subset_sdiff]
    exact ⟨Finset.subset_univ S, hST⟩
  have h := Finset.card_filter_powersetCard_subset S ((Finset.univ : Finset (Fin n)) \ T) k
    hsub hSk
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hST]
  congr 1
  omega

/-- Ordered pairs of `k`-sets `(A, B)` with `S ⊆ A`, `T ⊆ B` and `A ∩ B = ∅`. -/
private def starPairs (n k : ℕ) (S T : Finset (Fin n)) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((starFamily n k S).product (starFamily n k T)).filter (fun p => Disjoint p.1 p.2)

private theorem card_starPairs {n k : ℕ} {S T : Finset (Fin n)}
    (hST : Disjoint S T) (hSk : S.card ≤ k) (hTk : T.card ≤ k) :
    (starPairs n k S T).card
      = Nat.choose (n - (S ∪ T).card) (k - S.card)
          * Nat.choose (n - k - T.card) (k - T.card) := by
  unfold starPairs
  rw [Finset.card_filter]
  trans ∑ A ∈ starFamily n k S, ∑ B ∈ starFamily n k T, (if Disjoint A B then (1 : ℕ) else 0)
  · exact Finset.sum_product _ _ _
  have hinner : ∀ A ∈ starFamily n k S,
      (∑ B ∈ starFamily n k T, (if Disjoint A B then (1 : ℕ) else 0))
        = if Disjoint A T then Nat.choose (n - k - T.card) (k - T.card) else 0 := by
    intro A hA
    have hAk : A.card = k := (mem_starFamily.mp hA).1
    by_cases hAT : Disjoint A T
    · rw [ite_eq_left hAT, ← Finset.card_filter]
      exact card_filter_starFamily_disjoint hAk hAT hTk
    · rw [ite_eq_right hAT, ← Finset.card_filter, Finset.card_eq_zero]
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro B hB
      rw [Finset.mem_filter, mem_starFamily] at hB
      exact hAT (hB.2.mono_right hB.1.2)
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, card_filter_starFamily_disjoint_right hST hSk]
  simp

private theorem card_starPairs_of_card {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) (hST : Disjoint S T) (hik : i ≤ k) :
    (starPairs n k S T).card
      = Nat.choose (n - 2 * i) (k - i) * Nat.choose (n - k - i) (k - i) := by
  rw [card_starPairs hST (by omega) (by omega), Finset.card_union_of_disjoint hST, hS, hT]
  have h2 : i + i = 2 * i := by omega
  rw [h2]

private theorem starPairs_eq_empty_of_not_disjoint {n k : ℕ} {S T : Finset (Fin n)}
    (h : ¬ Disjoint S T) : starPairs n k S T = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro p hp
  rw [starPairs, Finset.mem_filter] at hp
  obtain ⟨hp1, hdisj⟩ := hp
  have hSA : S ⊆ p.1 := (mem_starFamily.mp (Finset.mem_product.mp hp1).1).2
  have hTB : T ⊆ p.2 := (mem_starFamily.mp (Finset.mem_product.mp hp1).2).2
  obtain ⟨x, hx⟩ := Finset.not_disjoint_iff.mp h
  exact Finset.disjoint_left.mp hdisj (hSA hx.1) (hTB hx.2)

private theorem card_starPairs_of_not_disjoint {n k : ℕ} {S T : Finset (Fin n)}
    (h : ¬ Disjoint S T) : (starPairs n k S T).card = 0 := by
  rw [starPairs_eq_empty_of_not_disjoint h, Finset.card_empty]

/-! ## 2. The two explicit matrices: star Gram `G_i` and Kneser pairing `M_i`

Blueprint §3.1 item 2 asks for the two matrices of `A` in the star basis `{u_S : |S| = i}`:
the Gram matrix `G_i(S,T) = ⟨u_S, u_T⟩` and the "pairing" `M_i(S,T) = ⟨A u_S, u_T⟩`.
Both are *explicit* functions of `S` and `T` alone (distance-regularity), which is what makes the
Johnson scheme tractable without general association-scheme theory. -/

/-- The star Gram matrix entry: `#(star S ∩ star T)` as an explicit binomial.
It is `C(n − |S∪T|, k − |S∪T|)` when `|S ∪ T| ≤ k` and `0` otherwise (no `k`-set can contain
`S ∪ T`), so the honest definition needs the case split — see `card_starFamily_inter`. -/
private def GramFun (n k : ℕ) (S T : Finset (Fin n)) : ℕ :=
  if (S ∪ T).card ≤ k then Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) else 0

/-- **§3.1 item 1 / the Gram matrix, in full generality (both regimes).** -/
private theorem card_starFamily_inter_eq_GramFun {n k : ℕ} {S T : Finset (Fin n)} :
    (starFamily n k S ∩ starFamily n k T).card = GramFun n k S T := by
  rw [GramFun]
  by_cases hST : (S ∪ T).card ≤ k
  · rw [ite_eq_left hST]; exact card_starFamily_inter hST
  · rw [ite_eq_right hST, Finset.card_eq_zero]
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro A hA
    rw [Finset.mem_inter, mem_starFamily, mem_starFamily] at hA
    exact hST (Finset.card_le_card (Finset.union_subset hA.1.2 hA.2.2) |>.trans_eq hA.1.1)

/-- Distance-regularity of the Gram matrix: for two `i`-sets the entry depends only on
`|S ∩ T|` (through `|S ∪ T| = 2i − |S ∩ T|`). -/
private theorem GramFun_of_card {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) (hST : 2 * i - (S ∩ T).card ≤ k) :
    GramFun n k S T = Nat.choose (n - (2 * i - (S ∩ T).card)) (k - (2 * i - (S ∩ T).card)) := by
  have hcard : (S ∪ T).card = 2 * i - (S ∩ T).card := by
    rw [Finset.card_union, hS, hT]; omega
  rw [GramFun, ite_eq_left (by omega), hcard]

/-- The Kneser pairing matrix entry `M_i(S,T) = ⟨A u_S, u_T⟩` for `i`-sets: the explicit
`C(n − 2i, k − i)·C(n − k − i, k − i)` when `S` and `T` are disjoint, and `0` otherwise.
The `0` branch is what makes `M_i` "triangular" in the association-scheme sense. -/
private def KneserFun (n k i : ℕ) (S T : Finset (Fin n)) : ℕ :=
  if Disjoint S T then Nat.choose (n - 2 * i) (k - i) * Nat.choose (n - k - i) (k - i) else 0

/-- **§3.1 item 2, matrix entries.**  The Kneser pairing `⟨A u_S, u_T⟩` in the star basis of `F_i`
is the explicit function `KneserFun n k i`. -/
private theorem card_starPairs_eq_KneserFun {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) (hik : i ≤ k) :
    (starPairs n k S T).card = KneserFun n k i S T := by
  rw [KneserFun]
  by_cases hST : Disjoint S T
  · rw [ite_eq_left hST]; exact card_starPairs_of_card hS hT hST hik
  · rw [ite_eq_right hST]; exact card_starPairs_of_not_disjoint hST

/-- The diagonal of the Kneser pairing vanishes: `A` has zero diagonal in the *pointwise*
`k`-set basis, and in the star basis `⟨A u_S, u_S⟩ = 0` because a `k`-set is not disjoint from
itself (`S ≠ ∅`).  Recorded for the diagonal case of `KneserFun`. -/
private theorem KneserFun_self_eq_zero {n k i : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    KneserFun n k i S S = 0 := by
  rw [KneserFun, ite_eq_right]
  exact fun h => Finset.Nonempty.ne_empty hS ((Finset.disjoint_self_iff_empty S).mp h)

/-! ## 3. The engine identity: `A u_S = C(n−k−|S|, k−|S|) · Σ_{R ⊆ S} (−1)^{|R|} u_R`

This is the heart of blueprint §3.1 item 2.  The pointwise reason is pleasingly simple:
`u_S = ∏_{s∈S} x_s` in the coordinate functions `x_i(B) = 1_{i ∈ B}` of the `k`-th layer, and
`(A u_S)(B) = #k-sets containing S and disjoint from B` is a *constant* `C(n−k−|S|, k−|S|)`
whenever `S ∩ B = ∅` and `0` otherwise; the "otherwise" is exactly
`Σ_{R⊆S}(−1)^{|R|} u_R = ∏_{s∈S}(1 − x_s)`. -/

/-- The star indicator as a function on the `k`-th layer (`u_S`). -/
private def starFun (n k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) → ℚ :=
  fun B => if B ∈ starFamily n k S then 1 else 0

/-- `u_S` vanishes off the `k`-th layer. -/
private theorem starFun_eq_zero_of_card_ne {n k : ℕ} {S B : Finset (Fin n)} (hB : B.card ≠ k) :
    starFun n k S B = 0 := by
  rw [starFun]
  exact ite_eq_right (fun h => hB (mem_starFamily.mp h).1)

/-- `u_S` on the `k`-th layer is the indicator of `S ⊆ ·`. -/
private theorem starFun_eq_ite {n k : ℕ} {S B : Finset (Fin n)} (hB : B.card = k) :
    starFun n k S B = if S ⊆ B then 1 else 0 := by
  rw [starFun]
  by_cases h : S ⊆ B <;> simp [mem_starFamily, hB, h]

/-- The Kneser operator `A` on functions of the `k`-th layer:
`(A f)(B) = Σ_{A : |A| = k, A ∩ B = ∅} f A`. -/
private def kneserOp (n k : ℕ) (f : Finset (Fin n) → ℚ) : Finset (Fin n) → ℚ :=
  fun B => if B.card = k then
    ∑ A ∈ (T0EKR.uniformSubsets n k).filter (fun A => Disjoint A B), f A else 0

/-- Filtering the star at `S` by "disjoint from `B`" is filtering the `k`-th layer by both
conditions — the "`S ⊆ ·` and `· ∩ B = ∅`" bookkeeping. -/
private theorem filter_starFamily_eq_filter_uniformSubsets (n k : ℕ) (S B : Finset (Fin n)) :
    (starFamily n k S).filter (fun A => Disjoint A B)
      = (T0EKR.uniformSubsets n k).filter (fun A => Disjoint A B ∧ S ⊆ A) := by
  ext A
  simp only [Finset.mem_filter, starFamily]
  constructor
  · rintro ⟨⟨hA, hS⟩, hd⟩
    exact ⟨hA, hd, hS⟩
  · rintro ⟨hA, hd, hS⟩
    exact ⟨⟨hA, hS⟩, hd⟩

/-- Summing `u_S` over a set of `k`-sets counts those containing `S`. -/
private theorem sum_starFun_of_card {n k : ℕ} {S : Finset (Fin n)}
    {X : Finset (Finset (Fin n))} (hX : ∀ A ∈ X, A.card = k) :
    (∑ A ∈ X, starFun n k S A) = ((X.filter (fun A => S ⊆ A)).card : ℚ) := by
  have h1 : (∑ A ∈ X, starFun n k S A) = ∑ A ∈ X, (if S ⊆ A then (1 : ℚ) else 0) :=
    Finset.sum_congr rfl fun A hA => starFun_eq_ite (hX A hA)
  rw [h1, Finset.sum_boole]

/-- The action on a star indicator is the number of `k`-sets containing `S` and avoiding `B`. -/
private theorem kneserOp_starFun_apply {n k : ℕ} {S B : Finset (Fin n)} (hB : B.card = k) :
    kneserOp n k (starFun n k S) B
      = ((starFamily n k S).filter (fun A => Disjoint A B)).card := by
  rw [kneserOp]
  split_ifs
  rw [sum_starFun_of_card (fun A hA => mem_uniformSubsets.mp (Finset.mem_filter.mp hA).1)]
  rw [Finset.filter_filter, ← filter_starFamily_eq_filter_uniformSubsets]

/-- Alternating sum of binomial coefficients over the powerset, in `ℚ`: `(1 − 1)^{|x|}`. -/
private theorem sum_powerset_neg_one_pow_card_rat {α : Type*} [DecidableEq α] {x : Finset α} :
    (∑ m ∈ x.powerset, (-1 : ℚ) ^ m.card) = if x = ∅ then 1 else 0 := by
  have hcast : ((∑ m ∈ x.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℚ)
      = ∑ m ∈ x.powerset, (-1 : ℚ) ^ m.card := by
    push_cast
    rfl
  rw [← hcast, Finset.sum_powerset_neg_one_pow_card]
  by_cases hx : x = ∅ <;> simp [hx]

/-- The same sum restricted to the subsets of a fixed set `B` — the "`∏(1 − x_s)`" form.
This is the vanishing/nonvanishing dichotomy that drives the identity below. -/
private theorem sum_powerset_filter_subset_neg_one_pow_card {n : ℕ} {S B : Finset (Fin n)} :
    (∑ R ∈ S.powerset.filter (fun R => R ⊆ B), (-1 : ℚ) ^ R.card)
      = if Disjoint S B then 1 else 0 := by
  have hfilter : S.powerset.filter (fun R => R ⊆ B) = (S ∩ B).powerset := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hR, hRB⟩ x hx
      exact Finset.mem_inter.mpr ⟨hR hx, hRB hx⟩
    · intro hR
      exact ⟨fun x hx => (Finset.mem_inter.mp (hR hx)).1,
        fun x hx => (Finset.mem_inter.mp (hR hx)).2⟩
  rw [hfilter, sum_powerset_neg_one_pow_card_rat]
  by_cases h : S ∩ B = ∅
  · rw [ite_eq_left h, ite_eq_left (Finset.disjoint_iff_inter_eq_empty.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hd => h (Finset.disjoint_iff_inter_eq_empty.mp hd))]

/-- The `Σ_{R ⊆ S} (−1)^{|R|} u_R` combination, evaluated on the `k`-th layer, is the indicator
of `S ∩ B = ∅`. -/
private theorem sum_powerset_starFun_apply {n k : ℕ} {S B : Finset (Fin n)} (hB : B.card = k) :
    (∑ R ∈ S.powerset, (-1 : ℚ) ^ R.card * starFun n k R B)
      = if Disjoint S B then 1 else 0 := by
  have hstep : (∑ R ∈ S.powerset, (-1 : ℚ) ^ R.card * starFun n k R B)
      = ∑ R ∈ S.powerset.filter (fun R => R ⊆ B), (-1 : ℚ) ^ R.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [starFun_eq_ite hB]
    by_cases h : R ⊆ B <;> simp [h]
  rw [hstep, sum_powerset_filter_subset_neg_one_pow_card]

/-- Evaluation of the coefficient-weighted star sum at a point. -/
private theorem sum_smul_starFun_apply {n k : ℕ} {S B : Finset (Fin n)} {c : ℚ} :
    (∑ R ∈ S.powerset, (c * (-1 : ℚ) ^ R.card) • starFun n k R) B
      = c * ∑ R ∈ S.powerset, (-1 : ℚ) ^ R.card * starFun n k R B := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **The engine identity (function form).**
For `|S| ≤ k`,
`A u_S = C(n−k−|S|, k−|S|) · Σ_{R ⊆ S} (−1)^{|R|} u_R`.
The coefficient of `u_S` is `(−1)^{|S|} C(n−k−|S|, k−|S|)`, and every other term is supported on a
*proper* subset of `S`, i.e. lies in `F_{|S|−1}`; this is exactly the statement that `A` acts on
`F_i / F_{i−1}` as the scalar `(−1)^i C(n−k−i, k−i)` (blueprint §0). -/
private theorem kneserOp_starFun {n k : ℕ} {S : Finset (Fin n)} (hSk : S.card ≤ k) :
    kneserOp n k (starFun n k S)
      = ∑ R ∈ S.powerset,
          ((Nat.choose (n - k - S.card) (k - S.card) : ℚ) * (-1 : ℚ) ^ R.card) •
            starFun n k R := by
  funext B
  by_cases hB : B.card = k
  · rw [kneserOp_starFun_apply hB, sum_smul_starFun_apply, sum_powerset_starFun_apply hB]
    by_cases hd : Disjoint S B
    · rw [ite_eq_left hd, mul_one, card_filter_starFamily_disjoint_right hd hSk]
      congr 1
      have h1 : n - (S ∪ B).card = n - k - S.card := by
        rw [Finset.card_union_of_disjoint hd, hB]; omega
      rw [h1]
    · rw [ite_eq_right hd, mul_zero]
      have hempty : (starFamily n k S).filter (fun A => Disjoint A B) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun A hA => ?_
        rw [Finset.mem_filter, mem_starFamily] at hA
        exact hd (hA.2.mono_left hA.1.2)
      rw [hempty]
      norm_num
  · have hzero : kneserOp n k (starFun n k S) B = 0 := by
      rw [kneserOp]
      exact ite_eq_right hB
    rw [hzero, sum_smul_starFun_apply]
    have hsum : (∑ R ∈ S.powerset, (-1 : ℚ) ^ R.card * starFun n k R B) = 0 :=
      Finset.sum_eq_zero fun R _ => by
        rw [starFun_eq_zero_of_card_ne hB, mul_zero]
    rw [hsum, mul_zero]

/-! ## 4. The linear-algebra layer: the star filtration and `A`-invariance

`V i := span{u_S : |S| ≤ i}` is the blueprint's `F_i` (see §5 for the equality with
`span{u_S : |S| = i}`).  The engine identity immediately gives `A (V i) ≤ V i`, since `A u_S`
expands in the `u_R` with `R ⊆ S`, hence `|R| ≤ |S| ≤ i`.

We deliberately use the *honest, easy-to-maintain* definition with `|S| ≤ i`: it makes
`V i ≤ V (i+1)` and `A u_S ∈ V i` literal consequences rather than facts needing a binomial
inversion (which is the `Nat.choose` bookkeeping for the "`= i`" version, TODO §5). -/

/-- The star filtration `V i = span{u_S : |S| ≤ i}` inside the `ℚ`-vector space of functions. -/
private def starFiltration (n k i : ℕ) : Submodule ℚ (Finset (Fin n) → ℚ) :=
  Submodule.span ℚ (Set.range (fun S : {S : Finset (Fin n) // S.card ≤ i} => starFun n k S.1))

private theorem starFun_mem_filtration {n k i : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ i) :
    starFun n k S ∈ starFiltration n k i :=
  Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩

/-- The filtration is increasing. -/
private theorem starFiltration_mono {n k i j : ℕ} (h : i ≤ j) :
    starFiltration n k i ≤ starFiltration n k j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  exact starFun_mem_filtration (hS.trans h)

/-- `A` is `ℚ`-linear on the function space of the `k`-th layer. -/
private def kneserLM (n k : ℕ) : (Finset (Fin n) → ℚ) →ₗ[ℚ] (Finset (Fin n) → ℚ) where
  toFun := kneserOp n k
  map_add' f g := by
    funext B
    simp only [kneserOp, Pi.add_apply]
    split_ifs
    · rw [Finset.sum_add_distrib]
    · ring
  map_smul' c f := by
    funext B
    simp only [kneserOp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finset.mul_sum]
    · ring

/-- **`A`-invariance of the star filtration.**  `A u_S` is a `ℚ`-combination of `u_R` with
`R ⊆ S`, so it stays in `V |S| ≤ V i`. -/
private theorem kneserLM_starFun_mem {n k i : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ i)
    (hik : i ≤ k) :
    kneserLM n k (starFun n k S) ∈ starFiltration n k i := by
  show kneserOp n k (starFun n k S) ∈ starFiltration n k i
  rw [kneserOp_starFun (hS.trans hik)]
  refine Submodule.sum_mem _ fun R hR => Submodule.smul_mem _ _ ?_
  refine starFun_mem_filtration ?_
  rw [Finset.mem_powerset] at hR
  exact (Finset.card_le_card hR).trans hS

/-- **`A`-invariance in span form**: every element of `V i` is mapped into `V i` by `A`
(the `≤` statement of blueprint §3.1 item 2). -/
private theorem kneserLM_filtration_le {n k i : ℕ} (hik : i ≤ k) :
    starFiltration n k i ≤ (starFiltration n k i).comap (kneserLM n k) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  exact Submodule.mem_comap.mpr (kneserLM_starFun_mem hS hik)

/-- **The scalar statement, modulo the previous layer** (the final form of blueprint §3.1 item 2).
For `|S| ≤ k` the difference between `A u_S` and the scalar multiple
`(−1)^{|S|} C(n−k−|S|, k−|S|) · u_S` is a combination of the `u_R` with `R ⊊ S`, hence lies in
`V (|S| − 1)`.  So `A` acts on the quotient `V i / V (i−1)` by the scalar
`(−1)^i C(n−k−i, k−i)`, which is exactly the eigenvalue statement of blueprint §0. -/
private theorem kneserOp_starFun_sub_smul_mem {n k : ℕ} {S : Finset (Fin n)} (hSk : S.card ≤ k) :
    kneserOp n k (starFun n k S)
        - (((-1 : ℚ) ^ S.card) * (Nat.choose (n - k - S.card) (k - S.card) : ℚ)) •
            starFun n k S
      ∈ starFiltration n k (S.card - 1) := by
  rw [kneserOp_starFun hSk]
  have hsingle : S.powerset.filter (fun R => R = S) = {S} := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · rintro rfl
      exact ⟨fun _ hx => hx, rfl⟩
  have hsplit : (∑ R ∈ S.powerset,
        ((Nat.choose (n - k - S.card) (k - S.card) : ℚ) * (-1 : ℚ) ^ R.card) •
          starFun n k R)
      = (((-1 : ℚ) ^ S.card) * (Nat.choose (n - k - S.card) (k - S.card) : ℚ)) •
          starFun n k S
        + ∑ R ∈ S.powerset.filter (fun R => R ≠ S),
            ((Nat.choose (n - k - S.card) (k - S.card) : ℚ) * (-1 : ℚ) ^ R.card) •
              starFun n k R := by
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun R => R = S)]
    rw [hsingle]
    simp only [Finset.sum_singleton]
    rw [mul_comm]
  rw [hsplit, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun R hR => Submodule.smul_mem _ _ ?_
  refine starFun_mem_filtration ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hR
  have hle : R.card ≤ S.card := Finset.card_le_card hR.1
  have hne : R.card ≠ S.card :=
    fun hc => hR.2 (Finset.eq_of_subset_of_card_le hR.1 (by omega))
  omega

/-! ## 5. Gap note (NOT proved here)

* **Equality of the two filtrations.**  `starFiltration n k i` is `span{u_S : |S| ≤ i}`, while the
  blueprint's `F_i` is `span{u_S : |S| = i}`.  They coincide when `k ≥ i`, because on the `k`-th
  layer `Σ_{|S| = i} u_S = C(k, i) · u_∅` and `Σ_{S ∋ a, |S| = i} u_S = C(k−1, i−1) · u_a`; the
  division by those (nonzero) binomials needs `0 < C(k−1,i−1)`.  TODO:
  `starFiltration n k i = Submodule.span ℚ (Set.range (fun S : {S // S.card = i} => starFun n k S.1))`
  for `i ≤ k`.  Bookkeeping, not mathematics.
* **The scalar statement modulo the previous layer** is DONE: see
  `kneserOp_starFun_sub_smul_mem` in §4 (it is the §5 item listed by the previous wave as a TODO).
  What is still missing to state it in the blueprint's own words is only the identification
  `V i = span{u_S : |S| = i}` (the previous bullet), i.e. `A` on `F_i/F_{i−1}` rather than on
  `V i/V (i−1)`.
* **Not attempted here:** Lemma A.1 (eigenvalues of `W_{i,k}^T W_{i,k}` on `E_j`) and Lemma A.2
  (the binomial identity `Σ (−1)^i C(k−i,d−i)² ⋯`), i.e. blueprint §3.1 items 3–4, and hence the
  numerical `‖h_j‖²` form of Lemmas 3.2/3.3.  With the engine identity, `E_i` can alternatively be
  defined as `ker (A − λ_i)` on `V i` (i.e. `V i ⊓ (A − λ_i)⁻¹ V (i−1)`), which avoids
  Gram–Schmidt and orthogonal projections altogether.
-/

end T0EKR.Proofs
