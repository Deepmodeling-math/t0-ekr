import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import T0EKR.Spec

/-!
# T0EKR.Proofs.M3_JohnsonScheme — star families and the Wilson Gram formula (M3.2 probe)

Blueprint `w7/BLUEPRINT_M32.md` §3.1 lists the four ingredients needed to build the
Johnson-scheme / Kneser spectral engine that Mathlib lacks.  This file implements the star-family /
Wilson-Gram half of item 1 (and some of item 2), kernel-checked:

1. **star families** `starFamily n k S = {A : |A| = k, S ⊆ A}` and their basic combinatorics;
2. **Wilson's formula / the Gram matrix of the stars**, in *cardinality* form
   `#(starFamily n k S ∩ starFamily n k T) = C(n - |S ∪ T|, k - |S ∪ T|)` (valid when
   `|S ∪ T| ≤ k`, which is exactly the range in which the star intersection is non-empty; for
   `|S ∪ T| > k` the intersection is empty while `C(·, 0) = 1`, so the hypothesis is genuine), and
   upgraded in §4 to the honest **inner-product** form `⟨u_S, u_T⟩ = C(n - |S ∪ T|, k - |S ∪ T|)`
   with `‖u_S‖² = C(n - i, k - i)`, together with the explicit Gram matrix, its positive
   semidefiniteness, and the star-filtration relation `span{u_S : |S| ≤ i} = span{u_S : |S| = i}`;
3. the **Kneser pairing** `⟨A u_S, u_T⟩` (the `M_i` of blueprint §3.1 item 2), counted exactly;
4. the **no-go witness** `stars_dependent_four_three_two`, pinning `i + k ≤ n` as the exact
   hypothesis needed for the level-`i` stars to be linearly independent (`dim F_i = C(n,i)`).

Everything here is `private`: M3.2 is not yet assembled, and `scripts/verify_pr.py` forbids
unregistered public declarations in `Proofs/`.  No milestone binding is declared.
-/

namespace T0EKR.Proofs

/-! ## 1. Star families -/

/-- The `i`-star at `S` (with `|S| = i`): all `k`-subsets of `Fin n` containing `S`.
This is the support of the Kneser indicator vector `u_S`. -/
private def starFamily (n k : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (T0EKR.uniformSubsets n k).filter (fun A => S ⊆ A)

/-- Membership in a star family: `A` lies in the star at `S` iff `A` is `k`-uniform and `S ⊆ A`. -/
private theorem mem_starFamily {n k : ℕ} {S A : Finset (Fin n)} :
    A ∈ starFamily n k S ↔ A.card = k ∧ S ⊆ A := by
  simp [starFamily, T0EKR.uniformSubsets, Finset.mem_powersetCard]

/-- Membership in `uniformSubsets n k` is exactly `k`-uniformity. -/
private theorem mem_uniformSubsets {n k : ℕ} {A : Finset (Fin n)} :
    A ∈ T0EKR.uniformSubsets n k ↔ A.card = k := by
  simp [T0EKR.uniformSubsets, Finset.mem_powersetCard]

/-- A star family is contained in the corresponding uniform layer. -/
private theorem starFamily_subset_uniformSubsets (n k : ℕ) (S : Finset (Fin n)) :
    starFamily n k S ⊆ T0EKR.uniformSubsets n k :=
  Finset.filter_subset _ _

/-- The star family is exactly the subsets of the uniform layer containing `S`, as a filter. -/
private theorem starFamily_eq_filter (n k : ℕ) (S : Finset (Fin n)) :
    starFamily n k S =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => S ⊆ A) := rfl

/-- **Star cardinality (Wilson's formula in the diagonal case).**
`#(starFamily n k S) = C(n - |S|, k - |S|)` when `|S| ≤ k`. -/
private theorem card_starFamily {n k : ℕ} {S : Finset (Fin n)} (hSk : S.card ≤ k) :
    (starFamily n k S).card = Nat.choose (n - S.card) (k - S.card) := by
  have h := Finset.card_filter_powersetCard_subset S (Finset.univ : Finset (Fin n)) k
    (Finset.subset_univ S) hSk
  simpa [starFamily_eq_filter, Finset.card_univ, Fintype.card_fin] using h

/-! ## 2. Wilson's formula (the star Gram matrix / the M3.2 probe) -/

/-- Intersecting two stars intersects the two containment filters. -/
private theorem starFamily_inter_eq (n k : ℕ) (S T : Finset (Fin n)) :
    starFamily n k S ∩ starFamily n k T
      = (T0EKR.uniformSubsets n k).filter (fun A => S ∪ T ⊆ A) := by
  ext A
  rw [Finset.mem_inter, mem_starFamily, mem_starFamily, Finset.mem_filter, mem_uniformSubsets,
    Finset.union_subset_iff]
  tauto

/-- **Wilson's formula / the Gram matrix of star indicators.**
For `|S ∪ T| ≤ k`,
`⟨u_S, u_T⟩ = #(starFamily n k S ∩ starFamily n k T) = C(n - |S ∪ T|, k - |S ∪ T|)`.

This is blueprint §3.1 item 1: the explicit Gram matrix of the filtration
`F_i = span{u_S : |S| = i}`.  Note the hypothesis `|S ∪ T| ≤ k` is necessary: it is precisely
the condition for a `k`-set to contain both `S` and `T`, and without it both sides degenerate
(left `= 0`, right `= C(·, 0) = 1`). -/
private theorem card_starFamily_inter {n k : ℕ} {S T : Finset (Fin n)}
    (hST : (S ∪ T).card ≤ k) :
    (starFamily n k S ∩ starFamily n k T).card
      = Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) := by
  have h := Finset.card_filter_powersetCard_subset (S ∪ T) (Finset.univ : Finset (Fin n)) k
    (Finset.subset_univ (S ∪ T)) hST
  simpa [starFamily_inter_eq, T0EKR.uniformSubsets, Finset.card_univ, Fintype.card_fin] using h

/-- The Gram value is symmetric in `S` and `T`, as it must be. -/
private theorem card_starFamily_inter_comm {n k : ℕ} {S T : Finset (Fin n)}
    (_hST : (S ∪ T).card ≤ k) :
    (starFamily n k S ∩ starFamily n k T).card = (starFamily n k T ∩ starFamily n k S).card := by
  rw [Finset.inter_comm]

/-- **Distance-regularity of the star basis.**  For two `i`-sets the Gram entry depends only on
`|S ∩ T|`: `⟨u_S, u_T⟩ = C(n - (2i - |S ∩ T|), k - (2i - |S ∩ T|))`.  This is exactly the
statement that the star basis is a "Bose–Meshulam / association-scheme" basis, i.e. that the
Gram matrix `G_i` of `F_i` is a matrix function of the intersection size — the structural fact
that makes blueprint §3.1 item 2 (the triangular system `M_i G_i⁻¹`) solvable. -/
private theorem card_starFamily_inter_of_card {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) (hST : 2 * i - (S ∩ T).card ≤ k) :
    (starFamily n k S ∩ starFamily n k T).card
      = Nat.choose (n - (2 * i - (S ∩ T).card)) (k - (2 * i - (S ∩ T).card)) := by
  have hcard : (S ∪ T).card = 2 * i - (S ∩ T).card := by
    rw [Finset.card_union, hS, hT]; omega
  rw [card_starFamily_inter (by omega), hcard]

/-- Diagonal corollary: `⟨u_S, u_S⟩ = C(n - i, k - i)` for `|S| = i ≤ k`. -/
private theorem card_starFamily_inter_self {n k i : ℕ} {S : Finset (Fin n)}
    (hS : S.card = i) (hik : i ≤ k) :
    (starFamily n k S ∩ starFamily n k S).card = Nat.choose (n - i) (k - i) := by
  rw [Finset.inter_self, card_starFamily (by omega), hS]

/-! ## 3. The Kneser adjacency pairing `⟨A u_S, u_T⟩` (blueprint §3.1 item 2, counting input)

`A` is the Kneser adjacency ("disjointness") matrix on the `k`-th layer, so

`⟨A u_S, u_T⟩ = #{(A, B) : S ⊆ A, T ⊆ B, |A| = |B| = k, A ∩ B = ∅} = #(starPairs n k S T)`.

We count that set exactly: first the `B`'s compatible with a fixed `A` (a star filter inside the
complement of `A`), then the `A`'s disjoint from `T`.  For `i`-sets this gives

`⟨A u_S, u_T⟩ = C(n - 2i, k - i) · C(n - k - i, k - i)   (S ∩ T = ∅)`,

the explicit off-diagonal entry needed to invert the star Gram matrix and pin down the scalar
by which `A` acts on `F_i / F_{i-1}`. -/

/-- Ordered pairs of `k`-sets `(A, B)` with `S ⊆ A`, `T ⊆ B` and `A ∩ B = ∅`. -/
private def starPairs (n k : ℕ) (S T : Finset (Fin n)) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((starFamily n k S).product (starFamily n k T)).filter (fun p => Disjoint p.1 p.2)

/-- The `B`'s in the star at `T` that are disjoint from a fixed `A` form the star of `T` inside
the complement of `A` (this is where the "avoid `A`" constraint is absorbed). -/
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

/-- The `A`'s in the star at `S` that avoid `T` form the star of `S` inside the complement of `T`. -/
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

/-- Number of `A ⊇ S`, `|A| = k`, `A ∩ T = ∅`. -/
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

/-- **Kneser pairing count.**  For disjoint `S, T` with `|S|, |T| ≤ k`,
`⟨A u_S, u_T⟩ = #(starPairs n k S T) = C(n - |S ∪ T|, k - |S|) · C(n - k - |T|, k - |T|)`. -/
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

/-- **Off-diagonal pairing for `i`-sets.**  For disjoint `i`-sets `S, T` (`i ≤ k`),
`⟨A u_S, u_T⟩ = C(n - 2i, k - i) · C(n - k - i, k - i)`. -/
private theorem card_starPairs_of_card {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) (hST : Disjoint S T) (hik : i ≤ k) :
    (starPairs n k S T).card
      = Nat.choose (n - 2 * i) (k - i) * Nat.choose (n - k - i) (k - i) := by
  rw [card_starPairs hST (by omega) (by omega), Finset.card_union_of_disjoint hST, hS, hT]
  have h2 : i + i = 2 * i := by omega
  rw [h2]

/-- `⟨A u_S, u_T⟩ = 0` whenever `S ∩ T ≠ ∅`: no `k`-set can contain both `S` and `T` while being
disjoint from the other side of the pairing.  Together with `card_starPairs` this says the matrix
`M_i` of `A` in the star basis `{u_S : |S| = i}` is diagonal with respect to disjointness. -/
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

/-- Corollary in cardinal form. -/
private theorem card_starPairs_of_not_disjoint {n k : ℕ} {S T : Finset (Fin n)}
    (h : ¬ Disjoint S T) : (starPairs n k S T).card = 0 := by
  rw [starPairs_eq_empty_of_not_disjoint h, Finset.card_empty]

/-! ## 4. Star indicator vectors and the layer inner product (Wilson's Gram formula, honest form)

§1–§3 state Wilson's formula as a statement about *cardinalities*.  What the spectral route of
`w7/BLUEPRINT_M32.md` §3.1 actually consumes is the Euclidean **inner product** `⟨u_S, u_T⟩` of the
star indicator vectors on the `k`-th layer, and the squared norm `‖u_S‖²`.  This section upgrades
the probe to that form: it is no longer a statement "the two star families meet in `C(·,·)` points"
but an identity in the `ℚ`-vector space of functions on the layer, which is the object that
`h_i` / `‖h_i‖²` in blueprint §1 live in. -/

/-- The star indicator vector `u_S` on the `k`-th layer:
`u_S A = 1` if `A` is `k`-uniform with `S ⊆ A`, and `0` otherwise. -/
private def starVec (n k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) → ℚ :=
  fun A => if A ∈ starFamily n k S then 1 else 0

private theorem starVec_eq_ite {n k : ℕ} {S A : Finset (Fin n)} (hA : A.card = k) :
    starVec n k S A = if S ⊆ A then 1 else 0 := by
  rw [starVec]
  by_cases h : S ⊆ A <;> simp [mem_starFamily, hA, h]

private theorem starVec_eq_zero_of_card_ne {n k : ℕ} {S A : Finset (Fin n)}
    (hA : A.card ≠ k) : starVec n k S A = 0 := by
  rw [starVec]
  exact ite_eq_right (fun h => hA (mem_starFamily.mp h).1)

/-- The standard inner product on the `k`-th layer: `⟨f, g⟩ = Σ_{|A| = k} f A * g A`. -/
private abbrev layerInner (n k : ℕ) (f g : Finset (Fin n) → ℚ) : ℚ :=
  ∑ A ∈ T0EKR.uniformSubsets n k, f A * g A

private theorem layerInner_comm (n k : ℕ) (f g : Finset (Fin n) → ℚ) :
    layerInner n k f g = layerInner n k g f := by
  rw [layerInner, layerInner]
  exact Finset.sum_congr rfl fun A _ => mul_comm _ _

/-- `⟨·, g⟩` as a `ℚ`-linear functional (additivity/smul in the **second** argument). -/
private def layerInnerL (n k : ℕ) (f : Finset (Fin n) → ℚ) :
    (Finset (Fin n) → ℚ) →ₗ[ℚ] ℚ where
  toFun g := ∑ A ∈ T0EKR.uniformSubsets n k, f A * g A
  map_add' g h := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => by rw [Pi.add_apply]; ring
  map_smul' c g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring

/-- `⟨f, ·⟩` as a `ℚ`-linear functional (additivity/smul in the **first** argument). -/
private def layerInnerR (n k : ℕ) (g : Finset (Fin n) → ℚ) :
    (Finset (Fin n) → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ A ∈ T0EKR.uniformSubsets n k, f A * g A
  map_add' f₁ f₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => by rw [Pi.add_apply]; ring
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring

private theorem layerInner_add_left (n k : ℕ) (f g h : Finset (Fin n) → ℚ) :
    layerInner n k (f + g) h = layerInner n k f h + layerInner n k g h :=
  map_add (layerInnerR n k h) f g

private theorem layerInner_smul_left (n k : ℕ) (c : ℚ) (f g : Finset (Fin n) → ℚ) :
    layerInner n k (c • f) g = c • layerInner n k f g :=
  map_smul (layerInnerR n k g) c f

private theorem layerInner_add_right (n k : ℕ) (f g h : Finset (Fin n) → ℚ) :
    layerInner n k f (g + h) = layerInner n k f g + layerInner n k f h :=
  map_add (layerInnerL n k f) g h

private theorem layerInner_smul_right (n k : ℕ) (c : ℚ) (f g : Finset (Fin n) → ℚ) :
    layerInner n k f (c • g) = c • layerInner n k f g :=
  map_smul (layerInnerL n k f) c g

/-- **Wilson's formula, first form.**  The inner product of two star indicators is the size of the
intersection of the two stars. -/
private theorem layerInner_starVec_eq_card (n k : ℕ) (S T : Finset (Fin n)) :
    layerInner n k (starVec n k S) (starVec n k T)
      = ((starFamily n k S ∩ starFamily n k T).card : ℚ) := by
  rw [layerInner]
  have h1 : ∀ A ∈ T0EKR.uniformSubsets n k,
      starVec n k S A * starVec n k T A = if S ⊆ A ∧ T ⊆ A then (1 : ℚ) else 0 := by
    intro A hA
    rw [starVec_eq_ite (mem_uniformSubsets.mp hA), starVec_eq_ite (mem_uniformSubsets.mp hA)]
    by_cases hs : S ⊆ A <;> by_cases ht : T ⊆ A <;> simp [hs, ht]
  rw [Finset.sum_congr rfl h1, Finset.sum_boole]
  exact congrArg (Nat.cast : ℕ → ℚ)
    (by rw [starFamily_inter_eq, Finset.filter_congr fun _ _ => Finset.union_subset_iff])

/-- The Gram matrix entry of the star basis of `F_i`, as an explicit binomial with the honest
case split: `C(n − |S ∪ T|, k − |S ∪ T|)` when a `k`-set can contain `S ∪ T`, and `0` otherwise. -/
private def GramFun (n k : ℕ) (S T : Finset (Fin n)) : ℕ :=
  if (S ∪ T).card ≤ k then Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) else 0

/-- **Wilson's Gram formula (unconditional form).**
`⟨u_S, u_T⟩ = C(n − |S ∪ T|, k − |S ∪ T|)` whenever `|S ∪ T| ≤ k`, and `⟨u_S, u_T⟩ = 0` when
`|S ∪ T| > k` (no `k`-set contains both `S` and `T`; note `C(·, negative) = 0` is *not* what makes
the formula true in that regime — `C(·, 0) = 1` would be wrong, so the case split is necessary). -/
private theorem layerInner_starVec_eq_GramFun (n k : ℕ) (S T : Finset (Fin n)) :
    layerInner n k (starVec n k S) (starVec n k T) = (GramFun n k S T : ℚ) := by
  rw [layerInner_starVec_eq_card, GramFun]
  by_cases h : (S ∪ T).card ≤ k
  · rw [ite_eq_left h, card_starFamily_inter h]
  · rw [ite_eq_right h, Nat.cast_zero, Nat.cast_eq_zero, Finset.card_eq_zero]
    refine Finset.eq_empty_iff_forall_notMem.mpr fun A hA => ?_
    rw [Finset.mem_inter, mem_starFamily, mem_starFamily] at hA
    exact h ((Finset.card_le_card (Finset.union_subset hA.1.2 hA.2.2)).trans_eq hA.1.1)

/-- **Wilson's Gram formula (the headline statement).**  For `|S ∪ T| ≤ k`,
`⟨u_S, u_T⟩ = C(n − |S ∪ T|, k − |S ∪ T|)`. -/
private theorem layerInner_starVec_of_union_card_le {n k : ℕ} {S T : Finset (Fin n)}
    (hST : (S ∪ T).card ≤ k) :
    layerInner n k (starVec n k S) (starVec n k T)
      = (Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) : ℚ) := by
  rw [layerInner_starVec_eq_GramFun, GramFun, ite_eq_left hST]

/-- **The squared norm of a star: `‖u_S‖² = C(n − i, k − i)`** for `|S| = i ≤ k`.  This is the
quantity `‖h_0‖²`-type input of blueprint §1 (Lemma 3.2/3.3 are stated in terms of `‖h_i‖²`). -/
private theorem layerInner_starVec_self {n k i : ℕ} {S : Finset (Fin n)}
    (hS : S.card = i) (hik : i ≤ k) :
    layerInner n k (starVec n k S) (starVec n k S) = (Nat.choose (n - i) (k - i) : ℚ) := by
  rw [layerInner_starVec_eq_card, Finset.inter_self, card_starFamily (by omega), hS]

/-- **Distance-regularity of the star Gram matrix**: for two `i`-sets the entry depends only on
`|S ∩ T|` — equivalently the star basis is an association-scheme (Bose–Meshulam) basis for `F_i`. -/
private theorem layerInner_starVec_of_card {n k i : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = i) (hT : T.card = i) (hST : 2 * i - (S ∩ T).card ≤ k) :
    layerInner n k (starVec n k S) (starVec n k T)
      = (Nat.choose (n - (2 * i - (S ∩ T).card)) (k - (2 * i - (S ∩ T).card)) : ℚ) := by
  have hcard : (S ∪ T).card = 2 * i - (S ∩ T).card := by
    rw [Finset.card_union, hS, hT]; omega
  rw [layerInner_starVec_of_union_card_le (by omega), hcard]

/-! ## 5. The Gram matrix in explicit form: positive semidefiniteness and the full expansion

`G_i(S,T) = C(n − |S ∪ T|, k − |S ∪ T|)` is a *Gram* matrix, hence positive semidefinite —
this is not a formal triviality, it is the statement `xᵀ G x = ‖Σ_S x_S u_S‖² ≥ 0`, and it is what
makes `G_i` the relevant object for the projection operators `π_i` of blueprint §3.1. -/

/-- The layer inner product is positive semidefinite: `⟨f, f⟩ ≥ 0`. -/
private theorem layerInner_self_nonneg (n k : ℕ) (f : Finset (Fin n) → ℚ) :
    0 ≤ layerInner n k f f := by
  rw [layerInner]
  exact Finset.sum_nonneg fun A _ => mul_self_nonneg _

/-- Expansion of the inner product in its **first** star coordinate. -/
private theorem layerInner_sum_left_starVec (n k : ℕ) (X : Finset (Finset (Fin n)))
    (x : Finset (Fin n) → ℚ) (g : Finset (Fin n) → ℚ) :
    layerInner n k (∑ S ∈ X, x S • starVec n k S) g
      = ∑ S ∈ X, x S * layerInner n k (starVec n k S) g := by
  change layerInnerR n k g (∑ S ∈ X, x S • starVec n k S)
      = ∑ S ∈ X, x S * layerInnerR n k g (starVec n k S)
  have h := map_sum (layerInnerR n k g) (fun S => x S • starVec n k S) X
  rw [h]
  exact Finset.sum_congr rfl fun S _ => map_smul (layerInnerR n k g) (x S) (starVec n k S)

/-- Expansion of the inner product in its **second** star coordinate. -/
private theorem layerInner_sum_right_starVec (n k : ℕ) (Y : Finset (Finset (Fin n)))
    (y : Finset (Fin n) → ℚ) (f : Finset (Fin n) → ℚ) :
    layerInner n k f (∑ T ∈ Y, y T • starVec n k T)
      = ∑ T ∈ Y, y T * layerInner n k f (starVec n k T) := by
  change layerInnerL n k f (∑ T ∈ Y, y T • starVec n k T)
      = ∑ T ∈ Y, y T * layerInnerL n k f (starVec n k T)
  have h := map_sum (layerInnerL n k f) (fun T => y T • starVec n k T) Y
  rw [h]
  exact Finset.sum_congr rfl fun T _ => map_smul (layerInnerL n k f) (y T) (starVec n k T)

/-- **The star Gram matrix in full explicit form.**  For arbitrary coefficients `x` on the
`i`-layer (indexed here by an arbitrary `Finset X` of `i`-sets),
`⟨Σ_{S∈X} x_S u_S, Σ_{T∈Y} y_T u_T⟩ = Σ_{S∈X} Σ_{T∈Y} x_S y_T · C(n − |S∪T|, k − |S∪T|)`,
i.e. the Gram matrix of the star family in the star coordinates is *literally* the matrix
`(C(n − |S∪T|, k − |S∪T|))_{S,T}` (with the `0` convention of `GramFun` off the valid range). -/
private theorem layerInner_sum_starVec (n k : ℕ) (X Y : Finset (Finset (Fin n)))
    (x y : Finset (Fin n) → ℚ) :
    layerInner n k (∑ S ∈ X, x S • starVec n k S) (∑ T ∈ Y, y T • starVec n k T)
      = ∑ S ∈ X, ∑ T ∈ Y, x S * y T * (GramFun n k S T : ℚ) := by
  rw [layerInner_sum_right_starVec, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [layerInner_sum_left_starVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [layerInner_starVec_eq_GramFun]
  ring

/-- **Positive semidefiniteness of the star Gram matrix.**  For any coefficients `x`,
`0 ≤ Σ_{S,T ∈ X} x_S x_T C(n − |S∪T|, k − |S∪T|)` — the quadratic form of the explicit Gram
matrix of the star basis of `F_i`. -/
private theorem gramForm_nonneg (n k : ℕ) (X : Finset (Finset (Fin n))) (x : Finset (Fin n) → ℚ) :
    0 ≤ ∑ S ∈ X, ∑ T ∈ X, x S * x T * (GramFun n k S T : ℚ) := by
  rw [← layerInner_sum_starVec n k X X x x]
  exact layerInner_self_nonneg n k _

/-! ## 6. The star filtration `F_i`: lower stars lie in `span{u_S : |S| = i}`

The blueprint's `F_i` is `span{u_S : |S| = i}`.  The standard generating relation is that a *lower*
star expands in the level-`i` stars:
`C(k − j, i − j) · u_W = Σ_{W ⊆ S, |S| = i} u_S` on the `k`-th layer (`|W| = j ≤ i ≤ k`).
Consequently every `u_W` with `|W| ≤ i` already lies in `span{u_S : |S| = i}`, so the two natural
filtrations `span{u_S : |S| ≤ i}` and `span{u_S : |S| = i}` coincide.  This is the *containment*
half of the identification of `F_i`; the other half — `dim span{u_S : |S| = i} = C(n,i)` — is the
linear independence question, treated in §7. -/

/-- Counting auxiliary: the number of `i`-subsets `S` with `W ⊆ S ⊆ A` is `C(k − |W|, i − |W|)`
when `|A| = k` and `W ⊆ A`. -/
private theorem card_i_subsets_between {n k i : ℕ} {A W : Finset (Fin n)}
    (hA : A.card = k) (hW : W.card ≤ i) (hWA : W ⊆ A) :
    (((Finset.univ : Finset (Fin n)).powersetCard i).filter
        (fun S => W ⊆ S ∧ S ⊆ A)).card = Nat.choose (k - W.card) (i - W.card) := by
  have hset : (((Finset.univ : Finset (Fin n)).powersetCard i).filter
        (fun S => W ⊆ S ∧ S ⊆ A))
      = (A.powersetCard i).filter (fun S => W ⊆ S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard⟩, hWS, hSA⟩
      exact ⟨⟨hSA, hcard⟩, hWS⟩
    · rintro ⟨⟨hSA, hcard⟩, hWS⟩
      exact ⟨⟨Finset.subset_univ S, hcard⟩, hWS, hSA⟩
  rw [hset, Finset.card_filter_powersetCard_subset W A i hWA hW, hA]

/-- Star families of *different* levels are related by the binomial expansion
`C(k − j, i − j) · u_W = Σ_{S ⊇ W, |S| = i} u_S` for `|W| ≤ i ≤ k`. -/
private theorem starVec_expansion {n k i : ℕ} {W : Finset (Fin n)}
    (hW : W.card ≤ i) :
    (Nat.choose (k - W.card) (i - W.card) : ℚ) • starVec n k W
      = ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard i).filter (fun S => W ⊆ S),
          starVec n k S := by
  funext A
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  by_cases hA : A.card = k
  · rw [starVec_eq_ite hA]
    have hsum : (∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard i).filter (fun S => W ⊆ S),
          starVec n k S A)
        = ((((Finset.univ : Finset (Fin n)).powersetCard i).filter
            (fun S => W ⊆ S)).filter (fun S => S ⊆ A)).card := by
      rw [Finset.sum_congr rfl (fun S _ => starVec_eq_ite (S := S) (A := A) hA),
        Finset.sum_boole]
    rw [hsum, Finset.filter_filter]
    by_cases hWA : W ⊆ A
    · rw [ite_eq_left hWA, mul_one, card_i_subsets_between hA hW hWA]
    · rw [ite_eq_right hWA, mul_zero]
      have hnil : (((Finset.univ : Finset (Fin n)).powersetCard i).filter
            (fun S => W ⊆ S ∧ S ⊆ A)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun S hS => ?_
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        exact hWA fun x hx => hS.2.2 (hS.2.1 hx)
      rw [hnil, Finset.card_empty, Nat.cast_zero]
  · rw [starVec_eq_zero_of_card_ne hA, mul_zero]
    exact (Finset.sum_eq_zero fun S _ =>
      starVec_eq_zero_of_card_ne (S := S) (A := A) hA).symm

/-- **Every lower star lies in the span of the level-`i` stars.**  Hence
`span{u_W : |W| ≤ i} ⊆ span{u_S : |S| = i}` for `i ≤ k`. -/
private theorem starVec_mem_span_of_card_le {n k i : ℕ} {W : Finset (Fin n)}
    (hW : W.card ≤ i) (hik : i ≤ k) :
    starVec n k W ∈ Submodule.span ℚ
      (Set.range (fun S : {S : Finset (Fin n) // S.card = i} => starVec n k S.1)) := by
  have hne : (Nat.choose (k - W.card) (i - W.card) : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
  have h' : starVec n k W = ((Nat.choose (k - W.card) (i - W.card) : ℚ))⁻¹ •
      (∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard i).filter (fun S => W ⊆ S),
        starVec n k S) := by
    rw [← starVec_expansion (n := n) (k := k) (i := i) hW, inv_smul_smul₀ hne]
  rw [h']
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S hS => ?_)
  refine Submodule.subset_span ⟨⟨S, ?_⟩, rfl⟩
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  exact hS.1.2

/-- **The two star filtrations coincide** for `i ≤ k`:
`span{u_S : |S| ≤ i} = span{u_S : |S| = i}`. -/
private theorem span_starVec_card_le_eq_span_card {n k i : ℕ} (hik : i ≤ k) :
    Submodule.span ℚ (Set.range (fun S : {S : Finset (Fin n) // S.card ≤ i} => starVec n k S.1))
      = Submodule.span ℚ
          (Set.range (fun S : {S : Finset (Fin n) // S.card = i} => starVec n k S.1)) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨W, hW⟩, rfl⟩
    exact starVec_mem_span_of_card_le hW hik
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨S, hS⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨S, by omega⟩, rfl⟩

/-! ## 7. Linear independence of the stars: the exact hypothesis, a no-go witness, and the gap

The missing half of "`dim F_i = C(n,i)`" is the **linear independence of the level-`i` stars** on
the `k`-th layer, equivalently the nonsingularity of the Gram matrix `G_i`.  The correct hypothesis
is *not* `i ≤ k` alone.  The map `Z_{i,k} : ℚ^{C(n,i)} → ℚ^{C(n,k)}`, `Z c (A) = Σ_{S ⊆ A} c_S`,
is the incidence matrix between levels `i` and `k` of the Boolean lattice, and its rank is
`min(C(n,i), C(n,k))`; consequently `Z_{i,k}` is injective **iff `i + k ≤ n`** (for `i ≤ k`).
More precisely the numerical experiments recorded in `w8/wilson/REPORT.md` give
`rank Z_{i,k} = C(n,i)` for every `i ≤ k` with `i + k ≤ n` and `n ≤ 10`.

That hypothesis is genuinely necessary, as the following witness shows: for `(n,k,i) = (4,3,2)`
(where `i + k = 5 > 4 = n`) the level-`3` layer carries only `C(4,3) = 4` coordinates, while there
are `C(4,2) = 6` stars, and the explicit relation below exhibits a non-trivial dependence.  So any
future proof of `dim F_i = C(n,i)` must assume `i + k ≤ n` (in the application `2k ≤ n` and
`i ≤ k` give `i + k ≤ 2k ≤ n`). -/

/-- On the `3`-th layer of `Fin 4`, the two pairs `{0,1}` and `{2,3}` partition the ground set, so
exactly one of them is contained in any given `3`-set (purely a `Finset` fact). -/
private theorem three_layer_pair_witness_01_23 :
    ∀ A : Finset (Fin 4), A.card = 3 →
      (({0,1} : Finset (Fin 4)) ⊆ A ∧ ¬ ({2,3} : Finset (Fin 4)) ⊆ A) ∨
        (¬ ({0,1} : Finset (Fin 4)) ⊆ A ∧ ({2,3} : Finset (Fin 4)) ⊆ A) := by
  decide

/-- The same for the other partition `{0,2}` / `{1,3}`. -/
private theorem three_layer_pair_witness_02_13 :
    ∀ A : Finset (Fin 4), A.card = 3 →
      (({0,2} : Finset (Fin 4)) ⊆ A ∧ ¬ ({1,3} : Finset (Fin 4)) ⊆ A) ∨
        (¬ ({0,2} : Finset (Fin 4)) ⊆ A ∧ ({1,3} : Finset (Fin 4)) ⊆ A) := by
  decide

/-- `u_{01} + u_{23}` is the constant function on the `3`-th layer, i.e. `u_∅`. -/
private theorem starVec_pair_sum_01_23 :
    (starVec 4 3 ({0,1} : Finset (Fin 4)) + starVec 4 3 {2,3} : Finset (Fin 4) → ℚ)
      = starVec 4 3 ∅ := by
  funext A
  rw [Pi.add_apply]
  by_cases hA : A.card = 3
  · rw [starVec_eq_ite (S := ({0,1} : Finset (Fin 4))) hA, starVec_eq_ite (S := {2,3}) hA,
      starVec_eq_ite (S := (∅ : Finset (Fin 4))) hA]
    simp only [Finset.empty_subset, ite_true]
    rcases three_layer_pair_witness_01_23 A hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_right h2]; norm_num
    · rw [ite_eq_right h1, ite_eq_left h2]; norm_num
  · rw [starVec_eq_zero_of_card_ne (S := ({0,1} : Finset (Fin 4))) hA,
      starVec_eq_zero_of_card_ne (S := {2,3}) hA,
      starVec_eq_zero_of_card_ne (S := (∅ : Finset (Fin 4))) hA]
    ring

/-- `u_{02} + u_{13} = u_∅` as well. -/
private theorem starVec_pair_sum_02_13 :
    (starVec 4 3 ({0,2} : Finset (Fin 4)) + starVec 4 3 {1,3} : Finset (Fin 4) → ℚ)
      = starVec 4 3 ∅ := by
  funext A
  rw [Pi.add_apply]
  by_cases hA : A.card = 3
  · rw [starVec_eq_ite (S := ({0,2} : Finset (Fin 4))) hA, starVec_eq_ite (S := {1,3}) hA,
      starVec_eq_ite (S := (∅ : Finset (Fin 4))) hA]
    simp only [Finset.empty_subset, ite_true]
    rcases three_layer_pair_witness_02_13 A hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_right h2]; norm_num
    · rw [ite_eq_right h1, ite_eq_left h2]; norm_num
  · rw [starVec_eq_zero_of_card_ne (S := ({0,2} : Finset (Fin 4))) hA,
      starVec_eq_zero_of_card_ne (S := {1,3}) hA,
      starVec_eq_zero_of_card_ne (S := (∅ : Finset (Fin 4))) hA]
    ring

/-- **The level-`2` stars of `Fin 4` are linearly dependent on the `3`-rd layer.**
`−u_{01} + u_{02} + u_{13} − u_{23} = 0` with a non-zero coefficient (`u_{02}` has coefficient `1`).
There are `C(4,2) = 6` stars but only `C(4,3) = 4` coordinates on the layer, so this is forced — the
relation above is just the concrete witness, obtained by subtracting `u_{01} + u_{23} = u_∅` from
`u_{02} + u_{13} = u_∅`. -/
private theorem stars_dependent_four_three_two :
    -(starVec 4 3 ({0,1} : Finset (Fin 4))) + starVec 4 3 {0,2} + starVec 4 3 {1,3}
      - starVec 4 3 {2,3} = 0 := by
  have h : -(starVec 4 3 ({0,1} : Finset (Fin 4))) + starVec 4 3 {0,2} + starVec 4 3 {1,3}
        - starVec 4 3 {2,3}
      = (starVec 4 3 ({0,2} : Finset (Fin 4)) + starVec 4 3 {1,3})
        - (starVec 4 3 ({0,1} : Finset (Fin 4)) + starVec 4 3 {2,3}) := by
    ring
  rw [h, starVec_pair_sum_02_13, starVec_pair_sum_01_23, sub_self]

/-! ## 8. Gap note: what is still missing for `dim F_i = C(n,i)`

Proved here (kernel-checked): the inner-product form of Wilson's formula
(`layerInner_starVec_of_union_card_le`, `layerInner_starVec_self`, `layerInner_starVec_of_card`),
the explicit Gram matrix and its positive semidefiniteness
(`layerInner_sum_starVec`, `gramForm_nonneg`), and the generating relation / equality of the two
star filtrations (`starVec_expansion`, `starVec_mem_span_of_card_le`,
`span_starVec_card_le_eq_span_card`).  The no-go witness
(`stars_dependent_four_three_two`) pins the necessary hypothesis `i + k ≤ n`.

Still missing:

* **Linear independence of `{u_S : |S| = i}` for `i + k ≤ n`** (equivalently `G_i` nonsingular,
  equivalently `dim F_i = C(n,i)`).  `G_i` is symmetric, positive semidefinite, and a function of
  `|S ∩ T|` alone (distance-regular), so its nonsingularity is a *spectral* statement: `G_i` lies in
  the Bose–Mesner algebra of the Johnson scheme `J(n,i)`, and its eigenvalues are explicit —
  `Σ_{m} C(n − 2i + m, k − 2i + m) · Q_m(j)` with `Q` the dual-Hahn (Eberlein) polynomials.  Making
  this kernel-checked requires the Johnson-scheme eigenmatrices, i.e. exactly the infrastructure the
  blueprint records as absent from Mathlib (`w7/BLUEPRINT_M32.md` §3.1 items 2–3).  The cheap
  alternative that avoids the whole eigenmatrix machinery — an *explicit* left inverse of the
  incidence map `Z_{i,k}`, i.e. the inverse Wilson formula `(G_i⁻¹)(S,T) = f(|S ∩ T|)` — is the
  same computation in disguise: `f` must be chosen so that
  `Σ_j f(j) #{T : |S∩T| = j, T ⊆ A} = δ`, which is the association-scheme inversion.
* **Then** Lemma A.1 (`W_{i,k}^T W_{i,k}` on `E_j`) and Lemma A.2 (the binomial identity), to reach
  the numerical `‖h_j‖²` form of Lemma 3.2/3.3.  With the engine identity of `feat/t0-m3-j`, `E_i`
  can alternatively be defined as `ker (A − λ_i)` on `V i`, which avoids Gram–Schmidt; but the
  `V i = span{u_S : |S| = i}` identification still needs the linear independence above.

No `sorry`-free statement of the linear independence is asserted in this file. -/

end T0EKR.Proofs
