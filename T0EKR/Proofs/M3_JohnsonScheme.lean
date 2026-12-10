import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import T0EKR.Spec

/-!
# T0EKR.Proofs.M3_JohnsonScheme — star families and the Wilson Gram formula (M3.2 probe)

Blueprint `w7/BLUEPRINT_M32.md` §3.1 lists the four ingredients needed to build the
Johnson-scheme / Kneser spectral engine that Mathlib lacks.  This file implements the
first (and cheapest, and prerequisite) one:

1. **star families** `starFamily n k S = {A : |A| = k, S ⊆ A}` and their basic combinatorics;
2. **Wilson's formula / the Gram matrix of the stars**
   `⟨u_S, u_T⟩ = #(starFamily n k S ∩ starFamily n k T) = C(n - |S ∪ T|, k - |S ∪ T|)`
   (valid when `|S ∪ T| ≤ k`, which is exactly the range in which the star intersection
   is non-empty; for `|S ∪ T| > k` the intersection is empty and the binomial collapses to
   `C(·, 0) = 1`, so the identity genuinely needs the hypothesis — see the report).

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

/-! ## 4. Gap note: what blueprint §3.1 items 2–4 still need (NOT proved here)

Items 1–3 above give the *combinatorial* half of §3.1 item 2: the explicit Gram matrix
`G_i(S,T) = C(n - |S ∪ T|, k - |S ∪ T|)` of the star basis, and the explicit Kneser pairing
`M_i(S,T) = ⟨A u_S, u_T⟩`, which is `C(n - 2i, k - i)·C(n - k - i, k - i)` for disjoint `i`-sets
and `0` otherwise.  Both are functions of `|S ∩ T|` alone (association-scheme / distance-regular
structure), so `A` is a scalar on each `E_i` — but pinning down *which* scalar still needs:

* the linear-algebra layer: the filtration `F_i = span{u_S : |S| = i}`, the projection
  operators `π_i : ℝ^{C(n,k)} → E_i = F_i ∩ F_{i-1}^⊥` (Mathlib has the ambient theory of
  finite-dimensional real inner product spaces and orthogonal projections, but nothing
  pre-packaged for this filtration), and the norm `‖h_i‖²` that §1's Lemma 3.2/3.3 are stated in;
* the triangular inversion: `M_i` is a `C(n,i)`-sized matrix; since both `M_i` and `G_i` are
  functions of `|S ∩ T|`, they are simultaneously triangularised by an explicit constant matrix
  (Johnson-scheme order matrices / `W_{i,k}^T W_{i,k}` eigenvalues, Lemma A.1).  The identity to
  be proved is `M_i = Σ_j (-1)^j C(n-k-j, k-j) P_j` where `P_j` are the principal
  (association-scheme) idempotents; equivalently, the *numerical core* is
  `⟨A u_S, u_T⟩ = (−1)^i C(n−k−i, k−i) ⟨u_S,u_T⟩ + (terms in the lower F_{i-1} part)`,
  i.e. the scalar on `F_i/F_{i−1}` is `(−1)^i C(n−k−i, k−i)`;
* then §3.1 item 3 (Lemma A.1) and §3.1 item 4 (Lemma A.2, a pure binomial identity provable by
  `Nat.add_choose` / Chu–Vandermonde) to reach Lemma 3.2 and Lemma 3.3.

No `sorry`-free statement of the scalar identity is asserted in this file: making it provable
requires the projection/filtration layer first, which is the 3–7 day item flagged in the blueprint.
-/

end T0EKR.Proofs
