import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import T0EKR.Spec

/-!
# T0EKR.Proofs.M3_StarIndep — linear independence of the stars (`dim F_i = C(n,i)`)

Companion to `T0EKR/Proofs/M3_JohnsonScheme.lean` (lane `feat/t0-m3-t`, M3.2).  That file records
Wilson's Gram formula, the star filtration, the positive semidefiniteness of the star Gram matrix,
and the no-go witness `stars_dependent_four_three_two` — everything except the one hard statement
left in M3:

> **`dim F_i = C(n,i)`**, i.e. `{u_S : |S| = i}` is linearly independent on the `k`-th layer
> whenever `i + k ≤ n` — equivalently the incidence map
> `Z_{i,k} : ℚ^{C(n,i)} → ℚ^{C(n,k)}`, `(Z_{i,k} c)(A) = Σ_{S ⊆ A} c_S`, is injective.

This file closes that gap with an **elementary** proof that never touches the Johnson-scheme
eigenmatrices (which the blueprint records as missing from Mathlib):

* **§2 (counting)** the two `Finset` counts the argument needs: the "interval" count
  `#{A : |A| = k, A ⊆ C, S ⊆ A} = C(|C| − |S|, k − |S|)` and the alternating-sum identity
  `Σ_{X ⊆ Y} (−1)^{|X|} = [Y = ∅]`.
* **§3 (the disjointness system)** the *collapse* step: if the disjointness system
  `Dc(B) = Σ_{S : S ∩ B = ∅, |S| = i} c_S` vanishes on all `i`-subsets `B`, then it vanishes on
  **every** `X` with `|X| ≤ i`, because summing the equations over the `i`-subsets `B ⊇ X` kills all
  terms with `S ∩ X ≠ ∅` and leaves the surviving coefficient `C(n − i − |X|, i − |X|)`, which is
  non-zero as soon as `2i ≤ n`.
* **§4 (boundary case)** Möbius/inclusion–exclusion then finishes the *boundary* case `n = i + k`
  for the incidence map: `c_Y = Σ_{X ⊆ Y} (−1)^{|X|} (Dc)(X) = 0`.  In particular the disjointness
  matrix `M[S,B] = [S ∩ B = ∅]` on the `i`-subsets of `Fin n` is nonsingular for `n ≥ 2i` — with no
  Kneser-graph eigenvalue computation.
* **§5 (window/general reduction)** for arbitrary `i + k ≤ n` the general case is *reduced to* the
  boundary case by the identity `Z_{k,n−i} ∘ Z_{i,k} = C(n−2i, k−i) · Z_{i,n−i}` proved here: a
  vanishing `Z_{i,k} c` forces `Z_{i,n−i} c = 0`, i.e. the boundary problem on the `(n−i)`-th layer,
  which §4 solves.  This is the combinatorial content of the "every `i`-subset lies in an
  `(i+k)`-subset window" reduction, expressed without reindexing the ambient set.
* **§6 (consequences)** `Z_{i,k}` injective ⟹ the star vectors are linearly independent and their
  span `F_i` has dimension `C(n,i)`.

Everything is `private`: this is a private auxiliary development feeding the M3.2 assembly, not a
milestone delivery, and `scripts/verify_pr.py` forbids unregistered public declarations.
-/

namespace T0EKR.Proofs

/-! ## 1. The layers of the Boolean lattice -/

/-- The `r`-th layer: all `r`-subsets of `Fin n`.  (Defeq to `T0EKR.uniformSubsets n r`.) -/
private abbrev layer (n r : ℕ) : Finset (Finset (Fin n)) := T0EKR.uniformSubsets n r

private theorem mem_layer {n r : ℕ} {A : Finset (Fin n)} :
    A ∈ layer n r ↔ A.card = r := by
  simp [layer, T0EKR.uniformSubsets, Finset.mem_powersetCard]

/-! ## 2. Two counting lemmas -/

/-- **Alternating sum over a powerset.**  `Σ_{X ⊆ Y} (−1)^{|X|} = 1` if `Y = ∅` and `0` otherwise.
This is the Möbius / inclusion–exclusion input of the boundary case. -/
private theorem sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℚ) ^ t.card = if s = ∅ then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha (f := fun t => (-1 : ℚ) ^ t.card), ih]
    have hterm : ∀ t ∈ s.powerset, (-1 : ℚ) ^ (insert a t).card = -((-1 : ℚ) ^ t.card) := by
      intro t ht
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hat, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [ite_eq_right hne, ← ih]
    ring

/-- The subsets of `Y` avoiding `S` are exactly the subsets of `Y \ S`. -/
private theorem powerset_filter_disjoint_eq {α : Type*} [DecidableEq α] (Y S : Finset α) :
    Y.powerset.filter (fun X => Disjoint S X) = (Y \ S).powerset := by
  ext X
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff, disjoint_comm]

/-- **Interval count.**  The number of `k`-sets `A` with `S ⊆ A ⊆ C` is `C(|C| − |S|, k − |S|)`
(`0`, by the case split, when `S ⊄ C`).  Specialised form of
`Finset.card_filter_powersetCard_subset`. -/
private theorem card_subsets_between {n k i : ℕ} {S C : Finset (Fin n)}
    (hS : S.card = i) (hik : i ≤ k) :
    (((layer n k).filter (fun A => A ⊆ C)).filter (fun A => S ⊆ A)).card
      = if S ⊆ C then Nat.choose (C.card - i) (k - i) else 0 := by
  classical
  rw [Finset.filter_filter]
  by_cases hSC : S ⊆ C
  · rw [ite_eq_left hSC]
    have hset : ((layer n k).filter (fun A => A ⊆ C ∧ S ⊆ A))
        = (C.powersetCard k).filter (fun A => S ⊆ A) := by
      ext A
      simp only [Finset.mem_filter, mem_layer, Finset.mem_powersetCard]
      tauto
    rw [hset, Finset.card_filter_powersetCard_subset S C k hSC (by omega), hS]
  · rw [ite_eq_right hSC, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro A hA
    exact hSC (Finset.Subset.trans (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hA).2.1)

/-! ## 3. The disjointness system and its collapse

For coefficients `c` on the subsets of `Fin n`, the *disjointness system* is
`disjointSum i c X = Σ_{S : |S| = i, S ∩ X = ∅} c S`.  Anticipating §5, `c` will live on the
`i`-th layer and we will take `X = Cᶜ` for a `(n−i)`-set `C`: that is exactly Wilson's incidence
pairing in the boundary regime `i + k = n`. -/

/-- The disjointness system: `Σ_{|S| = i, S ∩ X = ∅} c S`. -/
private def disjointSum {n : ℕ} (i : ℕ) (c : Finset (Fin n) → ℚ) (X : Finset (Fin n)) : ℚ :=
  ∑ S ∈ (layer n i).filter (fun S => Disjoint S X), c S

/-- The system re-read as an indicator sum over the whole layer. -/
private theorem disjointSum_eq_sum_ite {n i : ℕ} (c : Finset (Fin n) → ℚ) (X : Finset (Fin n)) :
    disjointSum i c X = ∑ S ∈ layer n i, if Disjoint S X then c S else 0 := by
  classical
  rw [disjointSum, Finset.sum_filter]

/-- Number of `i`-sets `B` with `X ⊆ B` and `B ∩ S = ∅`: `C(n − i − |X|, i − |X|)` when `X ∩ S = ∅`
and `0` otherwise.  This coefficient is what makes the system *collapse*. -/
private theorem card_filter_disjoint_layer {n i : ℕ} {X S : Finset (Fin n)}
    (hX : X.card ≤ i) (hS : S.card = i) :
    (((layer n i).filter (fun B => X ⊆ B)).filter (fun B => Disjoint S B)).card
      = if Disjoint S X then Nat.choose (n - i - X.card) (i - X.card) else 0 := by
  classical
  rw [Finset.filter_filter]
  by_cases h : Disjoint S X
  · rw [ite_eq_left h]
    have hset : ((layer n i).filter (fun B => X ⊆ B ∧ Disjoint S B))
        = (((Finset.univ : Finset (Fin n)) \ S).powersetCard i).filter (fun B => X ⊆ B) := by
      ext B
      simp only [Finset.mem_filter, mem_layer, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hcard, hXB, hSB⟩
        exact ⟨⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ B, hSB.symm⟩, hcard⟩, hXB⟩
      · rintro ⟨⟨hBS, hcard⟩, hXB⟩
        exact ⟨hcard, hXB, (Finset.subset_sdiff.mp hBS).2.symm⟩
    rw [hset]
    have hsub : X ⊆ (Finset.univ : Finset (Fin n)) \ S :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ X, h.symm⟩
    rw [Finset.card_filter_powersetCard_subset X _ i hsub hX,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  · rw [ite_eq_right h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro B hB
    obtain ⟨_, hXB, hSB⟩ := Finset.mem_filter.mp hB
    exact h (Finset.disjoint_of_subset_left hXB hSB.symm).symm

/-- **The collapse, in summation form.**  Summing `disjointSum i c B` over the `i`-sets `B ⊇ X`
and exchanging the two sums counts, for each `S`, the number of such `B` avoiding `S`. -/
private theorem sum_disjointSum_eq {n i : ℕ} (c : Finset (Fin n) → ℚ) (X : Finset (Fin n)) :
    ∑ B ∈ (layer n i).filter (fun B => X ⊆ B), disjointSum i c B
      = ∑ S ∈ layer n i, c S *
          ((((layer n i).filter (fun B => X ⊆ B)).filter (fun B => Disjoint S B)).card : ℚ) := by
  classical
  have happ : ∀ B, disjointSum i c B
      = ∑ S ∈ layer n i, if Disjoint S B then c S else 0 := fun B => disjointSum_eq_sum_ite c B
  simp only [happ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Collapse of the disjointness system.**  If `Σ_{|S| = i, S ∩ B = ∅} c S = 0` for all `i`-sets
`B`, then the same holds for **every** `X` with `|X| ≤ i`, provided `2i ≤ n` (so that the surviving
coefficient `C(n − i − |X|, i − |X|)` is non-zero). -/
private theorem disjointSum_eq_zero_of_card_le {n i : ℕ} {c : Finset (Fin n) → ℚ}
    (hni : 2 * i ≤ n) (h : ∀ B ∈ layer n i, disjointSum i c B = 0) :
    ∀ X, X.card ≤ i → disjointSum i c X = 0 := by
  classical
  intro X hX
  have hsum : ∑ B ∈ (layer n i).filter (fun B => X ⊆ B), disjointSum i c B = 0 :=
    Finset.sum_eq_zero fun B hB => h B (Finset.mem_of_mem_filter B hB)
  rw [sum_disjointSum_eq] at hsum
  have hcoe : ∀ S ∈ layer n i, c S *
      ((((layer n i).filter (fun B => X ⊆ B)).filter (fun B => Disjoint S B)).card : ℚ)
      = c S * (if Disjoint S X then (Nat.choose (n - i - X.card) (i - X.card) : ℚ) else 0) := by
    intro S hS
    rw [card_filter_disjoint_layer hX (mem_layer.mp hS), Nat.cast_ite, Nat.cast_zero]
  rw [Finset.sum_congr rfl hcoe] at hsum
  have hpos : 0 < Nat.choose (n - i - X.card) (i - X.card) := Nat.choose_pos (by omega)
  have hC : ((Nat.choose (n - i - X.card) (i - X.card) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hkey : (disjointSum i c X) * (Nat.choose (n - i - X.card) (i - X.card) : ℚ)
      = ∑ S ∈ layer n i,
          c S * (if Disjoint S X then (Nat.choose (n - i - X.card) (i - X.card) : ℚ) else 0) := by
    rw [disjointSum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hd : Disjoint S X <;> simp [hd]
  have hsum' : (disjointSum i c X) * (Nat.choose (n - i - X.card) (i - X.card) : ℚ) = 0 := by
    rw [hkey]; exact hsum
  rcases mul_eq_zero.mp hsum' with h' | h'
  · exact h'
  · exact absurd h' hC

/-! ## 4. The boundary case: Möbius inversion closes it -/

/-- **Möbius inversion for the disjointness system.**  For `|Y| = i`,
`Σ_{X ⊆ Y} (−1)^{|X|} (disjointSum i c X) = c Y`.  Inclusion–exclusion in the form
`Σ_{X ⊆ Y} (−1)^{|X|} [X ∩ S = ∅] = [S = Y]`, valid because `S` and `Y` are both `i`-sets. -/
private theorem alternating_disjointSum {n i : ℕ} {c : Finset (Fin n) → ℚ} {Y : Finset (Fin n)}
    (hY : Y.card = i) :
    ∑ X ∈ Y.powerset, (-1 : ℚ) ^ X.card * disjointSum i c X = c Y := by
  classical
  have hswap : ∑ X ∈ Y.powerset, (-1 : ℚ) ^ X.card * disjointSum i c X
      = ∑ S ∈ layer n i, ∑ X ∈ Y.powerset,
          (-1 : ℚ) ^ X.card * (if Disjoint S X then c S else 0) := by
    simp only [disjointSum_eq_sum_ite, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, Finset.sum_eq_single Y]
  · -- the `S = Y` term
    have hfilt : Y.powerset.filter (fun X => Disjoint Y X) = (∅ : Finset (Fin n)).powerset := by
      rw [powerset_filter_disjoint_eq Y Y, Finset.sdiff_self]
    have hA : ∑ X ∈ Y.powerset, (-1 : ℚ) ^ X.card * (if Disjoint Y X then c Y else 0)
        = (∑ X ∈ Y.powerset, if Disjoint Y X then (-1 : ℚ) ^ X.card else 0) * c Y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hd : Disjoint Y X <;> simp [hd]
    have hB : (∑ X ∈ Y.powerset, if Disjoint Y X then (-1 : ℚ) ^ X.card else 0) * c Y = c Y := by
      rw [← Finset.sum_filter, hfilt, sum_powerset_neg_one_pow_card]
      simp
    exact hA.trans hB
  · -- every other `S ∈ layer n i` contributes `0`
    intro S hS hne
    have hSsub : S.card = i := mem_layer.mp hS
    have hfilt : Y.powerset.filter (fun X => Disjoint S X) = (Y \ S).powerset :=
      powerset_filter_disjoint_eq Y S
    have hne' : Y \ S ≠ ∅ := by
      intro hemp
      have hYS : Y ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact hne (Finset.eq_of_subset_of_card_le hYS (by rw [hSsub, hY])).symm
    have hA : ∑ X ∈ Y.powerset, (-1 : ℚ) ^ X.card * (if Disjoint S X then c S else 0)
        = (∑ X ∈ Y.powerset, if Disjoint S X then (-1 : ℚ) ^ X.card else 0) * c S := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hd : Disjoint S X <;> simp [hd]
    rw [hA, ← Finset.sum_filter, hfilt, sum_powerset_neg_one_pow_card, ite_eq_right hne', zero_mul]
  · intro hmem
    exact absurd (mem_layer.mpr hY) hmem

/-- **Boundary case.**  If the disjointness system of `i`-sets vanishes on all `i`-subsets of
`Fin n` and `n ≥ 2i`, then `c` vanishes on the `i`-th layer.  Passing to complements of the test
sets, this says that the disjointness matrix `M[S,B] = [S ∩ B = ∅]` is nonsingular for `n ≥ 2i`,
i.e. exactly the boundary case `n = i + k` (`k = n − i`) of the incidence-map injectivity. -/
private theorem eq_zero_of_disjointSystem {n i : ℕ} (hni : 2 * i ≤ n)
    {c : Finset (Fin n) → ℚ} (h : ∀ B ∈ layer n i, disjointSum i c B = 0) :
    ∀ S, S.card = i → c S = 0 := by
  have hX := disjointSum_eq_zero_of_card_le hni h
  intro S hS
  have hswap := alternating_disjointSum (n := n) (i := i) (c := c) hS
  rw [← hswap]
  refine Finset.sum_eq_zero fun X hX' => ?_
  rw [hX X (le_trans (Finset.card_le_card (Finset.mem_powerset.mp hX')) (le_of_eq hS))]
  ring

/-! ## 5. Reduction of the general case to the boundary case

The incidence ("association") map `Z_{i,k}` and the *composition identity*

`Z_{k,n−i} ∘ Z_{i,k} = C(n−2i, k−i) · Z_{i,n−i}`

(valid for `i ≤ k` and `i + k ≤ n`) reduce the general injectivity statement
`Z_{i,k} c = 0 ⇒ c = 0` to the *boundary* case `Z_{i,n−i} c = 0 ⇒ c = 0` proved in §4: a vanishing
`Z_{i,k} c` makes `Z_{k,n−i}(Z_{i,k} c) = 0`, and the non-zero scalar `C(n−2i, k−i)` then forces
`Z_{i,n−i} c = 0`.

This is the "window" reduction: `Z_{i,n−i}` is the incidence pairing on the boundary `i + (n−i) = n`,
which by §4 (complementing the test sets) is exactly the statement that the disjointness matrix of
`i`-subsets is nonsingular for `n ≥ 2i`. -/

/-- The incidence ("up") map of the Boolean lattice, on the `i`-th layer:
`(Z_{i,·} c)(A) = Σ_{S ⊆ A, |S| = i} c_S`, the indicator sum of the star coefficients.  This is the
map whose injectivity is `dim F_i = C(n,i)`. -/
private def Zmap {n : ℕ} (i : ℕ) (c : Finset (Fin n) → ℚ) (A : Finset (Fin n)) : ℚ :=
  ∑ S ∈ (layer n i).filter (fun S => S ⊆ A), c S

private theorem Zmap_eq_sum_ite {n i : ℕ} (c : Finset (Fin n) → ℚ) (A : Finset (Fin n)) :
    Zmap i c A = ∑ S ∈ layer n i, if S ⊆ A then c S else 0 := by
  classical
  rw [Zmap, Finset.sum_filter]

/-- **The composition identity `Z_{k,n−i} ∘ Z_{i,k} = C(n−2i, k−i) · Z_{i,n−i}`** (§5).  Reading the
lhs as the sum of `(Z_{i,k} c)(A)` over all `k`-sets `A ⊆ C`, one exchanges the two sums and counts,
for each `i`-set `S`, the number `C(|C|−|S|, k−|S|)` of `k`-sets `A` with `S ⊆ A ⊆ C` — the interval
count of §2 — and `|C| = n − i`, `|S| = i` turn it into the constant `C(n−2i, k−i)`. -/
private theorem sum_Zmap_eq {n i k : ℕ} {C : Finset (Fin n)} (hC : C.card = n - i)
    (hik : i ≤ k) (c : Finset (Fin n) → ℚ) :
    ∑ A ∈ (layer n k).filter (fun A => A ⊆ C), Zmap i c A
      = (Nat.choose (n - 2 * i) (k - i) : ℚ) * Zmap i c C := by
  classical
  have happ : ∀ A, Zmap i c A = ∑ S ∈ layer n i, if S ⊆ A then c S else 0 :=
    fun A => Zmap_eq_sum_ite c A
  simp only [happ]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ layer n i,
      ∑ A ∈ (layer n k).filter (fun A => A ⊆ C), (if S ⊆ A then c S else 0)
        = c S * (if S ⊆ C then (Nat.choose (n - i - i) (k - i) : ℚ) else 0) := by
    intro S hS
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_subsets_between (mem_layer.mp hS) hik, hC, Nat.cast_ite, Nat.cast_zero]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hni : n - i - i = n - 2 * i := by omega
  rw [hni]
  have hstep : ∀ S, c S * (if S ⊆ C then (Nat.choose (n - 2 * i) (k - i) : ℚ) else 0)
      = (if S ⊆ C then c S else 0) * (Nat.choose (n - 2 * i) (k - i) : ℚ) := by
    intro S
    by_cases h : S ⊆ C <;> simp [h]
  rw [Finset.sum_congr rfl (fun S _ => hstep S), ← Finset.sum_mul, mul_comm]

/-- **The bridge between the incidence map and the disjointness system.**  Testing `Z_{i,·}` on the
complement of `B` tests the disjointness system on `B`:
`(Z_{i,·} c)(Bᶜ) = Σ_{|S| = i, S ∩ B = ∅} c_S`. -/
private theorem Zmap_compl_eq_disjointSum {n i : ℕ} (c : Finset (Fin n) → ℚ)
    (B : Finset (Fin n)) :
    Zmap i c ((Finset.univ : Finset (Fin n)) \ B) = disjointSum i c B := by
  classical
  rw [Zmap_eq_sum_ite, disjointSum_eq_sum_ite]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S ⊆ (Finset.univ : Finset (Fin n)) \ B
  · rw [ite_eq_left h, ite_eq_left (Finset.subset_sdiff.mp h).2]
  · rw [ite_eq_right h,
      ite_eq_right (fun hd => h (Finset.subset_sdiff.mpr ⟨Finset.subset_univ S, hd⟩))]

/-- **Boundary injectivity of the incidence map** (conditional form, taking the boundary statement
of §4 as a hypothesis): if `Z_{i,·} c` vanishes on the `(n−i)`-layer then the disjointness system of
`c` vanishes on the `i`-layer (complementing the test sets), and the boundary hypothesis gives
`c = 0` on the `i`-th layer. -/
private theorem Zmap_eq_zero_boundary_of {n i : ℕ}
    (hbound : ∀ d : Finset (Fin n) → ℚ, (∀ B ∈ layer n i, disjointSum i d B = 0) →
      ∀ S, S.card = i → d S = 0)
    {c : Finset (Fin n) → ℚ} (h : ∀ C ∈ layer n (n - i), Zmap i c C = 0) :
    ∀ S, S.card = i → c S = 0 :=
  hbound c fun B hB => by
    rw [← Zmap_compl_eq_disjointSum c B]
    exact h _ (mem_layer.mpr (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin,
        mem_layer.mp hB]))

/-- **Boundary injectivity of the incidence map** (§4 in the `Z` language): if `Z_{i,·} c` vanishes on
the `(n−i)`-th layer and `n ≥ 2i`, then `c` vanishes on the `i`-th layer. -/
private theorem Zmap_eq_zero_boundary {n i : ℕ} (hni : 2 * i ≤ n) {c : Finset (Fin n) → ℚ}
    (h : ∀ C ∈ layer n (n - i), Zmap i c C = 0) :
    ∀ S, S.card = i → c S = 0 :=
  Zmap_eq_zero_boundary_of (fun _d hd => eq_zero_of_disjointSystem hni hd) h

/-- **The window reduction, step 1.**  If `Z_{i,k} c` vanishes on the whole `k`-th layer, then
`Z_{k,n−i}(Z_{i,k} c)` vanishes, and by the composition identity of §5 this is
`C(n−2i, k−i) · Z_{i,n−i} c`; the scalar is non-zero, so `Z_{i,n−i} c` vanishes on the `(n−i)`-th
layer.  In other words: **only the boundary window `i + k = n` has to be checked**. -/
private theorem Zmap_eq_zero_of_layer_eq_zero {n i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n)
    {c : Finset (Fin n) → ℚ} (h : ∀ A ∈ layer n k, Zmap i c A = 0) :
    ∀ C ∈ layer n (n - i), Zmap i c C = 0 := by
  have hK : (Nat.choose (n - 2 * i) (k - i) : ℚ) ≠ 0 := by
    have hpos : 0 < Nat.choose (n - 2 * i) (k - i) := Nat.choose_pos (by omega)
    exact_mod_cast hpos.ne'
  intro C hC
  have hCcard : C.card = n - i := mem_layer.mp hC
  have hzero : ∑ A ∈ (layer n k).filter (fun A => A ⊆ C), Zmap i c A = 0 :=
    Finset.sum_eq_zero fun A hA => h A (Finset.mem_of_mem_filter A hA)
  rw [sum_Zmap_eq hCcard hik c] at hzero
  rcases mul_eq_zero.mp hzero with h' | h'
  · exact absurd h' hK
  · exact h'

/-- **Window reduction (conditional form).**  If the *boundary* incidence map `Z_{i,n−i}` is
injective — equivalently, the disjointness system of the `i`-subsets of `Fin n` has trivial kernel —
then `Z_{i,k}` is injective for every `k` with `i ≤ k` and `i + k ≤ n`.  (Here the boundary statement
is taken as a hypothesis, isolating the reduction; §4 discharges it unconditionally.) -/
private theorem Zmap_injective_of_boundary {n i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n)
    (hbound : ∀ d : Finset (Fin n) → ℚ, (∀ B ∈ layer n i, disjointSum i d B = 0) →
      ∀ S, S.card = i → d S = 0)
    {c : Finset (Fin n) → ℚ} (h : ∀ A ∈ layer n k, Zmap i c A = 0) :
    ∀ S, S.card = i → c S = 0 :=
  Zmap_eq_zero_boundary_of hbound (Zmap_eq_zero_of_layer_eq_zero hik hikn h)

/-- **`Z_{i,k}` is injective for `i + k ≤ n`** (§5, the main reduction, unconditional).
Proof: a vanishing `Z_{i,k} c` forces `Z_{i,n−i} c = 0` (the window reduction above), and the boundary
case `Zmap_eq_zero_boundary` (§4, valid since `i + k ≤ n` with `i ≤ k` gives `2i ≤ n`) then gives
`c = 0`. -/
private theorem Zmap_injective {n i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n)
    {c : Finset (Fin n) → ℚ} (h : ∀ A ∈ layer n k, Zmap i c A = 0) :
    ∀ S, S.card = i → c S = 0 :=
  Zmap_injective_of_boundary hik hikn
    (fun _d hd => eq_zero_of_disjointSystem (by omega) hd) h

/-! ## 6. Star vectors: linear independence, and `dim F_i = C(n,i)`

The star vector `u_S` is the indicator of the star at `S` on the `k`-th layer; the incidence map of
§5 is exactly `A ↦ ⟨Σ_S c_S u_S, δ_A⟩`, so injectivity of `Z_{i,k}` is *linear independence of the
stars*.  Here we read off the corollaries, including `dim F_i = C(n,i)`. -/

/-- The star indicator vector `u_S` on the `k`-th layer (same definition as in
`T0EKR/Proofs/M3_JohnsonScheme.lean`): `u_S A = 1` iff `|A| = k` and `S ⊆ A`. -/
private def starVec {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) → ℚ :=
  fun A => if A.card = k ∧ S ⊆ A then 1 else 0

private theorem starVec_apply {n k : ℕ} {S A : Finset (Fin n)} (hA : A.card = k) :
    starVec k S A = if S ⊆ A then 1 else 0 := by
  rw [starVec]
  by_cases h : S ⊆ A <;> simp [hA, h]

/-- Evaluating a linear combination of stars on a `k`-set `A` gives the incidence-map value:
`(Σ_S c_S u_S) A = (Z_{i,·} c) A`. -/
private theorem sum_smul_starVec_apply {n i k : ℕ} (c : Finset (Fin n) → ℚ) (A : Finset (Fin n)) :
    (∑ S ∈ layer n i, c S • starVec k S) A = ∑ S ∈ layer n i, c S * starVec k S A := by
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun S _ => by rw [Pi.smul_apply, smul_eq_mul]

/-- **The stars of the `i`-th layer are linearly independent on the `k`-th layer when
`i + k ≤ n`** (coefficient-function form).  Immediate from `Zmap_injective`: evaluating at a
`k`-set turns a linear combination of stars into its incidence-map value. -/
private theorem eq_zero_of_sum_smul_starVec {n i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n)
    {c : Finset (Fin n) → ℚ} (h : ∑ S ∈ layer n i, c S • starVec k S = 0) :
    ∀ S, S.card = i → c S = 0 := by
  refine Zmap_injective hik hikn fun A hA => ?_
  have hA' : A.card = k := mem_layer.mp hA
  have hev := congrFun h A
  rw [Pi.zero_apply] at hev
  have hterm : ∀ S ∈ layer n i, (c S • starVec k S : Finset (Fin n) → ℚ) A
      = if S ⊆ A then c S else 0 := by
    intro S _
    rw [Pi.smul_apply, smul_eq_mul, starVec_apply hA']
    by_cases hSA : S ⊆ A <;> simp [hSA]
  rw [Finset.sum_apply, Finset.sum_congr rfl hterm, ← Zmap_eq_sum_ite] at hev
  exact hev

/-- The same for a linear combination supported on an arbitrary family `T` of `i`-sets. -/
private theorem eq_zero_of_sum_smul_starVec_of_subset {n i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n)
    {T : Finset (Finset (Fin n))} (hT : T ⊆ layer n i) {c : Finset (Fin n) → ℚ}
    (h : ∑ S ∈ T, c S • starVec k S = 0) : ∀ S ∈ T, c S = 0 := by
  have hfull : ∑ S ∈ layer n i, (if S ∈ T then c S else 0) • starVec k S = 0 := by
    have h1 : ∑ S ∈ T, (if S ∈ T then c S else 0) • starVec k S
        = ∑ S ∈ layer n i, (if S ∈ T then c S else 0) • starVec k S :=
      Finset.sum_subset hT (fun S _ hST => by simp [hST])
    rw [← h1]
    trans ∑ S ∈ T, c S • starVec k S
    · exact Finset.sum_congr rfl (fun S hS => by simp [hS])
    · exact h
  have hz := eq_zero_of_sum_smul_starVec hik hikn hfull
  intro S hS
  have hthis := hz S (mem_layer.mp (hT hS))
  rwa [ite_eq_left hS] at hthis

/-- **Linear independence of the star family** `{u_S : S ∈ layer n i}` as a `ℚ`-linear family
(indexed by the `i`-subsets of `Fin n`). -/
private theorem starVec_linearIndependent {n i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n) :
    LinearIndependent ℚ
      (fun S : {S : Finset (Fin n) // S.card = i} => starVec k S.1) := by
  have hlayer : LinearIndependent ℚ
      (fun S : {S : Finset (Fin n) // S ∈ layer n i} => starVec k S.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set c : Finset (Fin n) → ℚ := fun S => if h : S ∈ layer n i then g ⟨S, h⟩ else 0 with hc
    have hsum : ∑ S ∈ layer n i, c S • starVec k S = 0 := by
      rw [← hg, Finset.univ_eq_attach]
      conv_lhs => rw [← Finset.sum_attach (s := layer n i) (f := fun S => c S • starVec k S)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hc]
      show (if h : x.1 ∈ layer n i then g ⟨x.1, h⟩ else 0) • starVec k x.1 = g x • starVec k x.1
      rw [dite_eq_left x.2]
    intro U
    have hthis : c U.1 = 0 := eq_zero_of_sum_smul_starVec hik hikn hsum U.1 (mem_layer.mp U.2)
    have hci : c U.1 = g U := by
      rw [hc]
      show (if h : U.1 ∈ layer n i then g ⟨U.1, h⟩ else 0) = g U
      rw [dite_eq_left U.2]
    rwa [hci] at hthis
  refine hlayer.comp (fun S : {S : Finset (Fin n) // S.card = i} =>
    (⟨S.1, mem_layer.mpr S.2⟩ : {S : Finset (Fin n) // S ∈ layer n i})) ?_
  intro a b hab
  refine Subtype.ext ?_
  exact congrArg (fun t : {S : Finset (Fin n) // S ∈ layer n i} => t.1) hab

/-- The `i`-th layer has `C(n,i)` elements, i.e. the star family `{u_S : |S| = i}` is indexed by
`C(n,i)` vectors — the dimension count of `F_i`. -/
private theorem card_layer_subtype (n i : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = i} = Nat.choose n i := by
  rw [← Fintype.card_congr (Equiv.subtypeEquivRight (fun S => mem_layer)),
    ← Finset.card_univ, Finset.univ_eq_attach, Finset.card_attach]
  simp [layer, T0EKR.uniformSubsets, Finset.card_powersetCard]

/-- **`dim F_i = C(n,i)`.**  The span `F_i = span{u_S : |S| = i}` of the level-`i` stars on the
`k`-th layer has dimension `C(n,i)` whenever `i + k ≤ n` — the last hard statement of M3. -/
private theorem finrank_span_starVec {n i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n) :
    Module.finrank ℚ (Submodule.span ℚ
        (Set.range (fun S : {S : Finset (Fin n) // S.card = i} => starVec k S.1)))
      = Nat.choose n i := by
  rw [finrank_span_eq_card (starVec_linearIndependent hik hikn), card_layer_subtype]

/-! ## 7. Note on scope: what this closes and what remains

**Closed here** (kernel-checked, `private`, no `sorry`/axioms beyond `propext`, `Classical.choice`,
`Quot.sound`): the M3 gap "`dim F_i = C(n,i)`", in the strong form
`finrank_span_starVec : dim span{u_S : |S| = i} = C(n,i)` for `i + k ≤ n` (and hence, by
`eq_zero_of_sum_smul_starVec`, `starVec_linearIndependent`).  The route is

1. `sum_Zmap_eq` — the composition identity `Z_{k,n−i} ∘ Z_{i,k} = C(n−2i, k−i) · Z_{i,n−i}`
   (`Zmap_eq_zero_of_layer_eq_zero`, `Zmap_injective_of_boundary`): the general case reduces to the
   boundary window `i + k = n`;
2. `disjointSum_eq_zero_of_card_le` + `alternating_disjointSum` + `eq_zero_of_disjointSystem` —
   the boundary case `n = i + k` by double counting plus Möbius inversion, which is exactly
   nonsingularity of the disjointness matrix `M[S,B] = [S ∩ B = ∅]` for `n ≥ 2i`.  No Johnson-scheme
   eigenmatrix, no Kneser-graph spectrum, no Gram–Schmidt is needed.

**Remaining M3 gaps** (unchanged by this file, tracked in `w8/AUDIT_W8B.md`): Lemma A.1 for `j ≥ 1`
(the `ℓ < j ⇒ W_{ℓ,j} u = 0` row-space step — this file supplies the independence of the star
family that such statements consume, but does not prove A.1 itself), and the Lemma 3.2/3.3
`‖h_j‖²` assembly layer.

**Not in this file, but now unlocked**: with `dim F_i = C(n,i)` available and
`span_starVec_card_le_eq_span_card` from `M3_JohnsonScheme.lean`, the two star filtrations are the
"correct" `C(n,i)`-dimensional layers, so the projection/annihilator computations of
`feat/t0-m3-r` (`projection_norm_decomposition`) can be assembled into M3.2 without a conditional
independence hypothesis.  The results here are `private`; promoting them to a milestone binding is
the assembly PR's job (and needs `roadmap.json`, which this lane must not touch).

**Honest scope limits**: the results are for `i ≤ k` and `i + k ≤ n`; for `i + k > n` the statement is
false and the counterexample `stars_dependent_four_three_two` of `M3_JohnsonScheme.lean` is the
witness.  The `i = k` case (`n ≥ 2i` is still assumed in the §4 machinery) is in fact true without
that hypothesis, but nothing here depends on it. -/

end T0EKR.Proofs
