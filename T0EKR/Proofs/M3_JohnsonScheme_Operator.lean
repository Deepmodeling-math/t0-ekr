import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic
import T0EKR.Spec

/-!
# T0EKR.Proofs.M3_JohnsonScheme_Operator — `W_{i,k}ᵀ W_{i,k}` on the star filtration (M3.2)

Blueprint `w7/BLUEPRINT_M32.md` §3.1 items 1–2, operator layer.  `M3_JohnsonScheme_Gram.lean`
proves the *matrix elements* `(W_{i,k}ᵀ W_{i,k})_{S,T} = C(n − |S ∪ T|, k − |S ∪ T|)`.  Here the
same object is realised as an **operator on functions on the `k`-th layer**,

```
(W_{i,k}ᵀ W_{i,k} f)(A) = Σ_{S ⊆ A, |S| = i} Σ_{B ⊇ S, |B| = k} f(B)  =  ⟨u_S, f⟩ summed
```

and we prove:

* `starGramOp_starFun` — the operator on a star generator is the explicit star-basis combination
  `W_{i,k}ᵀ W_{i,k} u_T = Σ_{|S| = i} C(n − |S ∪ T|, k − |S ∪ T|) • u_S`
  (this is the operator form of the goal-1 matrix identity);
* `starSpan_le_comap` — **`F_i`-invariance**: `W_{i,k}ᵀ W_{i,k}` preserves
  `F_i = span{u_S : |S| = i}`, hence also `V_i = span{u_S : |S| ≤ i}`;
* `starGramOp_starFun_empty` — an explicit **verified instance of Lemma A.1** at `j = 0`:
  on `E_0 = F_0 = ℚ·u_∅` the operator is the scalar
  `C(k−0, k−i)·C(n−i−0, k−i) = C(k,k−i)·C(n−i,k−i)` predicted by the blueprint:
  `W_{i,k}ᵀ W_{i,k} u_∅ = C(k,k−i)·C(n−i,k−i) • u_∅`.

Everything is `private`; no milestone binding is declared.  See `REPORT.md` for the precise
statement of the remaining gap (the `E_j` decomposition and Godsil–Meagher (6.11)).
-/

namespace T0EKR.Proofs

/-! ## 1. The counting engine (star families, Wilson's formula) -/

/-- The `i`-star at `S`: all `k`-subsets of `Fin n` containing `S` (support of `u_S`). -/
private def starFamily (n k : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (T0EKR.uniformSubsets n k).filter (fun A => S ⊆ A)

/-- Membership in a star family. -/
private theorem mem_starFamily {n k : ℕ} {S A : Finset (Fin n)} :
    A ∈ starFamily n k S ↔ A.card = k ∧ S ⊆ A := by
  simp [starFamily, T0EKR.uniformSubsets, Finset.mem_powersetCard]

/-- Membership in the `k`-th layer. -/
private theorem mem_uniformSubsets {n k : ℕ} {A : Finset (Fin n)} :
    A ∈ T0EKR.uniformSubsets n k ↔ A.card = k := by
  simp [T0EKR.uniformSubsets, Finset.mem_powersetCard]

/-- The star at `S` is the containment filter inside the `k`-th layer. -/
private theorem starFamily_eq_filter (n k : ℕ) (S : Finset (Fin n)) :
    starFamily n k S =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => S ⊆ A) := rfl

/-- Intersecting two stars is containing their union. -/
private theorem starFamily_inter_eq (n k : ℕ) (S T : Finset (Fin n)) :
    starFamily n k S ∩ starFamily n k T
      = (T0EKR.uniformSubsets n k).filter (fun A => S ∪ T ⊆ A) := by
  ext A
  rw [Finset.mem_inter, mem_starFamily, mem_starFamily, Finset.mem_filter, mem_uniformSubsets,
    Finset.union_subset_iff]
  tauto

/-- **Wilson's formula / the star Gram entry**, valid in both regimes. -/
private theorem card_starFamily_inter {n k : ℕ} {S T : Finset (Fin n)}
    (hST : (S ∪ T).card ≤ k) :
    (starFamily n k S ∩ starFamily n k T).card
      = Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) := by
  have h := Finset.card_filter_powersetCard_subset (S ∪ T) (Finset.univ : Finset (Fin n)) k
    (Finset.subset_univ (S ∪ T)) hST
  simpa [starFamily_inter_eq, T0EKR.uniformSubsets, Finset.card_univ, Fintype.card_fin] using h

/-- The star Gram entry as a single explicit function, with the `0` regime included:
no `k`-set can contain `S ∪ T` when `|S ∪ T| > k`. -/
private def GramFun (n k : ℕ) (S T : Finset (Fin n)) : ℕ :=
  if (S ∪ T).card ≤ k then Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) else 0

/-- **Wilson's formula, unconditionally.** -/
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

/-! ## 2. The operator `W_{i,k}ᵀ W_{i,k}` on the `k`-th layer -/

/-- The star indicator `u_S` as a function on all subsets (vanishing off the `k`-th layer). -/
private def starFun (n k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) → ℚ :=
  fun B => if B ∈ starFamily n k S then 1 else 0

/-- On the `k`-th layer, `u_S` is the indicator of `S ⊆ ·`. -/
private theorem starFun_eq_ite {n k : ℕ} {S B : Finset (Fin n)} (hB : B.card = k) :
    starFun n k S B = if S ⊆ B then 1 else 0 := by
  rw [starFun]
  by_cases h : S ⊆ B <;> simp [mem_starFamily, hB, h]

/-- Star generators vanish off the `k`-th layer. -/
private theorem starFun_apply_of_card_ne {n k : ℕ} {S B : Finset (Fin n)} (hB : B.card ≠ k) :
    starFun n k S B = 0 := by
  rw [starFun]
  exact ite_eq_right (fun h => hB (mem_starFamily.mp h).1)

/-- **`W_{i,k}ᵀ W_{i,k}` as an operator.**  Applying `W_{i,k}` (sum over `k`-sets containing a fixed
`i`-set) and then `W_{i,k}ᵀ` (sum over `i`-sets contained in `A`):

`(W_{i,k}ᵀ W_{i,k} f)(A) = Σ_{S ⊆ A, |S| = i} Σ_{B ⊇ S, |B| = k} f B`. -/
private def starGramOp (n k i : ℕ) (f : Finset (Fin n) → ℚ) : Finset (Fin n) → ℚ :=
  fun A => if A.card = k then
      ∑ S ∈ A.powersetCard i, ∑ B ∈ (T0EKR.uniformSubsets n k).filter (fun B => S ⊆ B), f B
    else 0

/-- Pairing a star generator against a star: the inner sum of the operator. -/
private theorem sum_starFun_filter_eq_GramFun {n k : ℕ} {S T : Finset (Fin n)} :
    (∑ B ∈ (T0EKR.uniformSubsets n k).filter (fun B => S ⊆ B), starFun n k T B)
      = (GramFun n k S T : ℚ) := by
  simp only [starFun]
  rw [Finset.sum_boole]
  have hfilter : ((T0EKR.uniformSubsets n k).filter (fun B => S ⊆ B)).filter
        (fun B => B ∈ starFamily n k T) = starFamily n k S ∩ starFamily n k T := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_inter, starFamily]
  rw [hfilter, card_starFamily_inter_eq_GramFun]

/-- The layer restricted to the subsets of `A` (the inclusion `W_{i,k}` is indexed by these). -/
private theorem uniformSubsets_filter_subset_eq_powersetCard {n k i : ℕ} {A : Finset (Fin n)}
    (_hA : A.card = k) :
    (T0EKR.uniformSubsets n i).filter (fun S => S ⊆ A) = A.powersetCard i := by
  ext S
  simp only [Finset.mem_filter, T0EKR.uniformSubsets, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  tauto

/-- Evaluating the star-basis expansion at a `k`-set: only the stars contained in `A` survive. -/
private theorem sum_smul_starFun_apply {n k i : ℕ} {A : Finset (Fin n)} (hA : A.card = k)
    (T : Finset (Fin n)) :
    (∑ S ∈ T0EKR.uniformSubsets n i, (GramFun n k S T : ℚ) • starFun n k S) A
      = ∑ S ∈ A.powersetCard i, (GramFun n k S T : ℚ) := by
  rw [Finset.sum_apply]
  have hpt : ∀ S : Finset (Fin n),
      ((GramFun n k S T : ℚ) • starFun n k S) A
        = if S ⊆ A then (GramFun n k S T : ℚ) else 0 := by
    intro S
    rw [Pi.smul_apply, smul_eq_mul, starFun_eq_ite hA]
    by_cases h : S ⊆ A <;> simp [h]
  rw [Finset.sum_congr rfl (fun S _ => hpt S), ← Finset.sum_filter,
    uniformSubsets_filter_subset_eq_powersetCard hA]

/-- **The operator on a star generator** (operator form of the goal-1 matrix identity):
`W_{i,k}ᵀ W_{i,k} u_T = Σ_{|S| = i} C(n − |S ∪ T|, k − |S ∪ T|) • u_S`. -/
private theorem starGramOp_starFun {n k i : ℕ} (T : Finset (Fin n)) :
    starGramOp n k i (starFun n k T)
      = ∑ S ∈ T0EKR.uniformSubsets n i, (GramFun n k S T : ℚ) • starFun n k S := by
  funext A
  by_cases hA : A.card = k
  · rw [starGramOp]
    rw [ite_eq_left hA]
    have hinner : ∀ S ∈ A.powersetCard i,
        (∑ B ∈ (T0EKR.uniformSubsets n k).filter (fun B => S ⊆ B), starFun n k T B)
          = (GramFun n k S T : ℚ) := fun S _ => sum_starFun_filter_eq_GramFun
    rw [Finset.sum_congr rfl hinner]
    rw [sum_smul_starFun_apply hA T]
  · rw [starGramOp, ite_eq_right hA, Finset.sum_apply]
    rw [Finset.sum_eq_zero (fun S _ => ?_)]
    rw [Pi.smul_apply, starFun_apply_of_card_ne hA, smul_zero]

/-! ## 3. `F_i`-invariance of `W_{i,k}ᵀ W_{i,k}` -/

/-- `F_i = span{u_S : |S| = i}`, the star layer of the Johnson filtration. -/
private def starSpan (n k i : ℕ) : Submodule ℚ (Finset (Fin n) → ℚ) :=
  Submodule.span ℚ (Set.range (fun S : {S : Finset (Fin n) // S.card = i} => starFun n k S.1))

/-- Generation of `F_i` by its stars. -/
private theorem starFun_mem_starSpan {n k i : ℕ} {S : Finset (Fin n)} (hS : S.card = i) :
    starFun n k S ∈ starSpan n k i :=
  Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩

/-- **`F_i`-invariance**: `W_{i,k}ᵀ W_{i,k}` is a `ℚ`-linear endomorphism of `F_i`; concretely, it
sends every star `u_T` into `F_i`. -/
private theorem starGramOp_starFun_mem_starSpan {n k i : ℕ} (T : Finset (Fin n)) :
    starGramOp n k i (starFun n k T) ∈ starSpan n k i := by
  rw [starGramOp_starFun]
  refine Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ ?_
  exact starFun_mem_starSpan (mem_uniformSubsets.mp hS)

/-- `W_{i,k}ᵀ W_{i,k}` is `ℚ`-linear on the function space of the `k`-th layer. -/
private def starGramLM (n k i : ℕ) :
    (Finset (Fin n) → ℚ) →ₗ[ℚ] (Finset (Fin n) → ℚ) where
  toFun := starGramOp n k i
  map_add' f g := by
    funext A
    simp only [starGramOp, Pi.add_apply]
    split_ifs
    · simp only [Finset.sum_add_distrib]
    · ring
  map_smul' c f := by
    funext A
    simp only [starGramOp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
    · ring

/-- **`F_i`-invariance in span form.** -/
private theorem starSpan_le_comap (n k i : ℕ) :
    starSpan n k i ≤ (starSpan n k i).comap (starGramLM n k i) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  exact Submodule.mem_comap.mpr (starGramOp_starFun_mem_starSpan S)

/-! ## 4. A verified instance of Lemma A.1: the scalar on `E_0 = F_0`

Lemma A.1 (blueprint §1, paper Appendix A) predicts that on `E_j` the operator `W_{i,k}ᵀ W_{i,k}`
is the scalar `C(k−j, k−i)·C(n−i−j, k−i)` (and `0` for `j > i`).  For `j = 0` the space `E_0 = F_0`
is one-dimensional (`= ℚ·u_∅`), and the predicted scalar is `C(k,k−i)·C(n−i,k−i)`, which we verify
here by pure counting. -/

/-- `Σ_{|S| = i} u_S = C(k,i) • u_∅` (each `k`-set contains `C(k,i)` `i`-subsets). -/
private theorem sum_starFun_eq_smul_starFun_empty {n k i : ℕ} (_hik : i ≤ k) :
    (∑ S ∈ T0EKR.uniformSubsets n i, starFun n k S)
      = (Nat.choose k i : ℚ) • starFun n k ∅ := by
  funext A
  rw [Finset.sum_apply]
  by_cases hA : A.card = k
  · have h1 : ∀ S ∈ T0EKR.uniformSubsets n i, starFun n k S A = if S ⊆ A then (1 : ℚ) else 0 :=
      fun S _ => starFun_eq_ite hA
    rw [Finset.sum_congr rfl h1, Finset.sum_boole]
    rw [uniformSubsets_filter_subset_eq_powersetCard hA, Finset.card_powersetCard, hA]
    rw [Pi.smul_apply, smul_eq_mul, starFun_eq_ite hA]
    simp [Finset.empty_subset]
  · refine ?_
    have h1 : ∀ S ∈ T0EKR.uniformSubsets n i, starFun n k S A = 0 :=
      fun S _ => starFun_apply_of_card_ne hA
    rw [Finset.sum_congr rfl h1, Finset.sum_const_zero]
    rw [Pi.smul_apply, starFun_apply_of_card_ne hA, smul_zero]

/-- **Lemma A.1 at `j = 0`** (checked instance): `W_{i,k}ᵀ W_{i,k} u_∅` is the scalar
`C(k−0, k−i)·C(n−i−0, k−i) = C(k,k−i)·C(n−i,k−i)` prescribed by the blueprint. -/
private theorem starGramOp_starFun_empty {n k i : ℕ} (hik : i ≤ k) :
    starGramOp n k i (starFun n k ∅)
      = ((Nat.choose (k - 0) (k - i) * Nat.choose (n - i - 0) (k - i) : ℕ) : ℚ)
          • starFun n k ∅ := by
  rw [starGramOp_starFun]
  have hconst : ∀ S ∈ T0EKR.uniformSubsets n i, (GramFun n k S ∅ : ℚ)
      = ((Nat.choose (n - i) (k - i) : ℕ) : ℚ) := by
    intro S hS
    have hcard : S.card = i := mem_uniformSubsets.mp hS
    rw [GramFun, ite_eq_left (by rw [Finset.union_empty, hcard]; exact hik),
      Finset.union_empty, hcard]
  rw [Finset.sum_congr rfl (fun S hS => by rw [hconst S hS]), ← Finset.smul_sum,
    sum_starFun_eq_smul_starFun_empty hik, smul_smul]
  have hcoef : Nat.choose (k - 0) (k - i) * Nat.choose (n - i - 0) (k - i)
      = Nat.choose (n - i) (k - i) * Nat.choose k i := by
    rw [Nat.sub_zero, Nat.sub_zero, (Nat.choose_symm hik).symm, Nat.mul_comm]
  rw [hcoef, Nat.cast_mul]

/-- `E_0 = F_0` is the line `ℚ·u_∅` (there is exactly one `0`-set). -/
private theorem starSpan_zero_eq (n k : ℕ) :
    starSpan n k 0 = Submodule.span ℚ ({starFun n k ∅} : Set (Finset (Fin n) → ℚ)) := by
  unfold starSpan
  congr 1
  ext f
  constructor
  · rintro ⟨S, rfl⟩
    have hS : S.1 = ∅ := Finset.card_eq_zero.mp S.2
    rw [Set.mem_singleton_iff]
    simp only [hS]
  · intro hf
    exact ⟨⟨∅, rfl⟩, hf.symm⟩

/-- **Lemma A.1 on `E_0`** (checked instance, span form): every `v ∈ E_0 = F_0` is an eigenvector of
`W_{i,k}ᵀ W_{i,k}` with the blueprint's scalar `C(k−0, k−i)·C(n−i−0, k−i)`. -/
private theorem starGramLM_eq_smul_of_mem_starSpan_zero {n k i : ℕ} (hik : i ≤ k)
    {v : Finset (Fin n) → ℚ} (hv : v ∈ starSpan n k 0) :
    starGramLM n k i v
      = ((Nat.choose (k - 0) (k - i) * Nat.choose (n - i - 0) (k - i) : ℕ) : ℚ) • v := by
  rw [starSpan_zero_eq] at hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul]
  change a • starGramOp n k i (starFun n k ∅)
    = ((Nat.choose (k - 0) (k - i) * Nat.choose (n - i - 0) (k - i) : ℕ) : ℚ)
        • (a • starFun n k ∅)
  rw [starGramOp_starFun_empty hik, smul_comm]

/-! ## 5. `V_i = F_i`: the two star spans coincide

The blueprint's `F_i` (`span{u_S : |S| = i}`) and the auxiliary `V_i = span{u_S : |S| ≤ i}` coincide when
`i ≤ k`.  The content is the **shadow identity** `Σ_{S ⊇ T, |S| = i} u_S = C(k−|T|, i−|T|) • u_T`
(every `k`-set containing `T` contains `C(k−|T|, i−|T|)` `i`-subsets containing `T`), which solves for `u_T`
because the binomial is positive.  This closes the `V_i = F_i` TODO recorded in
`w7/t0spec/T0EKR/Proofs/M3_JohnsonScheme_Spectral.lean` §5. -/

/-- **Shadow identity**: summing the `i`-stars over the `i`-sets containing `T` multiplies `u_T` by the number
of `i`-subsets of a `k`-set containing `T`. -/
private theorem sum_starFun_filter_subset_eq_smul {n k i : ℕ} {T : Finset (Fin n)}
    (hTi : T.card ≤ i) (_hik : i ≤ k) :
    (∑ S ∈ (T0EKR.uniformSubsets n i).filter (fun S => T ⊆ S), starFun n k S)
      = (Nat.choose (k - T.card) (i - T.card) : ℚ) • starFun n k T := by
  funext A
  rw [Finset.sum_apply]
  by_cases hA : A.card = k
  · have h1 : ∀ S ∈ (T0EKR.uniformSubsets n i).filter (fun S => T ⊆ S),
        starFun n k S A = if S ⊆ A then (1 : ℚ) else 0 := fun S _ => starFun_eq_ite hA
    rw [Finset.sum_congr rfl h1, Finset.sum_boole, Finset.filter_filter]
    have hset : (T0EKR.uniformSubsets n i).filter (fun S => T ⊆ S ∧ S ⊆ A)
        = (A.powersetCard i).filter (fun S => T ⊆ S) := by
      ext S
      simp only [Finset.mem_filter, T0EKR.uniformSubsets, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      tauto
    rw [hset, Pi.smul_apply, smul_eq_mul, starFun_eq_ite hA]
    by_cases hTA : T ⊆ A
    · rw [ite_eq_left hTA, Finset.card_filter_powersetCard_subset T A i hTA hTi, hA, mul_one]
    · rw [ite_eq_right hTA, mul_zero, Nat.cast_eq_zero]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
      intro S hS
      rw [Finset.mem_filter] at hS
      exact hTA (hS.2.trans (Finset.mem_powersetCard.mp hS.1).1)
  · rw [Finset.sum_eq_zero (fun S _ => starFun_apply_of_card_ne hA)]
    rw [Pi.smul_apply, smul_eq_mul, starFun_apply_of_card_ne hA, mul_zero]

/-- `V_i = span{u_S : |S| ≤ i}` (the auxiliary filtration of the sibling branch). -/
private def starFiltration (n k i : ℕ) : Submodule ℚ (Finset (Fin n) → ℚ) :=
  Submodule.span ℚ (Set.range (fun S : {S : Finset (Fin n) // S.card ≤ i} => starFun n k S.1))

/-- `F_i ≤ V_i`. -/
private theorem starSpan_le_starFiltration (n k i : ℕ) : starSpan n k i ≤ starFiltration n k i := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨S, le_of_eq hS⟩, rfl⟩

/-- `V_i ≤ F_i` for `i ≤ k`, by solving the shadow identity for `u_T`. -/
private theorem starFiltration_le_starSpan {n k i : ℕ} (hik : i ≤ k) :
    starFiltration n k i ≤ starSpan n k i := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨T, hTi⟩, rfl⟩
  have hCpos : 0 < Nat.choose (k - T.card) (i - T.card) := Nat.choose_pos (by omega)
  have hC : ((Nat.choose (k - T.card) (i - T.card) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hCpos)
  have hmem : ((Nat.choose (k - T.card) (i - T.card) : ℕ) : ℚ) • starFun n k T
      ∈ starSpan n k i := by
    rw [← sum_starFun_filter_subset_eq_smul hTi hik]
    refine Submodule.sum_mem _ fun S hS => ?_
    rw [Finset.mem_filter] at hS
    exact starFun_mem_starSpan (mem_uniformSubsets.mp hS.1)
  show starFun n k T ∈ starSpan n k i
  have hsplit : starFun n k T
      = (((Nat.choose (k - T.card) (i - T.card) : ℕ) : ℚ))⁻¹
        • (((Nat.choose (k - T.card) (i - T.card) : ℕ) : ℚ) • starFun n k T) := by
    rw [inv_smul_smul₀ hC]
  rw [hsplit]
  exact Submodule.smul_mem _ _ hmem

/-- **`V_i = F_i`** (blueprint §0: `F_i = span{u_S : |S| = i}`; `i ≤ k`). -/
private theorem starFiltration_eq_starSpan {n k i : ℕ} (hik : i ≤ k) :
    starFiltration n k i = starSpan n k i :=
  le_antisymm (starFiltration_le_starSpan hik) (starSpan_le_starFiltration n k i)

end T0EKR.Proofs
