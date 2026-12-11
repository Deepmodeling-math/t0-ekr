import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Linarith
import T0EKR.Spec
import T0EKR.Subproblems

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace T0EKR.Proofs

/-! ## 1. Counting engine and spectral facts (private copies) -/

/-- The `i`-star at `S`: all `k`-subsets of `Fin n` containing `S`. -/
private def starFamily (n k : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (T0EKR.uniformSubsets n k).filter (fun A => S ⊆ A)

private theorem mem_starFamily {n k : ℕ} {S A : Finset (Fin n)} :
    A ∈ starFamily n k S ↔ A.card = k ∧ S ⊆ A := by
  simp [starFamily, T0EKR.uniformSubsets, Finset.mem_powersetCard]

private theorem mem_uniformSubsets {n k : ℕ} {A : Finset (Fin n)} :
    A ∈ T0EKR.uniformSubsets n k ↔ A.card = k := by
  simp [T0EKR.uniformSubsets, Finset.mem_powersetCard]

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

/-- The star indicator as a function on the `k`-th layer (`u_S`). -/
private def starFun (n k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) → ℚ :=
  fun B => if B ∈ starFamily n k S then 1 else 0

private theorem starFun_eq_zero_of_card_ne {n k : ℕ} {S B : Finset (Fin n)} (hB : B.card ≠ k) :
    starFun n k S B = 0 := by
  rw [starFun]
  exact ite_eq_right (fun h => hB (mem_starFamily.mp h).1)

private theorem starFun_eq_ite {n k : ℕ} {S B : Finset (Fin n)} (hB : B.card = k) :
    starFun n k S B = if S ⊆ B then 1 else 0 := by
  rw [starFun]
  by_cases h : S ⊆ B <;> simp [mem_starFamily, hB, h]

/-- The Kneser operator `A` on functions of the `k`-th layer:
`(A f)(B) = Σ_{A : |A| = k, A ∩ B = ∅} f A`. -/
private def kneserOp (n k : ℕ) (f : Finset (Fin n) → ℚ) : Finset (Fin n) → ℚ :=
  fun B => if B.card = k then
    ∑ A ∈ (T0EKR.uniformSubsets n k).filter (fun A => Disjoint A B), f A else 0

private theorem sum_starFun_of_card {n k : ℕ} {S : Finset (Fin n)}
    {X : Finset (Finset (Fin n))} (hX : ∀ A ∈ X, A.card = k) :
    (∑ A ∈ X, starFun n k S A) = ((X.filter (fun A => S ⊆ A)).card : ℚ) := by
  have h1 : (∑ A ∈ X, starFun n k S A) = ∑ A ∈ X, (if S ⊆ A then (1 : ℚ) else 0) :=
    Finset.sum_congr rfl fun A hA => starFun_eq_ite (hX A hA)
  rw [h1, Finset.sum_boole]

private theorem kneserOp_starFun_apply {n k : ℕ} {S B : Finset (Fin n)} (hB : B.card = k) :
    kneserOp n k (starFun n k S) B
      = ((starFamily n k S).filter (fun A => Disjoint A B)).card := by
  rw [kneserOp]
  split_ifs
  rw [sum_starFun_of_card (fun A hA => mem_uniformSubsets.mp (Finset.mem_filter.mp hA).1)]
  rw [Finset.filter_filter, ← filter_starFamily_eq_filter_uniformSubsets]

private theorem sum_powerset_neg_one_pow_card_rat {α : Type*} [DecidableEq α] {x : Finset α} :
    (∑ m ∈ x.powerset, (-1 : ℚ) ^ m.card) = if x = ∅ then 1 else 0 := by
  have hcast : ((∑ m ∈ x.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℚ)
      = ∑ m ∈ x.powerset, (-1 : ℚ) ^ m.card := by
    push_cast
    rfl
  rw [← hcast, Finset.sum_powerset_neg_one_pow_card]
  by_cases hx : x = ∅ <;> simp [hx]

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

private theorem sum_smul_starFun_apply {n k : ℕ} {S B : Finset (Fin n)} {c : ℚ} :
    (∑ R ∈ S.powerset, (c * (-1 : ℚ) ^ R.card) • starFun n k R) B
      = c * ∑ R ∈ S.powerset, (-1 : ℚ) ^ R.card * starFun n k R B := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **The engine identity (function form).**  For `|S| ≤ k`,
`A u_S = C(n−k−|S|, k−|S|) · Σ_{R ⊆ S} (−1)^{|R|} u_R`, whose `R = S` term has coefficient
`(−1)^{|S|} C(n−k−|S|, k−|S|)` — the scalar of `A` on `F_{|S|}/F_{|S|−1}`. -/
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

/-- `A` as a `ℚ`-linear map on the function space of the `k`-th layer. -/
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

/-- The star filtration `V i = span{u_S : |S| ≤ i}` (blueprint's `F_i`, increasing in `i`). -/
private def starFiltration (n k i : ℕ) : Submodule ℚ (Finset (Fin n) → ℚ) :=
  Submodule.span ℚ (Set.range (fun S : {S : Finset (Fin n) // S.card ≤ i} => starFun n k S.1))

private theorem starFun_mem_filtration {n k i : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ i) :
    starFun n k S ∈ starFiltration n k i :=
  Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩

private theorem starFiltration_mono {n k i j : ℕ} (h : i ≤ j) :
    starFiltration n k i ≤ starFiltration n k j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  exact starFun_mem_filtration (hS.trans h)

/-- **The scalar action modulo the previous layer.**  `A u_S − λ_{|S|} u_S ∈ V(|S| − 1)`. -/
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


/-! ## 2. The eigenvalue layer: `E i = V i ⊓ ker (A − λ i)` and `V i = V(i−1) ⊔ E i`

Blueprint §0: on `F_i / F_{i−1}` the Kneser operator `A` acts by the scalar
`λ i = (−1)^i C(n−k−i, k−i)`.  We package the corresponding *eigenspace* purely as
`E i := V i ⊓ ker (A − λ i · 1)`; no Gram–Schmidt and no explicit orthogonal basis is needed
(so this file does not depend on the `V i = span{u_S : |S| = i}` identification).

The two ingredients beyond §1 are
* `λ` is injective on `{0,…,k}` when `2k < n` (binomials are strictly antitone in `i`), and
* `(A − λ i)(V i) ≤ V(i−1)` (the layer-by-layer triangularity).

Together they give `E i ⊓ V(i−1) = ⊥` by descending induction, and — using
finite-dimensionality of `V(i−1)` — the direct-sum decomposition `V i = V(i−1) ⊔ E i`. -/

/-- The `i`-th Kneser eigenvalue `λ i = (−1)^i C(n−k−i, k−i)`. -/
private def lam (n k i : ℕ) : ℚ := (-1 : ℚ) ^ i * (Nat.choose (n - k - i) (k - i) : ℚ)

/-- `((−1)^m)² = 1`, used to strip signs from `λ`. -/
private theorem neg_one_pow_sq (m : ℕ) : (((-1 : ℚ) ^ m) ^ 2) = 1 := by
  rw [← pow_mul, show m * 2 = 2 * m by omega, pow_mul]
  norm_num

private theorem lam_sq (n k i : ℕ) :
    lam n k i ^ 2 = (Nat.choose (n - k - i) (k - i) : ℚ) ^ 2 := by
  rw [lam, mul_pow, neg_one_pow_sq, one_mul]

/-- Single-step strict antitonicity of `t ↦ C(n−k−t, k−t)`: `C(m−1, r−1) < C(m, r)`. -/
private theorem choose_pred_pred_lt (m r : ℕ) (hr : 0 < r) (hrm : r < m) :
    Nat.choose (m - 1) (r - 1) < Nat.choose m r := by
  have hm1 : m - 1 + 1 = m := by omega
  have hr1 : r - 1 + 1 = r := by omega
  have key := Nat.add_one_mul_choose_eq (m - 1) (r - 1)
  rw [hm1, hr1] at key
  have hcast : ((Nat.choose (m - 1) (r - 1) : ℚ) * m) = (Nat.choose m r : ℚ) * r := by
    have h2 : ((m * Nat.choose (m - 1) (r - 1) : ℕ) : ℚ)
        = ((Nat.choose m r * r : ℕ) : ℚ) := by rw [key]
    push_cast at h2
    linarith [h2]
  have hcpos : (0 : ℚ) < (Nat.choose m r : ℚ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt hrm)
  have hlt : (Nat.choose m r : ℚ) * r < (Nat.choose m r : ℚ) * m :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hrm) hcpos
  rw [← hcast] at hlt
  have hmpos : (0 : ℚ) ≤ (m : ℚ) := by positivity
  exact_mod_cast lt_of_mul_lt_mul_right hlt hmpos

/-- Single-step strict antitonicity of the layer binomial `t ↦ C(n−k−t, k−t)` (for `t < k`). -/
private theorem choose_step_lt {n k t : ℕ} (ht : t + 1 ≤ k) (hn : 2 * k < n) :
    Nat.choose (n - k - (t + 1)) (k - (t + 1)) < Nat.choose (n - k - t) (k - t) := by
  have hm : n - k - (t + 1) = (n - k - t) - 1 := by omega
  have hr : k - (t + 1) = (k - t) - 1 := by omega
  rw [hm, hr]
  refine choose_pred_pred_lt _ _ (by omega) (by omega)

/-- Strict antitonicity of the layer binomials: for `j < i ≤ k` and `2k < n`,
`C(n−k−i, k−i) < C(n−k−j, k−j)`. -/
private theorem choose_anti {n k j i : ℕ} (hji : j < i) (hik : i ≤ k) (hn : 2 * k < n) :
    Nat.choose (n - k - i) (k - i) < Nat.choose (n - k - j) (k - j) := by
  have key : ∀ i, j + 1 ≤ i → i ≤ k →
      Nat.choose (n - k - i) (k - i) < Nat.choose (n - k - j) (k - j) := by
    intro i hi1
    induction i, hi1 using Nat.le_induction with
    | base =>
      intro _
      exact choose_step_lt (n := n) (k := k) (t := j) (by omega) hn
    | succ m hm ih =>
      intro hk
      exact lt_trans (choose_step_lt (n := n) (k := k) (t := m) (by omega) hn) (ih (by omega))
  exact key i (by omega) hik

private theorem choose_layer_pos {n k i : ℕ} (hik : i ≤ k) (hn : 2 * k < n) :
    (0 : ℚ) < (Nat.choose (n - k - i) (k - i) : ℚ) := by
  exact_mod_cast Nat.choose_pos (by omega)

/-- **Injectivity of the layer eigenvalue map.**  For `j < i ≤ k` and `2k < n`, `λ i ≠ λ j`.
This is the spectral input that makes the layer decomposition direct. -/
private theorem lam_ne {n k i j : ℕ} (hji : j < i) (hik : i ≤ k) (hn : 2 * k < n) :
    lam n k i ≠ lam n k j := by
  intro h
  have h1 : (Nat.choose (n - k - i) (k - i) : ℚ) ^ 2
      = (Nat.choose (n - k - j) (k - j) : ℚ) ^ 2 := by
    have h2 := congrArg (fun t : ℚ => t ^ 2) h
    rwa [lam_sq, lam_sq] at h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h3 | h3
  · have hlt : (Nat.choose (n - k - i) (k - i) : ℚ)
        < (Nat.choose (n - k - j) (k - j) : ℚ) := by
      exact_mod_cast choose_anti hji hik hn
    exact absurd (hlt.trans_le h3.ge) (lt_irrefl _)
  · have hpos : (0 : ℚ) < (Nat.choose (n - k - i) (k - i) : ℚ) := choose_layer_pos hik hn
    have hpos2 : (0 : ℚ) < (Nat.choose (n - k - j) (k - j) : ℚ) :=
      choose_layer_pos (le_of_lt (lt_of_lt_of_le hji hik)) hn
    linarith

/-- **The eigenvalue mismatch at the generator level.**  For `|S| ≤ i ≤ k`,
`A u_S − λ i · u_S ∈ V(i−1)`: split `λ_{|S|}` off the scalar action of §1 and use `λ_{|S|} = λ i`
when `|S| = i` (otherwise `u_S` already lies in `V(i−1)`). -/
private theorem kneserOp_sub_lam_starFun_mem {n k i : ℕ} (hik : i ≤ k) {S : Finset (Fin n)}
    (hS : S.card ≤ i) :
    kneserOp n k (starFun n k S) - lam n k i • starFun n k S ∈ starFiltration n k (i - 1) := by
  have hSk : S.card ≤ k := hS.trans hik
  have hdiff : kneserOp n k (starFun n k S) - lam n k S.card • starFun n k S
      ∈ starFiltration n k (S.card - 1) := by
    have h := kneserOp_starFun_sub_smul_mem (n := n) (k := k) (S := S) hSk
    simpa only [lam] using h
  have hdecomp : kneserOp n k (starFun n k S) - lam n k i • starFun n k S
      = (kneserOp n k (starFun n k S) - lam n k S.card • starFun n k S)
        + (lam n k S.card - lam n k i) • starFun n k S := by
    rw [sub_smul]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [hdecomp]
  by_cases hcard : S.card = i
  · rw [hcard] at hdiff ⊢
    exact Submodule.add_mem _ hdiff (by rw [sub_self, zero_smul]; exact Submodule.zero_mem _)
  · have hlt : S.card < i := lt_of_le_of_ne hS hcard
    have hi1 : 1 ≤ i := by omega
    refine Submodule.add_mem _
      (starFiltration_mono (by omega : S.card - 1 ≤ i - 1) hdiff) ?_
    exact Submodule.smul_mem _ _
      (starFiltration_mono (by omega : S.card ≤ i - 1) (starFun_mem_filtration (i := S.card) le_rfl))

/-- **`A = λ i` modulo the previous layer.**  `(A − λ i · 1)(V i) ≤ V(i−1)`; equivalently every
element of the `i`-th layer is an eigenvector of `A` up to `V(i−1)`. -/
private theorem kneserLM_sub_lam_mem {n k i : ℕ} (hik : i ≤ k) {v : Finset (Fin n) → ℚ}
    (hv : v ∈ starFiltration n k i) :
    kneserLM n k v - lam n k i • v ∈ starFiltration n k (i - 1) := by
  have hle : starFiltration n k i ≤ (starFiltration n k (i - 1)).comap
      (kneserLM n k - lam n k i • LinearMap.id) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨⟨S, hS⟩, rfl⟩
    change kneserOp n k (starFun n k S) - lam n k i • starFun n k S
      ∈ starFiltration n k (i - 1)
    exact kneserOp_sub_lam_starFun_mem hik hS
  have h := hle hv
  rwa [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h

/-- The `i`-th spectral layer `E i = V i ⊓ ker (A − λ i · 1)` (the blueprint's `E_i`). -/
private def kneserEigenspace (n k i : ℕ) : Submodule ℚ (Finset (Fin n) → ℚ) :=
  starFiltration n k i ⊓ LinearMap.ker (kneserLM n k - lam n k i • LinearMap.id)

private theorem mem_kneserEigenspace {n k i : ℕ} {v : Finset (Fin n) → ℚ} :
    v ∈ kneserEigenspace n k i ↔ v ∈ starFiltration n k i ∧ kneserLM n k v = lam n k i • v := by
  rw [kneserEigenspace, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h2
    exact sub_eq_zero.mp h2
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h2,
      sub_self]⟩

/-- **`A` acts on `E i` by the scalar `λ i`.** -/
private theorem kneserEigenspace_scalar {n k i : ℕ} {v : Finset (Fin n) → ℚ}
    (hv : v ∈ kneserEigenspace n k i) : kneserLM n k v = lam n k i • v :=
  (mem_kneserEigenspace.mp hv).2

private theorem kneserEigenspace_le_filtration (n k i : ℕ) :
    kneserEigenspace n k i ≤ starFiltration n k i :=
  inf_le_left

/-- `E i` is `A`-invariant (it is an eigenspace). -/
private theorem kneserEigenspace_invariant (n k i : ℕ) :
    kneserEigenspace n k i ≤ (kneserEigenspace n k i).comap (kneserLM n k) := by
  intro v hv
  rw [Submodule.mem_comap, mem_kneserEigenspace] at *
  refine ⟨?_, ?_⟩
  · rw [hv.2]
    exact Submodule.smul_mem _ _ hv.1
  · rw [hv.2, LinearMap.map_smul, hv.2]

/-- `A u_∅ = λ 0 · u_∅`: the `0`-th layer is a genuine eigenspace of `A`. -/
private theorem kneserOp_starFun_empty {n k : ℕ} :
    kneserOp n k (starFun n k ∅) = lam n k 0 • starFun n k ∅ := by
  have h := kneserOp_starFun (n := n) (k := k) (S := (∅ : Finset (Fin n))) (by simp)
  rw [h, Finset.powerset_empty, Finset.sum_singleton, lam]
  simp

private theorem filtration_zero_le_eigenspace {n k : ℕ} :
    starFiltration n k 0 ≤ kneserEigenspace n k 0 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  subst hS0
  change starFun n k ∅ ∈ kneserEigenspace n k 0
  rw [mem_kneserEigenspace]
  exact ⟨starFun_mem_filtration hS, kneserOp_starFun_empty⟩

/-- **`E 0 = V 0`** (the `0`-th layer is a full eigenspace of `A`). -/
private theorem kneserEigenspace_zero_eq (n k : ℕ) :
    kneserEigenspace n k 0 = starFiltration n k 0 :=
  le_antisymm (kneserEigenspace_le_filtration n k 0) filtration_zero_le_eigenspace

/-- **One descent step.**  If `v ∈ V j` is a `λ i`-eigenvector (`j < i ≤ k`, `2k < n`) then
`v ∈ V(j−1)`, because `A − λ j` maps `V j` into `V(j−1)` and `λ i ≠ λ j`. -/
private theorem eigenspace_filtration_descend {n k i j : ℕ} (hji : j < i) (hik : i ≤ k)
    (hn : 2 * k < n) {v : Finset (Fin n) → ℚ}
    (hvj : v ∈ starFiltration n k j) (hvlam : kneserLM n k v = lam n k i • v) :
    v ∈ starFiltration n k (j - 1) := by
  have hjk : j ≤ k := le_of_lt (lt_of_lt_of_le hji hik)
  have hmem : kneserLM n k v - lam n k j • v ∈ starFiltration n k (j - 1) :=
    kneserLM_sub_lam_mem hjk hvj
  have h1 : kneserLM n k v - lam n k j • v = (lam n k i - lam n k j) • v := by
    rw [hvlam, sub_smul]
  rw [h1] at hmem
  exact (Submodule.smul_mem_iff (starFiltration n k (j - 1))
    (sub_ne_zero.mpr (lam_ne hji hik hn))).mp hmem

/-! ## 2b. The layer decomposition `V i = V(i−1) ⊔ E i` -/

/-- **The layer eigenspaces meet the previous layer trivially**: `E i ⊓ V(i−1) = ⊥`
(`1 ≤ i ≤ k`, `2k < n`). -/
private theorem kneserEigenspace_inf_filtration {n k i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k)
    (hn : 2 * k < n) :
    kneserEigenspace n k i ⊓ starFiltration n k (i - 1) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro v hv
  obtain ⟨hvE, hvW⟩ := Submodule.mem_inf.mp hv
  have hvlam : kneserLM n k v = lam n k i • v := kneserEigenspace_scalar hvE
  have key : ∀ j, j ≤ i - 1 → v ∈ starFiltration n k j → v ∈ starFiltration n k 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hvj
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rwa [h0] at hvj
      · have hji : j < i := by omega
        exact ih (j - 1) (by omega) (by omega)
          (eigenspace_filtration_descend hji hik hn hvj hvlam)
  have h0 : v ∈ starFiltration n k 0 := key (i - 1) le_rfl hvW
  have h0lam : kneserLM n k v = lam n k 0 • v :=
    kneserEigenspace_scalar (filtration_zero_le_eigenspace h0)
  have hz : (lam n k i - lam n k 0) • v = 0 := by
    rw [sub_smul, ← hvlam, ← h0lam, sub_self]
  have hne : lam n k i - lam n k 0 ≠ 0 := sub_ne_zero.mpr (lam_ne (by omega) hik hn)
  simpa using (smul_eq_zero.mp hz).resolve_left hne

private theorem filtration_finiteDimensional (n k i : ℕ) :
    FiniteDimensional ℚ (starFiltration n k i) := by
  rw [← Submodule.fg_iff_finiteDimensional, starFiltration]
  exact Submodule.fg_span (Set.finite_range _)

/-- **The layer decomposition `V i = V(i−1) ⊔ E i`** (`1 ≤ i ≤ k`, `2k < n`). -/
private theorem filtration_eq_sup_eigenspace {n k i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k)
    (hn : 2 * k < n) :
    starFiltration n k i = starFiltration n k (i - 1) ⊔ kneserEigenspace n k i := by
  have hWle : starFiltration n k (i - 1) ≤ starFiltration n k i :=
    starFiltration_mono (by omega)
  set T : (Finset (Fin n) → ℚ) →ₗ[ℚ] (Finset (Fin n) → ℚ) :=
    kneserLM n k - lam n k i • LinearMap.id with hT
  have hTapply : ∀ y : Finset (Fin n) → ℚ,
      T y = kneserLM n k y - lam n k i • y := by
    intro y
    rw [hT, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  have hstab : ∀ v ∈ starFiltration n k (i - 1), T v ∈ starFiltration n k (i - 1) := by
    intro v hv
    rw [hTapply v]
    have h1 : kneserLM n k v - lam n k i • v
        = (kneserLM n k v - lam n k (i - 1) • v) + (lam n k (i - 1) - lam n k i) • v := by
      rw [sub_smul]
      exact (sub_add_sub_cancel _ _ _).symm
    rw [h1]
    exact Submodule.add_mem _
      (starFiltration_mono (by omega : i - 1 - 1 ≤ i - 1)
        (kneserLM_sub_lam_mem (i := i - 1) (by omega) hv))
      (Submodule.smul_mem _ _ hv)
  -- `T` restricted to `W := V(i−1)`, as an endomorphism of `W`
  let W : Submodule ℚ (Finset (Fin n) → ℚ) := starFiltration n k (i - 1)
  have hWdef : W = starFiltration n k (i - 1) := rfl
  letI : FiniteDimensional ℚ W := hWdef ▸ filtration_finiteDimensional n k (i - 1)
  have hstabW : ∀ v ∈ W, T v ∈ W := hstab
  let T' : W →ₗ[ℚ] W := (T.comp W.subtype).codRestrict W (fun v => hstabW v v.2)
  have hT'coe : ∀ v : W, ((T' v : W) : Finset (Fin n) → ℚ) = T v := fun _ => rfl
  have hinj : Function.Injective T' := by
    intro a b hab
    have hab' : T (a : Finset (Fin n) → ℚ) = T (b : Finset (Fin n) → ℚ) := by
      have h := congrArg (Subtype.val) hab
      rwa [hT'coe, hT'coe] at h
    have hker : (a : Finset (Fin n) → ℚ) - b ∈ kneserEigenspace n k i := by
      rw [mem_kneserEigenspace]
      refine ⟨Submodule.sub_mem _ (hWle a.2) (hWle b.2), ?_⟩
      have hz : T ((a : Finset (Fin n) → ℚ) - b) = 0 := by
        rw [map_sub, hab', sub_self]
      rwa [hTapply, sub_eq_zero] at hz
    have hbot : ((a : Finset (Fin n) → ℚ) - b) ∈ (⊥ : Submodule ℚ (Finset (Fin n) → ℚ)) := by
      rw [← kneserEigenspace_inf_filtration hi hik hn]
      exact ⟨hker, Submodule.sub_mem _ a.2 b.2⟩
    have hzero : ((a : Finset (Fin n) → ℚ) - b) = 0 := by simpa using hbot
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hsurj : Function.Surjective T' := (LinearMap.injective_iff_surjective).mp hinj
  refine le_antisymm ?_ (sup_le hWle (kneserEigenspace_le_filtration n k i))
  intro x hx
  have hTx : T x ∈ W := by
    have h := kneserLM_sub_lam_mem hik hx
    rw [hTapply]
    exact h
  obtain ⟨y, hy⟩ := hsurj ⟨T x, hTx⟩
  have hy' : T (y : Finset (Fin n) → ℚ) = T x := by
    have h := congrArg (Subtype.val) hy
    simpa only [hT'coe] using h
  have hyE : x - (y : Finset (Fin n) → ℚ) ∈ kneserEigenspace n k i := by
    rw [mem_kneserEigenspace]
    refine ⟨Submodule.sub_mem _ hx (hWle y.2), ?_⟩
    have hz : T (x - (y : Finset (Fin n) → ℚ)) = 0 := by
      rw [map_sub, hy', sub_self]
    rwa [hTapply, sub_eq_zero] at hz
  exact Submodule.mem_sup.mpr
    ⟨(y : Finset (Fin n) → ℚ), y.2, x - (y : Finset (Fin n) → ℚ), hyE, add_sub_cancel _ _⟩

/-- Every layer is covered by the eigenspaces: `V i ≤ E 0 ⊔ ⋯ ⊔ E i` (`i ≤ k`, `2k < n`). -/
private theorem filtration_le_iSup_range_eigenspace {n k : ℕ} (hn : 2 * k < n) :
    ∀ i, i ≤ k → starFiltration n k i ≤ ⨆ j ∈ Finset.range (i + 1), kneserEigenspace n k j := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Finset.range_one, Finset.iSup_singleton]
    exact filtration_zero_le_eigenspace
  | succ m ih =>
    intro hmk
    have hm : m ≤ k := by omega
    rw [filtration_eq_sup_eigenspace (n := n) (k := k) (i := m + 1) (by omega) hmk hn,
      Finset.range_add_one (n := m + 1), Finset.iSup_insert]
    refine sup_le ?_ le_sup_left
    rw [Nat.add_sub_cancel]
    exact (ih hm).trans le_sup_right

/-- **The full layer decomposition** `V k = E 0 ⊔ ⋯ ⊔ E k` (`2k < n`). -/
private theorem iSup_range_eigenspace_eq {n k : ℕ} (hn : 2 * k < n) :
    (⨆ j ∈ Finset.range (k + 1), kneserEigenspace n k j) = starFiltration n k k := by
  refine le_antisymm ?_ (filtration_le_iSup_range_eigenspace hn k le_rfl)
  refine iSup_le fun j => iSup_le fun hj => ?_
  exact (kneserEigenspace_le_filtration n k j).trans
    (starFiltration_mono (by rw [Finset.mem_range] at hj; omega))

/-! ## 3. The projection layer: explicit inner product, self-adjointness, orthogonality,
orthogonal decomposition and `Σ ‖h_i‖² = ‖h‖² = |F|`

The inner product of two functions of the `k`-th layer is the explicit sum over the `k`-uniform
subsets, `⟨f,g⟩ = Σ_{|B| = k} f B * g B` (blueprint §0; the layer carries the Johnson-scheme
bilinear form).  On this form:

* `A = kneserLM n k` is **self-adjoint** (`layerIP_kneserLM_comm`), because the Kneser relation
  `Disjoint` is symmetric and the double sum over the disjoint pairs can be swapped;
* `E i ⟂ E j` for `i ≠ j` (`layerIP_eigenspace_orthogonal`): `λ i · ⟨v,w⟩ = ⟨A v, w⟩ =
  ⟨v, A w⟩ = λ j · ⟨v,w⟩` and `λ i ≠ λ j` (`lam_ne`);
* every `h ∈ V k` splits as `h = Σ_{i ≤ k} h_i` with `h_i ∈ E i` (`exists_sum_eigenspace`),
  by iterating `filtration_eq_sup_eigenspace`;
* for pairwise orthogonal pieces the norm is additive (`layerIP_sum_self_of_orthogonal`), hence
  `Σ ‖h_i‖² = ‖h‖²`;
* for the indicator vector `h = 1_F` of a `k`-uniform family `F ⊆ uniformSubsets n k` one has
  `‖h‖² = |F|` (`layerIP_indicator_self`, `projection_norm_decomposition`). -/

/-- The explicit inner product of the `k`-th layer: `⟨f,g⟩ = Σ_{|B| = k} f B * g B`. -/
private def layerIP (n k : ℕ) (f g : Finset (Fin n) → ℚ) : ℚ :=
  ∑ B ∈ T0EKR.uniformSubsets n k, f B * g B

private theorem layerIP_comm {n k : ℕ} (f g : Finset (Fin n) → ℚ) :
    layerIP n k f g = layerIP n k g f := by
  rw [layerIP, layerIP]
  exact Finset.sum_congr rfl fun B _ => mul_comm _ _

private theorem layerIP_add_left {n k : ℕ} (f g h : Finset (Fin n) → ℚ) :
    layerIP n k (f + g) h = layerIP n k f h + layerIP n k g h := by
  rw [layerIP, layerIP, layerIP, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ => by rw [Pi.add_apply, add_mul]

private theorem layerIP_add_right {n k : ℕ} (f g h : Finset (Fin n) → ℚ) :
    layerIP n k f (g + h) = layerIP n k f g + layerIP n k f h := by
  rw [layerIP, layerIP, layerIP, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ => by rw [Pi.add_apply, mul_add]

private theorem layerIP_smul_left {n k : ℕ} (c : ℚ) (f g : Finset (Fin n) → ℚ) :
    layerIP n k (c • f) g = c * layerIP n k f g := by
  rw [layerIP, layerIP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem layerIP_smul_right {n k : ℕ} (c : ℚ) (f g : Finset (Fin n) → ℚ) :
    layerIP n k f (c • g) = c * layerIP n k f g := by
  rw [layerIP_comm, layerIP_smul_left, layerIP_comm]

private theorem layerIP_sum_left {ι : Type*} {n k : ℕ} (s : Finset ι)
    (f : ι → Finset (Fin n) → ℚ) (g : Finset (Fin n) → ℚ) :
    layerIP n k (∑ i ∈ s, f i) g = ∑ i ∈ s, layerIP n k (f i) g := by
  have h1 : ∀ B ∈ T0EKR.uniformSubsets n k, (∑ i ∈ s, f i) B * g B
      = ∑ i ∈ s, f i B * g B := by
    intro B _
    rw [Finset.sum_apply, Finset.sum_mul]
  rw [layerIP, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [layerIP]

private theorem layerIP_sum_right {ι : Type*} {n k : ℕ} (s : Finset ι)
    (f : ι → Finset (Fin n) → ℚ) (g : Finset (Fin n) → ℚ) :
    layerIP n k g (∑ i ∈ s, f i) = ∑ i ∈ s, layerIP n k g (f i) := by
  have h1 : ∀ B ∈ T0EKR.uniformSubsets n k, g B * (∑ i ∈ s, f i) B
      = ∑ i ∈ s, g B * f i B := by
    intro B _
    rw [Finset.sum_apply, Finset.mul_sum]
  rw [layerIP, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [layerIP]

/-- **`A` on the `k`-th layer, as a sum over the disjoint `k`-sets.** -/
private theorem kneserOp_apply {n k : ℕ} (f : Finset (Fin n) → ℚ) {B : Finset (Fin n)}
    (hB : B.card = k) :
    kneserOp n k f B
      = ∑ A ∈ T0EKR.uniformSubsets n k, (if Disjoint A B then f A else 0) := by
  rw [kneserOp, ite_eq_left hB, Finset.sum_filter]

/-- **`A` is self-adjoint for the layer inner product**: `⟨A f, g⟩ = ⟨f, A g⟩`.
Both sides are the same double sum over the disjoint pairs `(A, B)` of `k`-sets. -/
private theorem layerIP_kneserLM_comm {n k : ℕ} (f g : Finset (Fin n) → ℚ) :
    layerIP n k (kneserLM n k f) g = layerIP n k f (kneserLM n k g) := by
  have hU : ∀ B ∈ T0EKR.uniformSubsets n k, B.card = k := fun B hB => mem_uniformSubsets.mp hB
  have hswap : ∀ A B : Finset (Fin n), (if Disjoint A B then f A * g B else 0)
      = (if Disjoint B A then f A * g B else 0) := by
    intro A B
    by_cases h : Disjoint A B
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
  calc layerIP n k (kneserLM n k f) g
      = ∑ B ∈ T0EKR.uniformSubsets n k, ∑ A ∈ T0EKR.uniformSubsets n k,
          (if Disjoint A B then f A * g B else 0) := by
        rw [layerIP]
        refine Finset.sum_congr rfl fun B hB => ?_
        show kneserOp n k f B * g B = _
        rw [kneserOp_apply f (hU B hB), Finset.sum_mul]
        exact Finset.sum_congr rfl fun A _ => by
          by_cases h : Disjoint A B <;> simp [h]
    _ = ∑ A ∈ T0EKR.uniformSubsets n k, ∑ B ∈ T0EKR.uniformSubsets n k,
          (if Disjoint A B then f A * g B else 0) := Finset.sum_comm
    _ = ∑ A ∈ T0EKR.uniformSubsets n k, ∑ B ∈ T0EKR.uniformSubsets n k,
          (if Disjoint B A then f A * g B else 0) :=
        Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => hswap A B
    _ = layerIP n k f (kneserLM n k g) := by
        rw [layerIP]
        refine Finset.sum_congr rfl fun A hA => ?_
        show _ = f A * kneserOp n k g A
        rw [kneserOp_apply g (hU A hA), Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by
          by_cases h : Disjoint B A <;> simp [h]

/-- **Distinct layers are orthogonal**: `E i ⟂ E j` for `i ≠ j` (`i, j ≤ k`, `2k < n`).
`⟨v,w⟩` is an eigenvector pairing for two different eigenvalues of the self-adjoint `A`, hence
vanishes. -/
private theorem layerIP_eigenspace_orthogonal {n k i j : ℕ} (hij : i ≠ j) (hik : i ≤ k)
    (hjk : j ≤ k) (hn : 2 * k < n) {v w : Finset (Fin n) → ℚ}
    (hv : v ∈ kneserEigenspace n k i) (hw : w ∈ kneserEigenspace n k j) :
    layerIP n k v w = 0 := by
  have hvA : kneserLM n k v = lam n k i • v := kneserEigenspace_scalar hv
  have hwA : kneserLM n k w = lam n k j • w := kneserEigenspace_scalar hw
  have hsym := layerIP_kneserLM_comm (n := n) (k := k) v w
  rw [hvA, hwA, layerIP_smul_left, layerIP_smul_right] at hsym
  have hz : (lam n k i - lam n k j) * layerIP n k v w = 0 := by
    rw [sub_mul, hsym, sub_self]
  have hne : lam n k i - lam n k j ≠ 0 := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact sub_ne_zero.mpr (Ne.symm (lam_ne (i := j) (j := i) hlt hjk hn))
    · exact sub_ne_zero.mpr (lam_ne (i := i) (j := j) hlt hik hn)
  exact (mul_eq_zero.mp hz).resolve_left hne

/-- The layer inner product as a linear functional in its second argument (for `v` fixed). -/
private def layerIPRight (n k : ℕ) (v : Finset (Fin n) → ℚ) :
    (Finset (Fin n) → ℚ) →ₗ[ℚ] ℚ where
  toFun := layerIP n k v
  map_add' := layerIP_add_right v
  map_smul' c f := by
    rw [layerIP_smul_right]
    rfl

/-- **`E i ⟂ V(i−1)`** (`1 ≤ i ≤ k`, `2k < n`): the `i`-th spectral layer is orthogonal to the
whole previous filtration, not only to the individual `E j` (`j < i`).  Together with
`V i = V(i−1) ⊔ E i` this is the blueprint's `E_i = V_i ∩ V_{i−1}^⊥`. -/
private theorem layerIP_eigenspace_orthogonal_filtration {n k i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k)
    (hn : 2 * k < n) {v w : Finset (Fin n) → ℚ} (hv : v ∈ kneserEigenspace n k i)
    (hw : w ∈ starFiltration n k (i - 1)) : layerIP n k v w = 0 := by
  have h1 : (⨆ j ∈ Finset.range i, kneserEigenspace n k j) ≤ LinearMap.ker (layerIPRight n k v) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    rw [LinearMap.mem_ker]
    show layerIP n k v x = 0
    rw [Finset.mem_range] at hj
    exact layerIP_eigenspace_orthogonal (by omega) hik (by omega) hn hv hx
  have h2 : starFiltration n k (i - 1) ≤ ⨆ j ∈ Finset.range i, kneserEigenspace n k j := by
    have h := filtration_le_iSup_range_eigenspace hn (i - 1) (by omega)
    rwa [show i - 1 + 1 = i from by omega] at h
  exact LinearMap.mem_ker.mp (h1 (h2 hw))

/-- **Existence of the layer decomposition**: every `h ∈ V k` is a sum `Σ_{i ≤ k} h_i` with
`h_i ∈ E i`.  Iterate `V i = V(i−1) ⊔ E i` downwards from `V k`. -/
private theorem exists_sum_eigenspace {n k : ℕ} (hn : 2 * k < n) {h : Finset (Fin n) → ℚ}
    (hh : h ∈ starFiltration n k k) :
    ∃ hf : ℕ → Finset (Fin n) → ℚ,
      (∀ i ≤ k, hf i ∈ kneserEigenspace n k i) ∧
        h = ∑ i ∈ Finset.range (k + 1), hf i := by
  suffices H : ∀ i, i ≤ k → ∀ h ∈ starFiltration n k i, ∃ hf : ℕ → Finset (Fin n) → ℚ,
      (∀ j ≤ i, hf j ∈ kneserEigenspace n k j) ∧ h = ∑ j ∈ Finset.range (i + 1), hf j by
    exact H k le_rfl h hh
  intro i
  induction i with
  | zero =>
    intro _ h hh
    refine ⟨fun _ => h, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      rw [hj0]
      exact filtration_zero_le_eigenspace hh
    · rw [Finset.range_one, Finset.sum_singleton]
  | succ m ih =>
    intro hmk h hh
    have hm : m ≤ k := by omega
    rw [filtration_eq_sup_eigenspace (n := n) (k := k) (i := m + 1) (by omega) hmk hn,
      Nat.add_sub_cancel] at hh
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hh
    obtain ⟨hf, hfE, hfeq⟩ := ih hm a ha
    refine ⟨Function.update hf (m + 1) b, ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m + 1
      · rw [hjm, Function.update_self]
        exact hb
      · rw [Function.update_of_ne (a := j) (a' := m + 1) hjm]
        exact hfE j (by omega)
    · rw [Finset.range_add_one (n := m + 1), Finset.sum_insert (by simp), Function.update_self]
      have hsum : (∑ j ∈ Finset.range (m + 1), Function.update hf (m + 1) b j)
          = ∑ j ∈ Finset.range (m + 1), hf j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hne : j ≠ m + 1 := by omega
        exact Function.update_of_ne (a := j) (a' := m + 1) hne b hf
      rw [hsum, ← hfeq, ← hab, add_comm]

/-- **The norm is additive over pairwise orthogonal pieces**: if the `hf i` (`i ∈ s`) are pairwise
orthogonal then `‖Σ hf i‖² = Σ ‖hf i‖²`. -/
private theorem layerIP_sum_self_of_orthogonal {ι : Type*} {n k : ℕ} {s : Finset ι}
    {hf : ι → Finset (Fin n) → ℚ}
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → layerIP n k (hf i) (hf j) = 0) :
    layerIP n k (∑ i ∈ s, hf i) (∑ i ∈ s, hf i)
      = ∑ i ∈ s, layerIP n k (hf i) (hf i) := by
  rw [layerIP_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [layerIP_sum_right]
  rw [Finset.sum_eq_single i (fun j hj hji => horth i hi j hj (Ne.symm hji)) (fun h => absurd hi h)]

/-- The indicator vector of a family of `k`-subsets. -/
private def indicatorFun {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Fin n) → ℚ :=
  fun B => if B ∈ F then 1 else 0

/-- A `k`-uniform family's indicator is a sum of star indicators: `1_F = Σ_{B ∈ F} u_B`. -/
private theorem indicatorFun_eq_sum_starFun {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ B ∈ F, B.card = k) :
    indicatorFun F = ∑ B ∈ F, starFun n k B := by
  funext A
  rw [Finset.sum_apply]
  show (if A ∈ F then (1 : ℚ) else 0) = ∑ B ∈ F, starFun n k B A
  by_cases hA : A.card = k
  · have hfilter : F.filter (fun B => B ⊆ A) = if A ∈ F then {A} else ∅ := by
      by_cases hmem : A ∈ F
      · rw [ite_eq_left hmem]
        ext B
        rw [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun h => Finset.eq_of_subset_of_card_le h.2 (by simp [hA, hF B h.1]), ?_⟩
        rintro rfl
        exact ⟨hmem, Finset.Subset.refl _⟩
      · rw [ite_eq_right hmem]
        refine Finset.eq_empty_iff_forall_notMem.mpr fun B hB => ?_
        rw [Finset.mem_filter] at hB
        exact hmem (by
          have hBA : B = A := Finset.eq_of_subset_of_card_le hB.2 (by simp [hA, hF B hB.1])
          rw [hBA] at hB
          exact hB.1)
    rw [Finset.sum_congr rfl (fun B _ => starFun_eq_ite (S := B) (B := A) hA), Finset.sum_boole,
      hfilter]
    by_cases hmem : A ∈ F <;> simp [hmem]
  · have hzero : (∑ B ∈ F, starFun n k B A) = 0 :=
      Finset.sum_eq_zero fun B _ => by
        rw [starFun, ite_eq_right (fun h => hA (mem_starFamily.mp h).1)]
    rw [hzero]
    rw [ite_eq_right (fun h => hA (hF A h))]

/-- The indicator of a `k`-uniform family lies in the top layer `V k`. -/
private theorem indicatorFun_mem_filtration {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ B ∈ F, B.card = k) : indicatorFun F ∈ starFiltration n k k := by
  rw [indicatorFun_eq_sum_starFun hF]
  exact Submodule.sum_mem _ fun B hB => starFun_mem_filtration (le_of_eq (hF B hB))

/-- **`‖1_F‖² = |F|`**: the layer norm of the indicator of a `k`-uniform family counts its blocks. -/
private theorem layerIP_indicator_self {n k : ℕ} (F : Finset (Finset (Fin n))) :
    layerIP n k (indicatorFun F) (indicatorFun F)
      = ((F.filter (fun B => B.card = k)).card : ℚ) := by
  rw [layerIP]
  have hpoint : ∀ B : Finset (Fin n), indicatorFun F B * indicatorFun F B
      = if B ∈ F then (1 : ℚ) else 0 := by
    intro B
    by_cases h : B ∈ F <;> simp [indicatorFun, h]
  rw [Finset.sum_congr rfl (fun B _ => hpoint B), Finset.sum_boole]
  have hset : (T0EKR.uniformSubsets n k).filter (fun B => B ∈ F)
      = F.filter (fun B => B.card = k) := by
    ext B
    rw [Finset.mem_filter, Finset.mem_filter, mem_uniformSubsets]
    tauto
  rw [hset]

/-- **The projection layer, final form.**  For a `k`-uniform family `F` (`2k < n`) the indicator
`h = 1_F` decomposes as `h = Σ_{i ≤ k} h_i` with `h_i ∈ E i`, the pieces are pairwise orthogonal,
and
```
Σ_{i ≤ k} ‖h_i‖² = ‖h‖² = |F| .
```
This is the `‖h_j‖²` accounting used in Huang–Zhang §3 (blueprint `w8` card "M3 projection"). -/
private theorem projection_norm_decomposition {n k : ℕ} (hn : 2 * k < n)
    {F : Finset (Finset (Fin n))} (hF : ∀ B ∈ F, B.card = k) :
    ∃ hf : ℕ → Finset (Fin n) → ℚ,
      (∀ i ≤ k, hf i ∈ kneserEigenspace n k i) ∧
        indicatorFun F = ∑ i ∈ Finset.range (k + 1), hf i ∧
        (∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i ≠ j →
          layerIP n k (hf i) (hf j) = 0) ∧
        (∑ i ∈ Finset.range (k + 1), layerIP n k (hf i) (hf i))
          = layerIP n k (indicatorFun F) (indicatorFun F) ∧
        layerIP n k (indicatorFun F) (indicatorFun F) = (F.card : ℚ) := by
  obtain ⟨hf, hfE, hfeq⟩ := exists_sum_eigenspace hn (indicatorFun_mem_filtration hF)
  have horth : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i ≠ j →
      layerIP n k (hf i) (hf j) = 0 := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    exact layerIP_eigenspace_orthogonal hij (by omega) (by omega) hn (hfE i (by omega))
      (hfE j (by omega))
  refine ⟨hf, hfE, hfeq, horth, ?_, ?_⟩
  · rw [hfeq]
    exact (layerIP_sum_self_of_orthogonal horth).symm
  · rw [layerIP_indicator_self, Finset.filter_true_of_mem (fun B hB => hF B hB)]


/-! ## 1. Factorial helpers -/

/-- Factor the *first* factor out of a descending factorial:
`n.descFactorial (k + 1) = n * (n - 1).descFactorial k`. -/
private theorem descFactorial_succ_head (n k : ℕ) :
    n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
  cases n with
  | zero => rw [Nat.zero_descFactorial_succ]; simp
  | succ n => rw [Nat.succ_descFactorial_succ]; simp

/-- Iterated `Nat.choose_succ_right_eq`: shrinking numerator and denominator by `t` multiplies
`Nat.choose m r` by `r.descFactorial t / m.descFactorial t`.

This is the standard binomial identity `C(m-t, r-t) = C(m,r) · (r)_t / (m)_t`, stated without
division.  It is the algebraic content behind Huang–Zhang Lemma 3.1. -/
private theorem choose_mul_descFactorial {m r t : ℕ} (htr : t ≤ r) (hrm : r ≤ m) :
    Nat.choose (m - t) (r - t) * m.descFactorial t = Nat.choose m r * r.descFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t ≤ r := Nat.le_of_succ_le htr
    have hstep : Nat.choose (m - t - 1) (r - t - 1) * (m - t)
        = Nat.choose (m - t) (r - t) * (r - t) := by
      have h := Nat.add_one_mul_choose_eq (m - t - 1) (r - t - 1)
      rw [Nat.sub_add_cancel (show 1 ≤ m - t by omega),
        Nat.sub_add_cancel (show 1 ≤ r - t by omega)] at h
      rw [Nat.mul_comm] at h
      exact h
    have hd1 : m - (t + 1) = m - t - 1 := by omega
    have hd2 : r - (t + 1) = r - t - 1 := by omega
    rw [hd1, hd2, Nat.descFactorial_succ m t]
    calc Nat.choose (m - t - 1) (r - t - 1) * ((m - t) * m.descFactorial t)
        = (Nat.choose (m - t - 1) (r - t - 1) * (m - t)) * m.descFactorial t := by ring
      _ = (Nat.choose (m - t) (r - t) * (r - t)) * m.descFactorial t := by rw [hstep]
      _ = (r - t) * (Nat.choose (m - t) (r - t) * m.descFactorial t) := by ring
      _ = (r - t) * (Nat.choose m r * r.descFactorial t) := by rw [ih ht]
      _ = Nat.choose m r * ((r - t) * r.descFactorial t) := by ring
      _ = Nat.choose m r * r.descFactorial (t + 1) := by rw [Nat.descFactorial_succ]

/-- Termwise domination of descending factorials. -/
private theorem descFactorial_le_descFactorial {a b t : ℕ} (h : ∀ i, i < t → b - i ≤ a - i) :
    b.descFactorial t ≤ a.descFactorial t := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  exact Finset.prod_le_prod fun i hi => h i (Finset.mem_range.1 hi)

/-! ## 2. Huang–Zhang Lemma 3.1 (binomial comparison), division-free form

Huang–Zhang Lemma 3.1 states, for `n ≥ 2k+1` and `k > d ≥ 1`:
`(k-d)/(n-k) · C(n-k,k) ≥ C(n-k-d-1, k-d-1)`, with equality iff `n = 2k+1`.
Clearing the (positive) denominator `n - k` gives the statement below. -/
private theorem hz_lemma_3_1 {n k d : ℕ} (_hd : 1 ≤ d) (hdk : d < k) (hn : 2 * k + 1 ≤ n) :
    (n - k) * Nat.choose (n - k - d - 1) (k - d - 1) ≤ (k - d) * Nat.choose (n - k) k := by
  have hXpos : 0 < (n - k - 1).descFactorial d := by
    rw [Nat.descFactorial_pos]; omega
  -- the key identity `C(n-k-d-1, k-d-1) · (n-k)_{d+1} = C(n-k,k) · k_{d+1}`
  have hkey := choose_mul_descFactorial (m := n - k) (r := k) (t := d + 1)
    (by omega) (by omega)
  rw [show k - (d + 1) = k - d - 1 by omega,
    show n - k - (d + 1) = n - k - d - 1 by omega,
    descFactorial_succ_head (n - k) d, descFactorial_succ_head k d] at hkey
  -- `k · (k-1)_{d} = k_{d+1} = (k-d) · k_{d}`
  have hk' : k * (k - 1).descFactorial d = (k - d) * k.descFactorial d := by
    rw [← descFactorial_succ_head k d]
    exact Nat.descFactorial_succ k d
  -- termwise domination `k_{d} ≤ (n-k-1)_{d}`, valid because `2k+1 ≤ n`
  have hX : k.descFactorial d ≤ (n - k - 1).descFactorial d := by
    refine descFactorial_le_descFactorial (fun i hi => ?_)
    omega
  have hmain : Nat.choose (n - k - d - 1) (k - d - 1) * ((n - k) * (n - k - 1).descFactorial d)
      ≤ ((k - d) * Nat.choose (n - k) k) * (n - k - 1).descFactorial d := by
    calc Nat.choose (n - k - d - 1) (k - d - 1) * ((n - k) * (n - k - 1).descFactorial d)
        = Nat.choose (n - k) k * (k * (k - 1).descFactorial d) := hkey
      _ = Nat.choose (n - k) k * ((k - d) * k.descFactorial d) := by rw [hk']
      _ ≤ Nat.choose (n - k) k * ((k - d) * (n - k - 1).descFactorial d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)
      _ = ((k - d) * Nat.choose (n - k) k) * (n - k - 1).descFactorial d := by ring
  have h2 : Nat.choose (n - k - d - 1) (k - d - 1) * (n - k) ≤ (k - d) * Nat.choose (n - k) k := by
    apply Nat.le_of_mul_le_mul_right _ hXpos
    simpa only [mul_assoc] using hmain
  simpa only [mul_comm (n - k)] using h2

/-! ## 3. Counting `d`-subsets of a member, and the double-counting identity for `d`-degrees -/

/-- The `d`-subsets of `Fin n` inside a `k`-set `A` are exactly the `d`-subsets of `A`. -/
private theorem filter_uniformSubsets_subset_eq_powersetCard {n d : ℕ} {A : Finset (Fin n)} :
    (uniformSubsets n d).filter (fun D => D ⊆ A) = A.powersetCard d := by
  ext D
  simp only [uniformSubsets, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hDA⟩
    exact ⟨hDA, hcard⟩
  · rintro ⟨hDA, hcard⟩
    exact ⟨⟨fun _ _ => Finset.mem_univ _, hcard⟩, hDA⟩

/-- A `k`-set of `Fin n` contains exactly `Nat.choose k d` `d`-subsets. -/
private theorem card_filter_uniformSubsets_subset {n k d : ℕ} {A : Finset (Fin n)}
    (hA : A.card = k) :
    ((uniformSubsets n d).filter (fun D => D ⊆ A)).card = Nat.choose k d := by
  rw [filter_uniformSubsets_subset_eq_powersetCard, Finset.card_powersetCard, hA]

/-- **Double counting of `d`-degrees**: summing `subsetDegree F D` over all `d`-subsets of
`Fin n` counts each member of a `k`-uniform family `F` exactly `Nat.choose k d` times.
(The `d`-degree version of the M1 double-counting milestone, kept `private` here.) -/
private theorem sum_subsetDegree_eq {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hUnif : IsUniformFamily k F) :
    ∑ D ∈ uniformSubsets n d, subsetDegree F D = F.card * Nat.choose k d := by
  have hswap : ∑ D ∈ uniformSubsets n d, subsetDegree F D
      = ∑ A ∈ F, ((uniformSubsets n d).filter (fun D => D ⊆ A)).card := by
    simp only [subsetDegree, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.sum_congr rfl (fun A hA => card_filter_uniformSubsets_subset (hUnif A hA)),
    Finset.sum_const, smul_eq_mul]

/-! ## 4. From "every `d`-set has large degree" to a lower bound on `|F|`

This is the only place where the hypothesis of `M3_HigherDegreeProp` is used on the arithmetic
side; the resulting strict inequality is exactly the statement `|F| > B` with
`B = C(n-d-1,k-d-1)·C(n,d)/C(k,d)`, the second root in the final contradiction of
Huang–Zhang. -/
private theorem hz_degree_lower_bound {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hn : 2 * k + 2 * d - 3 ≤ n) (hdk : d < k)
    (hUnif : IsUniformFamily k F)
    (hDeg : ∀ D ∈ uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D) :
    Nat.choose n d * Nat.choose (n - d - 1) (k - d - 1) < F.card * Nat.choose k d := by
  have hdn : d ≤ n := by omega
  have hcard : (uniformSubsets n d).card = Nat.choose n d := by
    rw [uniformSubsets, Finset.card_powersetCard]
    simp
  have hne : (uniformSubsets n d).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.choose_pos hdn
  have hlt : ∑ D ∈ uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1)
      < ∑ D ∈ uniformSubsets n d, subsetDegree F D := by
    refine Finset.sum_lt_sum (fun D hD => le_of_lt (hDeg D hD)) ?_
    obtain ⟨D, hD⟩ := hne
    exact ⟨D, hD, hDeg D hD⟩
  rwa [Finset.sum_const, smul_eq_mul, hcard, sum_subsetDegree_eq hUnif] at hlt

/-! ## 5. The final algebraic step of the Huang–Zhang assembly

Huang–Zhang's linear combination of Lemma 3.2 and Lemma 3.3 produces (after dividing by the
positive leading coefficient) `0 < (|F| - C(n-1,k-1)) · (|F| - B)` with `B ≥ 0`.  Since the
degree hypothesis gives `|F| > B` (Section 4), the family size must exceed `C(n-1,k-1)`,
contradicting Erdős–Ko–Rado / milestone M2. -/
private theorem hz_final_step {x A B : ℤ} (hx : B < x) (h : 0 < (x - A) * (x - B)) : A < x := by
  nlinarith [mul_pos_iff.1 h]

/-! ## 6. The coefficient identities behind Claims 1 and 3 of Huang–Zhang

In the final step of the proof of `loc. cit.` Theorem 1.1 one subtracts the inequality of
Lemma 3.3 from `b₁/a₁` times the inequality of Lemma 3.2.  Writing
`aᵢ = (k-d)/(n-k)·C(n-k,k) + (-1)^i·C(n-k-i, k-i)` and
`bᵢ = (-1)^i·C(k-i,d-i)·C(n-d-i,d-i)·C(n-d-i,k-d)` (as in the paper), the paper claims

* **Claim 1**: `b₀ - a₀·b₁/a₁ = n(k-d)/(k(n-d)) · b₀`, which is strictly positive;
* **Claim 3**: `f - b₁·c/a₁ = (2kn-dk-dn)/(k(n-d)) · C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)`,
  where `c = (k-d)/(n-k)·C(n-k,k)` and `f = 2·C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)`;

and say that these are "straightforward calculations".  The content of the calculation is
four basic binomial-ratio identities, verified below in `ℕ`, and the two claims are then
confirmed in an equivalent division-free (cross-multiplied) form, which avoids any appeal to
positivity of the denominators.

Note that `a₁ = -(d/(n-k))·C(n-k,k)` and `a₀ = ((n-d)/(n-k))·C(n-k,k)`, so
`(a₀/a₁)·(b₁/b₀) = d(n-k)/(k(n-d))` and `b₁·c/a₁ = -(k-d)/d·b₁`.  Claim 1 as stated is
equivalent to `(d·b₀ + (n-d)·b₁)·k·(n-d) = n·d·(k-d)·b₀` (Claim 1 core), and Claim 3 follows
from `(-b₁)·k·(n-d)·(k-d) = d²·(n-k)·C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)` (Claim 3 core) together
with `f = 2·C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)` and `c/a₁ = -(k-d)/d`. -/

/-- The coefficient `aᵢ = (k-d)/(n-k)·C(n-k,k) + (-1)^i·C(n-k-i,k-i)` of Huang–Zhang. -/
private def hzA (n k d i : ℕ) : ℚ :=
  (((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)
    + (-1 : ℚ) ^ i * ((Nat.choose (n - k - i) (k - i) : ℕ) : ℚ)

/-- The coefficient `bᵢ = (-1)^i·C(k-i,d-i)·C(n-d-i,d-i)·C(n-d-i,k-d)` of Huang–Zhang. -/
private def hzB (n k d i : ℕ) : ℚ :=
  (-1 : ℚ) ^ i * ((Nat.choose (k - i) (d - i) : ℕ) : ℚ)
    * ((Nat.choose (n - d - i) (d - i) : ℕ) : ℚ)
    * ((Nat.choose (n - d - i) (k - d) : ℕ) : ℚ)

/-- `C(k-1,d-1)·k = d·C(k,d)`, i.e. `C(k-1,d-1)/C(k,d) = d/k`. -/
private theorem choose_ratio_kk {k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    Nat.choose (k - 1) (d - 1) * k = d * Nat.choose k d := by
  have h := Nat.add_one_mul_choose_eq (k - 1) (d - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.sub_add_cancel hd] at h
  rw [Nat.mul_comm k, Nat.mul_comm (Nat.choose k d) d] at h
  exact h

/-- `C(n-d-1,d-1)·(n-d) = d·C(n-d,d)`, i.e. `C(n-d-1,d-1)/C(n-d,d) = d/(n-d)`. -/
private theorem choose_ratio_nd {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n - d) :
    Nat.choose (n - d - 1) (d - 1) * (n - d) = d * Nat.choose (n - d) d := by
  have h := Nat.add_one_mul_choose_eq (n - d - 1) (d - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ n - d by omega), Nat.sub_add_cancel hd] at h
  rw [Nat.mul_comm (n - d), Nat.mul_comm (Nat.choose (n - d) d) d] at h
  exact h

/-- `C(n-d-1,k-d)·(k-d) = (n-k)·C(n-d-1,k-d-1)`, i.e.
`C(n-d-1,k-d)/C(n-d-1,k-d-1) = (n-k)/(k-d)`. -/
private theorem choose_ratio_kd {n k d : ℕ} (hdk : d < k) (hkn : k ≤ n) :
    Nat.choose (n - d - 1) (k - d) * (k - d) = (n - k) * Nat.choose (n - d - 1) (k - d - 1) := by
  have h := Nat.choose_succ_right_eq (n - d - 1) (k - d - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ k - d by omega),
    show n - d - 1 - (k - d - 1) = n - k by omega] at h
  rw [Nat.mul_comm (Nat.choose (n - d - 1) (k - d - 1)) (n - k)] at h
  exact h

/-- `C(n-d-1,k-d)·(n-d) = (n-k)·C(n-d,k-d)`, i.e. `C(n-d-1,k-d)/C(n-d,k-d) = (n-k)/(n-d)`. -/
private theorem choose_ratio_nk {n k d : ℕ} (hdk : d < k) (hkn : k ≤ n) :
    Nat.choose (n - d - 1) (k - d) * (n - d) = (n - k) * Nat.choose (n - d) (k - d) := by
  have h := Nat.choose_mul_succ_eq (n - d - 1) (k - d)
  rw [Nat.sub_add_cancel (show 1 ≤ n - d by omega),
    show n - d - (k - d) = n - k by omega,
    Nat.mul_comm (Nat.choose (n - d) (k - d)) (n - k)] at h
  exact h

/-- **Claim 1 core** (division-free form of `b₀ - a₀·b₁/a₁ = n(k-d)/(k(n-d))·b₀`). -/
private theorem hz_claim1_core {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    (((d : ℕ) : ℚ) * hzB n k d 0 + ((n - d : ℕ) : ℚ) * hzB n k d 1)
        * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = ((n : ℕ) : ℚ) * ((d : ℕ) : ℚ) * ((k - d : ℕ) : ℚ) * hzB n k d 0 := by
  have hkn : k ≤ n := by omega
  have hdn : d ≤ n - d := by omega
  have hA : ((Nat.choose (k - 1) (d - 1) : ℕ) : ℚ) * ((k : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_kk hd (by omega)]
  have hB : ((Nat.choose (n - d - 1) (d - 1) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_nd hd hdn]
  have hC : ((Nat.choose (n - d - 1) (k - d) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = ((n - k : ℕ) : ℚ) * ((Nat.choose (n - d) (k - d) : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_nk hdk hkn]
  have hL : (((d : ℕ) : ℚ) * hzB n k d 0 + ((n - d : ℕ) : ℚ) * hzB n k d 1)
        * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = (((d : ℕ) : ℚ) * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ))
          * (((Nat.choose k d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ)
            * ((Nat.choose (n - d) (k - d) : ℕ) : ℚ))
        - ((((Nat.choose (k - 1) (d - 1) : ℕ) : ℚ) * ((k : ℕ) : ℚ))
            * ((((Nat.choose (n - d - 1) (d - 1) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ))
              * (((Nat.choose (n - d - 1) (k - d) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)))) := by
    simp only [hzB, pow_zero, pow_one, one_mul, neg_mul, mul_neg, Nat.sub_zero]
    ring
  have hnd : ((n - d : ℕ) : ℚ) = ((n : ℕ) : ℚ) - ((d : ℕ) : ℚ) :=
    Nat.cast_sub (show d ≤ n by omega)
  have hkd : ((k - d : ℕ) : ℚ) = ((k : ℕ) : ℚ) - ((d : ℕ) : ℚ) :=
    Nat.cast_sub (show d ≤ k by omega)
  have hnk : ((n - k : ℕ) : ℚ) = ((n : ℕ) : ℚ) - ((k : ℕ) : ℚ) :=
    Nat.cast_sub (show k ≤ n by omega)
  rw [hL, hA, hB, hC]
  simp only [hzB, pow_zero, one_mul, Nat.sub_zero]
  rw [hnd, hkd, hnk]
  ring

/-- **Claim 3 core** (division-free form): with `-b₁ = C(k-1,d-1)·C(n-d-1,d-1)·C(n-d-1,k-d)`
and `X = C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)` one has `(-b₁)·k·(n-d)·(k-d) = d²·(n-k)·X`. -/
private theorem hz_claim3_core {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    (-(hzB n k d 1)) * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ) * ((k - d : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) ^ 2 * ((n - k : ℕ) : ℚ)
        * (((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)
          * ((Nat.choose (n - d) d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ)) := by
  have hkn : k ≤ n := by omega
  have hdn : d ≤ n - d := by omega
  have hA : ((Nat.choose (k - 1) (d - 1) : ℕ) : ℚ) * ((k : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_kk hd (by omega)]
  have hB : ((Nat.choose (n - d - 1) (d - 1) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_nd hd hdn]
  have hR : ((Nat.choose (n - d - 1) (k - d) : ℕ) : ℚ) * ((k - d : ℕ) : ℚ)
      = ((n - k : ℕ) : ℚ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_kd hdk hkn]
  have hL : (-(hzB n k d 1)) * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ) * ((k - d : ℕ) : ℚ)
      = ((((Nat.choose (k - 1) (d - 1) : ℕ) : ℚ) * ((k : ℕ) : ℚ))
          * ((((Nat.choose (n - d - 1) (d - 1) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)))
          * (((Nat.choose (n - d - 1) (k - d) : ℕ) : ℚ) * ((k - d : ℕ) : ℚ))) := by
    simp only [hzB, pow_one, neg_mul, neg_neg]
    ring
  have hnd : ((n - d : ℕ) : ℚ) = ((n : ℕ) : ℚ) - ((d : ℕ) : ℚ) :=
    Nat.cast_sub (show d ≤ n by omega)
  have hkd : ((k - d : ℕ) : ℚ) = ((k : ℕ) : ℚ) - ((d : ℕ) : ℚ) :=
    Nat.cast_sub (show d ≤ k by omega)
  have hnk : ((n - k : ℕ) : ℚ) = ((n : ℕ) : ℚ) - ((k : ℕ) : ℚ) :=
    Nat.cast_sub (show k ≤ n by omega)
  rw [hL, hA, hB, hR, hnk]
  ring

/-! ## 7. The base case of Huang–Zhang Lemma A.3 (Claim 2)

Claim 2 of the proof of Theorem 1.1 asserts `bᵢ ≤ aᵢb₁/a₁` for `i = 2,…,d`; for even `i` this
needs only `n ≥ 2k+1`, while for odd `i ≥ 3` it is reduced (in Appendix A) to
`k·S_i(n) − d·T_i(n) ≤ k − d` with
`S_i(n) = (k−1)_{i−1}/(n−k−1)_{i−1}`, `T_i(n) = [(d−1)_{i−1}]²(n−k−1)_{i−1}/([(n−d−1)_{i−1}]²(k−1)_{i−1})`,
which holds for `n ≥ 2k + 2d − 3`.  This is the *only* place in the whole proof where
`n ≥ 2k + 2d − 3` (as opposed to `2k + 1`) is used, and it is the reason the `d = 2` case needs
only `n ≥ 2k+1` (there is no odd `i ≥ 3` then).

The paper's reduction of Lemma A.3 is: monotonicity in `n` (so that `n = 2k+2d−3` suffices),
then monotonicity in `i` (so that `i = 3` suffices), then the polynomial inequality
```
(4d−12)k³ + (4d²−30d+66)k² − (2d³+3d²−53d+114)k + (6d³−15d²−15d+60) ≥ 0   (d ≥ 3, k ≥ d+1),
(*)
```
obtained after substituting `n = 2k + 2d − 3` into
`d(2k−4)((k+d−3)n − 2dk + 4) ≤ (n−2k)(k−1)(n−d−1)(n−d−2)`.

Below we verify the terminal step `(*)` (the arithmetic core of Lemma A.3, and the precise
consumer of `d ≥ 3` / `k ≥ d+1`).  The two monotonicity reductions (in `n` and in `i`) are not
formalized yet — see `BLUEPRINT_M32.md` §3.2. -/

/-- The terminal polynomial inequality `(*)` of Huang–Zhang Lemma A.3 (base case `n = 2k+2d−3`,
`i = 3`), over `ℤ`: nonnegative for `d ≥ 3`, `k ≥ d + 1`. -/
private theorem hz_lemma_A3_poly {k d : ℤ} (hd : 3 ≤ d) (hk : d + 1 ≤ k) :
    0 ≤ (4 * d - 12) * k ^ 3 + (4 * d ^ 2 - 30 * d + 66) * k ^ 2
        - (2 * d ^ 3 + 3 * d ^ 2 - 53 * d + 114) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
  -- the two coefficients of the reduced linear bound `A·k + B`
  have hfacA : 6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60
      = (d - 3) * (6 * d ^ 2 - 15 * d + 24) + 12 := by ring
  have hfacB : 6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60
      = (d - 3) * (6 * d ^ 2 + 3 * d - 6) + 42 := by ring
  have hsq1 : (0 : ℤ) ≤ 6 * d ^ 2 - 15 * d + 24 := by nlinarith [sq_nonneg (12 * d - 15)]
  have hsq2 : (0 : ℤ) ≤ 6 * d ^ 2 + 3 * d - 6 := by nlinarith [sq_nonneg (6 * d + 1), hd]
  have hA : (0 : ℤ) ≤ 6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60 := by
    rw [hfacA]
    have := mul_nonneg (show (0 : ℤ) ≤ d - 3 by linarith) hsq1
    linarith
  have hB : (0 : ℤ) ≤ 6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60 := by
    rw [hfacB]
    have := mul_nonneg (show (0 : ℤ) ≤ d - 3 by linarith) hsq2
    linarith
  have h1 : (0 : ℤ) ≤ 4 * d - 12 := by linarith
  have h2 : (0 : ℤ) ≤ 4 * d ^ 2 - 30 * d + 66 := by nlinarith [sq_nonneg (8 * d - 30)]
  have hk0 : (0 : ℤ) ≤ k := by linarith
  have hmul1 : (d + 1) * k ^ 2 ≤ k ^ 3 := by
    have : (0 : ℤ) ≤ k ^ 2 * (k - (d + 1)) := mul_nonneg (sq_nonneg k) (by linarith)
    nlinarith [this]
  have hmul2 : (d + 1) * k ≤ k ^ 2 := by
    have : (0 : ℤ) ≤ k * (k - (d + 1)) := mul_nonneg hk0 (by linarith)
    nlinarith [this]
  have hstep1 : (4 * d - 12) * ((d + 1) * k ^ 2) ≤ (4 * d - 12) * k ^ 3 :=
    mul_le_mul_of_nonneg_left hmul1 h1
  have hstep2 : (4 * d ^ 2 - 30 * d + 66) * ((d + 1) * k) ≤ (4 * d ^ 2 - 30 * d + 66) * k ^ 2 :=
    mul_le_mul_of_nonneg_left hmul2 h2
  have hstep3 : (4 * d - 12) * ((d + 1) * ((d + 1) * k)) ≤ (4 * d - 12) * ((d + 1) * k ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul2 (by linarith : (0 : ℤ) ≤ d + 1)) h1
  have hred : (4 * d - 12) * k ^ 3 + (4 * d ^ 2 - 30 * d + 66) * k ^ 2
        - (2 * d ^ 3 + 3 * d ^ 2 - 53 * d + 114) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60)
      ≥ (6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
    nlinarith [hstep1, hstep2, hstep3]
  have : (0 : ℤ) ≤ (6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
    have := mul_nonneg hA hk0
    linarith
  linarith

/-! ## 4. The quadratic form of the Kneser operator, and the intersecting-family identity

The paper's Lemma 3.2 starts from

```
0 = ~hᵀ A ~h = Σ_{i=0}^{k} (−1)^i C(n−k−i, k−i) ‖~h_i‖²      (F intersecting, ~h = 1_F)
```

i.e. from the two facts

* `⟨A 1_F, 1_F⟩ = 0` because an intersecting family induces an independent set in the Kneser
  graph (`KG(n,k)` adjacency = disjointness), and
* `⟨A h, h⟩ = Σ_i λ i ‖h_i‖²` for the eigenspace decomposition `h = Σ_i h_i`, `h_i ∈ E i`,
  because `A` acts on `E i` by the scalar `λ i = (−1)^i C(n−k−i,k−i)` and distinct eigenspaces
  are `layerIP`-orthogonal.

Both are proved here on top of the `M3_Projection` layer (`layerIP`, `kneserLM`, `kneserEigenspace`,
`layerIP_eigenspace_orthogonal`).  Inner-product convention: this file's `layerIP` is the
`Σ_{|B| = k} f B * g B` form of `M3_Projection.lean` (called `layerInner` on the sibling
`feat/t0-m3-o` branch); `‖h_i‖²` always means `layerIP n k (h i) (h i)`. -/

/-- **`⟨A f, f⟩` as a double sum over ordered disjoint pairs of `k`-subsets.** -/
private theorem layerIP_kneserLM_self_apply {n k : ℕ} (f : Finset (Fin n) → ℚ) :
    layerIP n k f (kneserLM n k f)
      = ∑ B ∈ T0EKR.uniformSubsets n k, ∑ A ∈ T0EKR.uniformSubsets n k,
          (if Disjoint A B then f B * f A else 0) := by
  rw [layerIP]
  refine Finset.sum_congr rfl fun B hB => ?_
  show f B * kneserOp n k f B = _
  rw [kneserOp_apply f (mem_uniformSubsets.mp hB), Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => by by_cases h : Disjoint A B <;> simp [h]

/-- **The quadratic form on an eigenspace decomposition.**  If `h = Σ_{i ≤ k} h_i` with
`h_i ∈ E i` and the pieces pairwise `layerIP`-orthogonal, then
`⟨A h, h⟩ = Σ_{i ≤ k} λ i · ‖h_i‖²`. -/
private theorem layerIP_kneserLM_sum_eigenspace {n k : ℕ} (_hn : 2 * k < n)
    {hf : ℕ → Finset (Fin n) → ℚ}
    (hfi : ∀ i ≤ k, hf i ∈ kneserEigenspace n k i)
    (horth : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → layerIP n k (hf i) (hf j) = 0) :
    layerIP n k (∑ i ∈ Finset.range (k + 1), hf i)
        (kneserLM n k (∑ i ∈ Finset.range (k + 1), hf i))
      = ∑ i ∈ Finset.range (k + 1), lam n k i * layerIP n k (hf i) (hf i) := by
  have hmap : kneserLM n k (∑ i ∈ Finset.range (k + 1), hf i)
      = ∑ i ∈ Finset.range (k + 1), lam n k i • hf i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact kneserEigenspace_scalar (hfi i (by omega))
  rw [hmap, layerIP_sum_left]
  have h1 : ∀ j ∈ Finset.range (k + 1),
      layerIP n k (hf j) (∑ i ∈ Finset.range (k + 1), lam n k i • hf i)
        = ∑ i ∈ Finset.range (k + 1), lam n k i * layerIP n k (hf j) (hf i) := by
    intro j _
    rw [layerIP_sum_right]
    exact Finset.sum_congr rfl fun i _ => by rw [layerIP_smul_right]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  refine Finset.sum_eq_single i ?_ ?_
  · intro j hj hji
    rw [Finset.mem_range] at hj
    rw [horth j (by omega) i (by omega) hji, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- **An intersecting family gives quadratic form `0`.**  For a `k`-uniform intersecting family
`F`, `⟨A 1_F, 1_F⟩ = 0`, since no two members of `F` are disjoint. -/
private theorem layerIP_indicator_kneserLM_eq_zero {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ B ∈ F, B.card = k) (hInt : IsIntersecting F) :
    layerIP n k (indicatorFun F) (kneserLM n k (indicatorFun F)) = 0 := by
  rw [layerIP_kneserLM_self_apply]
  have hinner : ∀ B ∈ T0EKR.uniformSubsets n k,
      (∑ A ∈ T0EKR.uniformSubsets n k,
          (if Disjoint A B then indicatorFun F B * indicatorFun F A else 0))
        = if B ∈ F then ∑ A ∈ F, (if Disjoint A B then (1 : ℚ) else 0) else 0 := by
    intro B _
    by_cases hBF : B ∈ F
    · rw [ite_eq_left hBF]
      have hfilter : ((T0EKR.uniformSubsets n k).filter (fun A => Disjoint A B)).filter
            (fun A => A ∈ F)
          = F.filter (fun A => Disjoint A B) := by
        ext A
        simp only [Finset.mem_filter, mem_uniformSubsets]
        constructor
        · rintro ⟨⟨_, hd⟩, hAF⟩
          exact ⟨hAF, hd⟩
        · rintro ⟨hAF, hd⟩
          exact ⟨⟨hF A hAF, hd⟩, hAF⟩
      have hleft : (∑ A ∈ T0EKR.uniformSubsets n k,
            (if Disjoint A B then indicatorFun F B * indicatorFun F A else 0))
          = ∑ A ∈ T0EKR.uniformSubsets n k, (if Disjoint A B then indicatorFun F A else 0) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [indicatorFun, ite_eq_left hBF, one_mul]
      have hcount : (∑ A ∈ T0EKR.uniformSubsets n k, (if Disjoint A B then indicatorFun F A else 0))
          = ((F.filter (fun A => Disjoint A B)).card : ℚ) := by
        have hcount1 : (∑ A ∈ (T0EKR.uniformSubsets n k).filter (fun A => Disjoint A B),
              indicatorFun F A)
            = (((T0EKR.uniformSubsets n k).filter (fun A => Disjoint A B)).filter
                (fun A => A ∈ F)).card := by
          simp only [indicatorFun]
          rw [Finset.sum_boole]
        rw [← Finset.sum_filter, hcount1, hfilter]
      have hright : (∑ A ∈ F, (if Disjoint A B then (1 : ℚ) else 0))
          = ((F.filter (fun A => Disjoint A B)).card : ℚ) := by
        rw [Finset.sum_boole]
      rw [hleft, hcount, hright]
    · rw [ite_eq_right hBF]
      refine Finset.sum_eq_zero fun A _ => ?_
      by_cases hd : Disjoint A B <;> simp [indicatorFun, hBF, hd]
  rw [Finset.sum_congr rfl hinner]
  refine Finset.sum_eq_zero fun B hB => ?_
  by_cases hBF : B ∈ F
  · rw [ite_eq_left hBF]
    refine Finset.sum_eq_zero fun A hA => ?_
    have hne : (A ∩ B).Nonempty := by
      have := hInt B hBF A hA
      rwa [Finset.inter_comm] at this
    have hnd : ¬ Disjoint A B := by
      intro hd
      exact hne.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
    rw [ite_eq_right hnd]
  · rw [ite_eq_right hBF]

/-- **Pointwise nonnegativity of the layer norm** `‖f‖² ≥ 0`. -/
private theorem layerIP_self_nonneg {n k : ℕ} (f : Finset (Fin n) → ℚ) :
    0 ≤ layerIP n k f f := by
  rw [layerIP]
  refine Finset.sum_nonneg fun B _ => ?_
  exact mul_self_nonneg (f B)

/-! ## 5. The `0`-th layer: `E 0` is the constant layer, and `‖h_0‖² = |F|² / C(n,k)`

Huang–Zhang use `‖~h_0‖² = |F|² / C(n,k)` in the final simplification: `E 0 = F_0` is spanned by
the all-ones vector `u_∅`, so `h_0 = a · u_∅`, and pairing `1_F = Σ_i h_i` against `u_∅ ∈ E 0`
gives `|F| = a · C(n,k)`. -/

/-- `V 0 = span{u_∅}`: the `0`-th filtration layer is the line of constants. -/
private theorem starFiltration_zero_eq {n k : ℕ} :
    starFiltration n k 0
      = Submodule.span ℚ ({starFun n k (∅ : Finset (Fin n))} : Set (Finset (Fin n) → ℚ)) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨S, hS⟩, rfl⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hS0
    exact Submodule.subset_span rfl
  · refine Submodule.span_le.mpr ?_
    rw [Set.singleton_subset_iff]
    exact starFun_mem_filtration (by simp)

/-- Every element of `E 0` is a multiple of the all-ones vector `u_∅`. -/
private theorem mem_eigenspace_zero_eq_smul {n k : ℕ} {v : Finset (Fin n) → ℚ}
    (hv : v ∈ kneserEigenspace n k 0) :
    ∃ a : ℚ, v = a • starFun n k (∅ : Finset (Fin n)) := by
  rw [kneserEigenspace_zero_eq, starFiltration_zero_eq] at hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨a, ha.symm⟩

/-- `‖u_∅‖² = C(n,k)`. -/
private theorem layerIP_starFun_empty_self {n k : ℕ} :
    layerIP n k (starFun n k (∅ : Finset (Fin n))) (starFun n k (∅ : Finset (Fin n)))
      = (Nat.choose n k : ℚ) := by
  rw [layerIP]
  have hpoint : ∀ B ∈ T0EKR.uniformSubsets n k,
      starFun n k (∅ : Finset (Fin n)) B * starFun n k (∅ : Finset (Fin n)) B = 1 := by
    intro B hB
    rw [starFun_eq_ite (S := (∅ : Finset (Fin n))) (B := B) (mem_uniformSubsets.mp hB),
      ite_eq_left (Finset.empty_subset B)]
    norm_num
  rw [Finset.sum_congr rfl hpoint]
  have hconst : (∑ _B ∈ T0EKR.uniformSubsets n k, (1 : ℚ))
      = ((T0EKR.uniformSubsets n k).card : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hconst]
  congr 1
  rw [T0EKR.uniformSubsets, Finset.card_powersetCard]
  simp

/-- `⟨1_F, u_∅⟩ = |F|` for a `k`-uniform family. -/
private theorem layerIP_indicator_starFun_empty {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ B ∈ F, B.card = k) :
    layerIP n k (indicatorFun F) (starFun n k (∅ : Finset (Fin n))) = (F.card : ℚ) := by
  rw [layerIP]
  have hpoint : ∀ B ∈ T0EKR.uniformSubsets n k,
      indicatorFun F B * starFun n k (∅ : Finset (Fin n)) B = if B ∈ F then (1 : ℚ) else 0 := by
    intro B hB
    rw [starFun_eq_ite (S := (∅ : Finset (Fin n))) (B := B) (mem_uniformSubsets.mp hB),
      ite_eq_left (Finset.empty_subset B), mul_one]
    rfl
  rw [Finset.sum_congr rfl hpoint]
  have hset : (T0EKR.uniformSubsets n k).filter (fun B => B ∈ F) = F := by
    ext B
    simp only [Finset.mem_filter, mem_uniformSubsets]
    exact ⟨fun h => h.2, fun h => ⟨hF B h, h⟩⟩
  rw [Finset.sum_boole, hset]

/-- **`‖h_0‖² = |F|² / C(n,k)`** for the `E 0`-component of the indicator of a `k`-uniform family. -/
private theorem h0_norm_sq {n k : ℕ} (hn : 2 * k < n) {F : Finset (Finset (Fin n))}
    (hF : ∀ B ∈ F, B.card = k) {hf : ℕ → Finset (Fin n) → ℚ}
    (hfi : ∀ i ≤ k, hf i ∈ kneserEigenspace n k i)
    (hfeq : indicatorFun F = ∑ i ∈ Finset.range (k + 1), hf i)
    (_horth : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → layerIP n k (hf i) (hf j) = 0) :
    layerIP n k (hf 0) (hf 0) = (F.card : ℚ) ^ 2 / (Nat.choose n k : ℚ) := by
  obtain ⟨a, ha⟩ := mem_eigenspace_zero_eq_smul (hfi 0 (by omega))
  have hone : starFun n k (∅ : Finset (Fin n)) ∈ kneserEigenspace n k 0 := by
    rw [kneserEigenspace_zero_eq]
    exact starFun_mem_filtration (by simp)
  have hCne : (Nat.choose n k : ℚ) ≠ 0 := by
    have hpos : 0 < Nat.choose n k := Nat.choose_pos (by omega)
    exact_mod_cast Nat.pos_iff_ne_zero.mp hpos
  have hpair2 : layerIP n k (hf 0) (starFun n k (∅ : Finset (Fin n)))
      = a * (Nat.choose n k : ℚ) := by
    rw [ha, layerIP_smul_left, layerIP_starFun_empty_self]
  have hpair : layerIP n k (indicatorFun F) (starFun n k (∅ : Finset (Fin n)))
      = layerIP n k (hf 0) (starFun n k (∅ : Finset (Fin n))) := by
    rw [hfeq, layerIP_sum_left]
    refine Finset.sum_eq_single 0 ?_ ?_
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      exact layerIP_eigenspace_orthogonal (i := j) (j := 0) hj0 (by omega) (by omega) hn
        (hfi j (by omega)) hone
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have haC : a * (Nat.choose n k : ℚ) = (F.card : ℚ) := by
    rw [← hpair2, ← hpair]
    exact layerIP_indicator_starFun_empty hF
  have hself : layerIP n k (hf 0) (hf 0) = a * a * (Nat.choose n k : ℚ) := by
    rw [ha, layerIP_smul_left, layerIP_smul_right, layerIP_starFun_empty_self]
    ring
  have ha' : a = (F.card : ℚ) / (Nat.choose n k : ℚ) := (eq_div_iff_mul_eq hCne).mpr haC
  rw [hself, ha']
  field_simp
  try ring

/-! ## 6. Huang–Zhang Lemma 3.2 (the Hoffman-type inequality for intersecting families)

Paper statement (`arXiv:2407.14091v1`, Lemma 3.2): for an intersecting family `F ⊂ C([n],k)` with
`n ≥ 2k+1`, `k > d ≥ 1`,

```
0 ≥ − (k−d)/(n−k)·C(n−k,k)·|F| + Σ_{i=0}^{d} [ (k−d)/(n−k)·C(n−k,k) + (−1)^i C(n−k−i,k−i) ] ‖~h_i‖²
```

where `~h = 1_F = Σ_{i=0}^{k} ~h_i` is the decomposition of the indicator vector of `F` into its
Kneser-graph eigenspace components.

Two ingredient lemmas:

* `c_ge_layer_choose` — the comparison `C(n−k−j, k−j) ≤ c := (k−d)/(n−k)·C(n−k,k)` for
  `d+1 ≤ j ≤ k`: binomial antitonicity plus Lemma 3.1 (`hz_lemma_3_1`);
* `c_add_lam_nonneg` — consequently `c + λ_j ≥ 0` for all `j ≥ d+1`, using
  `λ_j = (−1)^j C(n−k−j,k−j) ≥ −C(n−k−j,k−j)`.

The main theorem is stated **conditionally on the projection decomposition data** (`hf` with
`h_i ∈ E i`, `Σ h_i = 1_F`, pairwise orthogonal, `Σ ‖h_i‖² = |F|`) — exactly what
`projection_norm_decomposition` of `M3_Projection.lean` supplies.  No dimension count
(`dim F_i = C(n,i)`) is used here, and none is needed. -/

/-- The comparison `C(n−k−j, k−j) ≤ (k−d)/(n−k)·C(n−k,k)` for `d + 1 ≤ j ≤ k` and `2k+1 ≤ n`
(antitonicity of the layer binomials + Huang–Zhang Lemma 3.1). -/
private theorem c_ge_layer_choose {n k d j : ℕ} (hd1 : 1 ≤ d) (hdk : d < k) (hn1 : 2 * k + 1 ≤ n)
    (hdj : d + 1 ≤ j) (hjk : j ≤ k) :
    ((Nat.choose (n - k - j) (k - j) : ℕ) : ℚ)
      ≤ ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) := by
  have hn2 : 2 * k < n := by omega
  have hnk : 0 < n - k := by omega
  have hnkq : (0 : ℚ) < ((n - k : ℕ) : ℚ) := by exact_mod_cast hnk
  have hmono : Nat.choose (n - k - j) (k - j) ≤ Nat.choose (n - k - d - 1) (k - d - 1) := by
    rcases eq_or_lt_of_le hdj with h | h
    · subst h
      have e1 : n - k - (d + 1) = n - k - d - 1 := by omega
      have e2 : k - (d + 1) = k - d - 1 := by omega
      rw [e1, e2]
    · exact le_of_lt (choose_anti (j := d + 1) (i := j) h hjk hn2)
  have h31 : (n - k) * Nat.choose (n - k - d - 1) (k - d - 1) ≤ (k - d) * Nat.choose (n - k) k :=
    hz_lemma_3_1 hd1 hdk hn1
  have h31q : ((n - k : ℕ) : ℚ) * ((Nat.choose (n - k - d - 1) (k - d - 1) : ℕ) : ℚ)
      ≤ ((k - d : ℕ) : ℚ) * ((Nat.choose (n - k) k : ℕ) : ℚ) := by
    exact_mod_cast h31
  have hC : ((Nat.choose (n - k - j) (k - j) : ℕ) : ℚ)
      ≤ ((Nat.choose (n - k - d - 1) (k - d - 1) : ℕ) : ℚ) := by exact_mod_cast hmono
  have hchain : ((n - k : ℕ) : ℚ) * ((Nat.choose (n - k - j) (k - j) : ℕ) : ℚ)
      ≤ ((k - d : ℕ) : ℚ) * ((Nat.choose (n - k) k : ℕ) : ℚ) :=
    (mul_le_mul_of_nonneg_left hC (le_of_lt hnkq)).trans h31q
  rw [div_mul_eq_mul_div, le_div_iff₀' hnkq]
  exact hchain

/-- `c + λ_j ≥ 0` for `d + 1 ≤ j ≤ k`: `λ_j = (−1)^j C(n−k−j,k−j) ≥ −C(n−k−j,k−j)` and
`C(n−k−j,k−j) ≤ c` (`c_ge_layer_choose`). -/
private theorem c_add_lam_nonneg {n k d j : ℕ} (hd1 : 1 ≤ d) (hdk : d < k) (hn1 : 2 * k + 1 ≤ n)
    (hdj : d + 1 ≤ j) (hjk : j ≤ k) :
    0 ≤ ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) + lam n k j := by
  have hC : (0 : ℚ) ≤ ((Nat.choose (n - k - j) (k - j) : ℕ) : ℚ) := by positivity
  have hsgn : -((Nat.choose (n - k - j) (k - j) : ℕ) : ℚ) ≤ lam n k j := by
    rw [lam]
    rcases Nat.even_or_odd j with hj | hj
    · rw [hj.neg_one_pow, one_mul]
      linarith
    · rw [hj.neg_one_pow, neg_one_mul]
  have hc := c_ge_layer_choose hd1 hdk hn1 hdj hjk
  linarith

/-- **Huang–Zhang Lemma 3.2** (the Hoffman-type inequality), conditional on the projection data
`1_F = Σ_{i ≤ k} h_i`, `h_i ∈ E i`, pairwise orthogonal, `Σ ‖h_i‖² = |F|`. -/
private theorem lemma_3_2 {n k d : ℕ} (hd1 : 1 ≤ d) (hdk : d < k) (hn1 : 2 * k + 1 ≤ n)
    {F : Finset (Finset (Fin n))} (hF : ∀ B ∈ F, B.card = k) (hInt : IsIntersecting F)
    {hf : ℕ → Finset (Fin n) → ℚ}
    (hfi : ∀ i ≤ k, hf i ∈ kneserEigenspace n k i)
    (hfeq : indicatorFun F = ∑ i ∈ Finset.range (k + 1), hf i)
    (horth : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → layerIP n k (hf i) (hf j) = 0)
    (hnorm : ∑ i ∈ Finset.range (k + 1), layerIP n k (hf i) (hf i) = (F.card : ℚ)) :
    0 ≥ - ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * (F.card : ℚ)
      + ∑ i ∈ Finset.range (d + 1),
          ((((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) + (-1 : ℚ) ^ i * ((Nat.choose (n - k - i) (k - i) : ℕ) : ℚ))
            * layerIP n k (hf i) (hf i)) := by
  have hn2 : 2 * k < n := by omega
  have hsum0 : (∑ i ∈ Finset.range (k + 1), lam n k i * layerIP n k (hf i) (hf i)) = 0 := by
    have h := layerIP_kneserLM_sum_eigenspace (n := n) (k := k) hn2 hfi horth
    rw [← hfeq, layerIP_indicator_kneserLM_eq_zero hF hInt] at h
    exact h.symm
  have hsplit_g : (∑ i ∈ Finset.range (k + 1), lam n k i * layerIP n k (hf i) (hf i))
      = (∑ i ∈ Finset.range (d + 1), lam n k i * layerIP n k (hf i) (hf i))
        + ∑ i ∈ Finset.range (k - d),
            lam n k (d + 1 + i) * layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i)) := by
    rw [show k + 1 = d + 1 + (k - d) by omega, Finset.sum_range_add]
  have hsplit_w : (∑ i ∈ Finset.range (k + 1), layerIP n k (hf i) (hf i))
      = (∑ i ∈ Finset.range (d + 1), layerIP n k (hf i) (hf i))
        + ∑ i ∈ Finset.range (k - d),
            layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i)) := by
    rw [show k + 1 = d + 1 + (k - d) by omega, Finset.sum_range_add]
  have hA : (∑ i ∈ Finset.range (d + 1), (((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) + lam n k i) * layerIP n k (hf i) (hf i))
      = (∑ i ∈ Finset.range (d + 1), lam n k i * layerIP n k (hf i) (hf i))
        + ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * (∑ i ∈ Finset.range (d + 1), layerIP n k (hf i) (hf i)) := by
    have h1 : (∑ i ∈ Finset.range (d + 1), (((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) + lam n k i) * layerIP n k (hf i) (hf i))
        = (∑ i ∈ Finset.range (d + 1), ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * layerIP n k (hf i) (hf i))
          + ∑ i ∈ Finset.range (d + 1), lam n k i * layerIP n k (hf i) (hf i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← Finset.mul_sum]
    ring
  have hB : (∑ i ∈ Finset.range (k - d),
          (((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) + lam n k (d + 1 + i)) * layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i)))
      = (∑ i ∈ Finset.range (k - d),
            lam n k (d + 1 + i) * layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i)))
        + ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * (∑ i ∈ Finset.range (k - d),
            layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i))) := by
    have h1 : (∑ i ∈ Finset.range (k - d),
          (((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) + lam n k (d + 1 + i)) * layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i)))
        = (∑ i ∈ Finset.range (k - d),
              ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i)))
          + ∑ i ∈ Finset.range (k - d),
              lam n k (d + 1 + i) * layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← Finset.mul_sum]
    ring
  have hT : 0 ≤ ∑ i ∈ Finset.range (k - d),
      (((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) + lam n k (d + 1 + i)) * layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i)) := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact mul_nonneg (c_add_lam_nonneg hd1 hdk hn1 (by omega) (by omega))
      (layerIP_self_nonneg _)
  have hcmul : ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * (F.card : ℚ)
      = ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * (∑ i ∈ Finset.range (d + 1), layerIP n k (hf i) (hf i))
        + ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * (∑ i ∈ Finset.range (k - d),
            layerIP n k (hf (d + 1 + i)) (hf (d + 1 + i))) := by
    rw [← mul_add, ← hsplit_w, hnorm]
  have hobj : (∑ i ∈ Finset.range (d + 1), (((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) + lam n k i) * layerIP n k (hf i) (hf i))
      - ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * (F.card : ℚ) ≤ 0 := by
    linarith [hA, hB, hT, hsum0, hsplit_g, hcmul]
  simp only [lam] at hobj ⊢
  linarith [hobj]

/-! ## 7. Huang–Zhang Lemma 3.3 (the large-minimum-`d`-degree quadratic inequality)

Paper statement (`arXiv:2407.14091v1`, Lemma 3.3): if `δ_d(F) ≥ t := C(n−d−1,k−d−1)` then

```
0 ≤ Σ_{j=0}^{d} (−1)^j C(k−j,d−j) C(n−d−j,d−j) C(n−d−j,k−d) ‖~h_j‖²
      − 2·t·C(n−d,d)·C(k,d)·|F| + t²·C(n,d)·C(n−d,d)
```

and *strictly* if `δ_d(F) > t`.  The proof has two halves.

1. **Elementary half** (formalised here, gap-free): sum `(d_S − t)(d_T − t) ≥ 0` over all ordered
   disjoint pairs of `d`-subsets; expanding gives
   `0 ≤ D^T M D − 2t·C(n−d,d)·Σ_{|S|=d} d_S + t²·C(n,d)·C(n−d,d)`, i.e. `0 ≤ D^T M D − f|F| + g`
   with the paper's `f`, `g`, using the double counting `Σ_{|S|=d} d_S = C(k,d)|F|`
   (`sum_subsetDegree_eq`) and the counts `#{T : |T|=d, T ∩ S = ∅} = C(n−d,d)`,
   `#{(S,T) : |S|=|T|=d, S ∩ T = ∅} = C(n,d)C(n−d,d)`.  Strictness is obtained from any one
   disjoint pair with `d_S > t`, `d_T > t`.
   Here `D^T M D = degreeQuadForm n d F` is exactly the quadratic form
   `~hᵀ (W_{d,k}ᵀ W^{d,d} W_{d,k}) ~h` of the paper.
2. **Spectral half** (`hQ`, an explicit hypothesis of `lemma_3_3`): the paper's rewriting of that
   quadratic form into `Σ_{j ≤ d} b_j ‖~h_j‖²` with
   `b_j = (−1)^j C(k−j,d−j) C(n−d−j,d−j) C(n−d−j,k−d)`.  It uses **Lemma A.1** (the eigenvalue of
   `W_{i,k}ᵀ W_{i,k}` on `E_j`; only `j = 0` is available in the sibling branch `feat/t0-m3-p`) and
   **Lemma A.2** (the binomial identity collapsing the double sum).  The `j ≥ 1` case of Lemma A.1
   is the missing piece, so this half is carried as an explicit hypothesis and is *not* claimed.

No dimension count (`dim F_i = C(n,i)`) is used, here or in Lemma 3.2. -/

/-- The quadratic form `D^T M D` of the paper: `Σ_{S,T} [S ∩ T = ∅] d_S d_T` over ordered pairs of
`d`-subsets (the `d`-degree vector against the `(d,d)`-disjointness matrix). -/
private def degreeQuadForm (n d : ℕ) (F : Finset (Finset (Fin n))) : ℚ :=
  ∑ S ∈ T0EKR.uniformSubsets n d, ∑ T ∈ T0EKR.uniformSubsets n d,
    (if Disjoint S T then (T0EKR.subsetDegree F S : ℚ) * (T0EKR.subsetDegree F T : ℚ) else 0)

/-- **Count of `d`-subsets disjoint from a given `d`-set**: `C(n−d,d)`. -/
private theorem card_filter_disjoint_uniform {n d : ℕ} (_hdn : d ≤ n) {S : Finset (Fin n)}
    (hS : S.card = d) :
    ((T0EKR.uniformSubsets n d).filter (fun T => Disjoint S T)).card = Nat.choose (n - d) d := by
  have hset : (T0EKR.uniformSubsets n d).filter (fun T => Disjoint S T)
      = ((Finset.univ : Finset (Fin n)) \ S).powersetCard d := by
    ext T
    simp only [Finset.mem_filter, mem_uniformSubsets, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hc, hd⟩
      refine ⟨?_, hc⟩
      intro x hxT
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, fun hxS => (Finset.disjoint_right.mp hd) hxT hxS⟩
    · rintro ⟨hsub, hc⟩
      refine ⟨hc, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxS hxT
      have h := hsub hxT
      rw [Finset.mem_sdiff] at h
      exact h.2 hxS
  have hcardS : ((Finset.univ : Finset (Fin n)) \ S).card = n - d := by
    rw [Finset.card_sdiff, Finset.inter_univ]
    simp [hS]
  rw [hset, Finset.card_powersetCard, hcardS]

/-- Summing `g` over the *first* coordinate of the ordered disjoint pairs reduces to
`C(n−d,d) · Σ_S g S`. -/
private theorem disjointPairs_sum_fst {n d : ℕ} (hdn : d ≤ n) (g : Finset (Fin n) → ℚ) :
    (∑ S ∈ T0EKR.uniformSubsets n d, ∑ T ∈ T0EKR.uniformSubsets n d, (if Disjoint S T then g S else 0))
      = ((Nat.choose (n - d) d : ℕ) : ℚ) * ∑ S ∈ T0EKR.uniformSubsets n d, g S := by
  have hinner : ∀ S ∈ T0EKR.uniformSubsets n d,
      (∑ T ∈ T0EKR.uniformSubsets n d, (if Disjoint S T then g S else 0))
        = ((Nat.choose (n - d) d : ℕ) : ℚ) * g S := by
    intro S hS
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [card_filter_disjoint_uniform (n := n) (d := d) hdn (mem_uniformSubsets.mp hS)]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- …and over the *second* coordinate likewise (symmetry of `Disjoint`). -/
private theorem disjointPairs_sum_snd {n d : ℕ} (hdn : d ≤ n) (g : Finset (Fin n) → ℚ) :
    (∑ S ∈ T0EKR.uniformSubsets n d, ∑ T ∈ T0EKR.uniformSubsets n d, (if Disjoint S T then g T else 0))
      = ((Nat.choose (n - d) d : ℕ) : ℚ) * ∑ T ∈ T0EKR.uniformSubsets n d, g T := by
  rw [Finset.sum_comm]
  have hfilter : ∀ T : Finset (Fin n),
      (T0EKR.uniformSubsets n d).filter (fun S => Disjoint S T) = (T0EKR.uniformSubsets n d).filter (fun S => Disjoint T S) := by
    intro T
    refine Finset.filter_congr ?_
    intro S _
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hinner : ∀ T ∈ T0EKR.uniformSubsets n d,
      (∑ S ∈ T0EKR.uniformSubsets n d, (if Disjoint S T then g T else 0))
        = ((Nat.choose (n - d) d : ℕ) : ℚ) * g T := by
    intro T hT
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
    rw [card_filter_disjoint_uniform (n := n) (d := d) hdn (mem_uniformSubsets.mp hT)]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- **Number of ordered disjoint pairs of `d`-subsets**: `C(n,d)·C(n−d,d)`. -/
private theorem disjointPairCount {n d : ℕ} (hdn : d ≤ n) :
    (∑ S ∈ T0EKR.uniformSubsets n d, ∑ T ∈ T0EKR.uniformSubsets n d, (if Disjoint S T then (1 : ℚ) else 0))
      = ((Nat.choose n d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) := by
  rw [disjointPairs_sum_fst (n := n) (d := d) hdn (g := fun _ => (1 : ℚ))]
  have hcard : (∑ S ∈ T0EKR.uniformSubsets n d, (1 : ℚ)) = ((Nat.choose n d : ℕ) : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [T0EKR.uniformSubsets, Finset.card_powersetCard]
    simp
  rw [hcard]
  ring

/-- Expansion of `Σ_{x,y} [c x y] (a x − t)(b y − t)` into the three constituent sums. -/
private theorem nested_sum_expand {ι : Type*} (s : Finset ι) (c : ι → ι → Prop)
    [DecidableRel c] (a b : ι → ℚ) (t : ℚ) :
    (∑ x ∈ s, ∑ y ∈ s, (if c x y then (a x - t) * (b y - t) else 0))
      = (∑ x ∈ s, ∑ y ∈ s, (if c x y then a x * b y else 0))
        - t * ((∑ x ∈ s, ∑ y ∈ s, (if c x y then a x else 0))
            + (∑ x ∈ s, ∑ y ∈ s, (if c x y then b y else 0)))
        + t ^ 2 * (∑ x ∈ s, ∑ y ∈ s, (if c x y then (1 : ℚ) else 0)) := by
  have hinner : ∀ x ∈ s, (∑ y ∈ s, (if c x y then (a x - t) * (b y - t) else 0))
      = (∑ y ∈ s, (if c x y then a x * b y else 0))
        - t * (∑ y ∈ s, (if c x y then a x else 0))
        - t * (∑ y ∈ s, (if c x y then b y else 0))
        + t ^ 2 * (∑ y ∈ s, (if c x y then (1 : ℚ) else 0)) := by
    intro x _
    have hp : ∀ y ∈ s, (if c x y then (a x - t) * (b y - t) else 0)
        = (if c x y then a x * b y else 0) - t * (if c x y then a x else 0)
          - t * (if c x y then b y else 0) + t ^ 2 * (if c x y then (1 : ℚ) else 0) := by
      intro y _
      by_cases h : c x y
      · simp only [h, ite_true]
        ring
      · simp only [h, ite_false]
        ring
    rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **The expansion of the paper's elementary half**: with `D^T M D` rewritten as the paper's
`b`-combination (hypothesis `hQ`), the disjoint-pair square sum equals
`Σ_j b_j ‖h_j‖² − f|F| + g`. -/
private theorem degree_form_expand {n k d : ℕ} (hdn : d ≤ n)
    {F : Finset (Finset (Fin n))} (hUnif : IsUniformFamily k F)
    {hf : ℕ → Finset (Fin n) → ℚ}
    (hQ : degreeQuadForm n d F
      = ∑ j ∈ Finset.range (d + 1), hzB n k d j * layerIP n k (hf j) (hf j)) :
    (∑ S ∈ T0EKR.uniformSubsets n d, ∑ T ∈ T0EKR.uniformSubsets n d, (if Disjoint S T then ((T0EKR.subsetDegree F S : ℚ) - ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)) * ((T0EKR.subsetDegree F T : ℚ) - ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)) else 0))
      = (∑ j ∈ Finset.range (d + 1), hzB n k d j * layerIP n k (hf j) (hf j))
        - 2 * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ) * (F.card : ℚ) + ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) ^ 2 * ((Nat.choose n d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) := by
  have hQ' : (∑ S ∈ T0EKR.uniformSubsets n d, ∑ T ∈ T0EKR.uniformSubsets n d, (if Disjoint S T then (T0EKR.subsetDegree F S : ℚ) * (T0EKR.subsetDegree F T : ℚ) else 0))
      = ∑ j ∈ Finset.range (d + 1), hzB n k d j * layerIP n k (hf j) (hf j) := by
    simpa only [degreeQuadForm] using hQ
  have hdd : (∑ S ∈ T0EKR.uniformSubsets n d, (T0EKR.subsetDegree F S : ℚ)) = ((Nat.choose k d : ℕ) : ℚ) * (F.card : ℚ) := by
    rw [← Nat.cast_sum, sum_subsetDegree_eq hUnif]
    push_cast
    ring
  have hexp := nested_sum_expand (T0EKR.uniformSubsets n d) (fun S T => Disjoint S T) (fun S => (T0EKR.subsetDegree F S : ℚ)) (fun T => (T0EKR.subsetDegree F T : ℚ)) ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)
  have hfst := disjointPairs_sum_fst (n := n) (d := d) hdn (g := fun S => (T0EKR.subsetDegree F S : ℚ))
  have hsnd := disjointPairs_sum_snd (n := n) (d := d) hdn (g := fun T => (T0EKR.subsetDegree F T : ℚ))
  have hcnt := disjointPairCount (n := n) (d := d) hdn
  rw [hexp, hQ', hfst, hsnd, hcnt, hdd]
  ring

/-- **Huang–Zhang Lemma 3.3**, with the spectral half (`Lemma A.1`/`A.2`) carried as the explicit
hypothesis `hQ`. -/
private theorem lemma_3_3 {n k d : ℕ} (_hdk : d < k) (hdn : d ≤ n)
    {F : Finset (Finset (Fin n))} (hUnif : IsUniformFamily k F)
    (hdeg : ∀ D ∈ T0EKR.uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1) ≤ T0EKR.subsetDegree F D)
    {hf : ℕ → Finset (Fin n) → ℚ}
    (hQ : degreeQuadForm n d F
      = ∑ j ∈ Finset.range (d + 1), hzB n k d j * layerIP n k (hf j) (hf j)) :
    0 ≤ (∑ j ∈ Finset.range (d + 1), hzB n k d j * layerIP n k (hf j) (hf j))
        - 2 * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ) * (F.card : ℚ) + ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) ^ 2 * ((Nat.choose n d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) := by
  have hdegq : ∀ S ∈ T0EKR.uniformSubsets n d, ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) ≤ (T0EKR.subsetDegree F S : ℚ) := fun S hS => by exact_mod_cast hdeg S hS
  have hnonneg : 0 ≤ ∑ S ∈ T0EKR.uniformSubsets n d, ∑ T ∈ T0EKR.uniformSubsets n d,
      (if Disjoint S T then ((T0EKR.subsetDegree F S : ℚ) - ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)) * ((T0EKR.subsetDegree F T : ℚ) - ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)) else 0) := by
    refine Finset.sum_nonneg fun S hS => Finset.sum_nonneg fun T hT => ?_
    by_cases hd : Disjoint S T
    · rw [ite_eq_left hd]
      exact mul_nonneg (sub_nonneg.mpr (hdegq S hS)) (sub_nonneg.mpr (hdegq T hT))
    · rw [ite_eq_right hd]
  have hval := degree_form_expand (n := n) (k := k) (d := d) hdn hUnif hQ
  linarith [hnonneg, hval]

/-- **Huang–Zhang Lemma 3.3, strict form** (`δ_d(F) > t`), again conditional on the spectral half
`hQ`.  Strictness comes from any single disjoint pair of `d`-sets, whose two factors are both
strictly positive; such a pair exists as soon as `C(n−d,d) > 0`, i.e. `2d ≤ n`. -/
private theorem lemma_3_3_strict {n k d : ℕ} (_hdk : d < k) (hdn : d ≤ n) (h2d : 2 * d ≤ n)
    {F : Finset (Finset (Fin n))} (hUnif : IsUniformFamily k F)
    (hdeg : ∀ D ∈ T0EKR.uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1) < T0EKR.subsetDegree F D)
    {hf : ℕ → Finset (Fin n) → ℚ}
    (hQ : degreeQuadForm n d F
      = ∑ j ∈ Finset.range (d + 1), hzB n k d j * layerIP n k (hf j) (hf j)) :
    0 < (∑ j ∈ Finset.range (d + 1), hzB n k d j * layerIP n k (hf j) (hf j))
        - 2 * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ) * (F.card : ℚ) + ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) ^ 2 * ((Nat.choose n d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) := by
  have hdegq : ∀ S ∈ T0EKR.uniformSubsets n d, ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) < (T0EKR.subsetDegree F S : ℚ) := fun S hS => by exact_mod_cast hdeg S hS
  have hle : ∀ S ∈ T0EKR.uniformSubsets n d, ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) ≤ (T0EKR.subsetDegree F S : ℚ) := fun S hS => le_of_lt (hdegq S hS)
  have hterm : ∀ S ∈ T0EKR.uniformSubsets n d, ∀ T ∈ T0EKR.uniformSubsets n d, 0 ≤
      (if Disjoint S T then ((T0EKR.subsetDegree F S : ℚ) - ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)) * ((T0EKR.subsetDegree F T : ℚ) - ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)) else 0) := by
    intro S hS T hT
    by_cases hd : Disjoint S T
    · rw [ite_eq_left hd]
      exact mul_nonneg (sub_nonneg.mpr (hle S hS)) (sub_nonneg.mpr (hle T hT))
    · rw [ite_eq_right hd]
  have hUne : (T0EKR.uniformSubsets n d).Nonempty := by
    rw [← Finset.card_pos]
    rw [show (T0EKR.uniformSubsets n d).card = Nat.choose n d from by
      rw [T0EKR.uniformSubsets, Finset.card_powersetCard]; simp]
    exact Nat.choose_pos hdn
  have hpos : 0 < ∑ S ∈ T0EKR.uniformSubsets n d, ∑ T ∈ T0EKR.uniformSubsets n d,
      (if Disjoint S T then ((T0EKR.subsetDegree F S : ℚ) - ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)) * ((T0EKR.subsetDegree F T : ℚ) - ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)) else 0) := by
    obtain ⟨S₀, hS₀⟩ := hUne
    refine Finset.sum_pos' (fun S hS => Finset.sum_nonneg fun T hT => hterm S hS T hT)
      ⟨S₀, hS₀, ?_⟩
    have hTne : ((T0EKR.uniformSubsets n d).filter (fun T => Disjoint S₀ T)).Nonempty := by
      rw [← Finset.card_pos,
        card_filter_disjoint_uniform (n := n) (d := d) hdn (mem_uniformSubsets.mp hS₀)]
      exact Nat.choose_pos (by omega)
    obtain ⟨T₀, hT₀⟩ := hTne
    rw [Finset.mem_filter] at hT₀
    refine Finset.sum_pos' (fun T hT => hterm S₀ hS₀ T hT) ⟨T₀, hT₀.1, ?_⟩
    rw [ite_eq_left hT₀.2]
    exact mul_pos (sub_pos.mpr (hdegq S₀ hS₀)) (sub_pos.mpr (hdegq T₀ hT₀.1))
  have hval := degree_form_expand (n := n) (k := k) (d := d) hdn hUnif hQ
  linarith [hpos, hval]

/-! ## 8. Assembly: the final step of Huang–Zhang's Theorem 1.1

The paper's argument ends by combining Lemma 3.2 and Lemma 3.3 into

```
0 < ( |F| − C(n−1,k−1) ) · ( |F| − C(n−d−1,k−d−1)·C(n,d)/C(k,d) )        (★)
```

using three "claims" (Claim 1: the `‖~h_0‖²` coefficient is `n(k−d)/(k(n−d))·b₀ > 0`; Claim 2:
`b_i ≤ a_i b_1/a_1` for `2 ≤ i ≤ d`; Claim 3: `f − b_1 c/a_1 = (2kn−dk−dn)/(k(n−d))·t·C(n−d,d)C(k,d)`)
together with `‖~h_0‖² = |F|²/C(n,k)` (proved in §5 above) and `‖~h_i‖² ≥ 0`.

Here we formalise

* `hz_star_step` — the pure order-theoretic core of (★) ⟹ `|F| > C(n−1,k−1)`;
* `m3_2_final_step` — (★) + the `d`-degree hypothesis + Erdős–Ko–Rado (milestone M2, still OPEN,
  supplied as the hypothesis `hEKR`) give `False`, i.e. `M3_HigherDegreeProp` **modulo (★)**;
* `m3_2_reduction_of_gaps` — the conditional chain: all of Huang–Zhang's spectral inputs that we
  *have* proved (Lemma 3.2; the elementary half of Lemma 3.3 incl. its strict form; `‖~h_0‖²`;
  the double counting; the disjoint-pair counts) are wired together, and the only remaining inputs
  are named explicitly as hypotheses:
  - `hGapA1` — **the spectral half of Lemma 3.3**: `D^T M D = Σ_{j≤d} b_j ‖~h_j‖²`
    (Lemma A.1 for `j ≥ 1` + Lemma A.2 of the paper);
  - `hGapComb` — the paper's final arithmetic combination (Claims 1–3 + the substitution
    `‖~h_0‖² = |F|²/C(n,k)`), stated as the pure-`ℚ` implication it is;
  - `hEKR` — the classical Erdős–Ko–Rado bound `|F| ≤ C(n−1,k−1)` (milestone M2).

Each of the three is a precisely stated, satisfiable proposition, and each is flagged in the wave-9
report as **not proved**.  This is the assembly layer: once `hGapA1` (Lemma A.1 at `j ≥ 1`) is
closed in a sibling branch, only `hGapComb` (pure arithmetic) and `hEKR` (M2) remain. -/

/-- **The final step of (★).**  From `B < x` and `0 < (x − A)(x − B)` conclude `A < x`. -/
private theorem hz_star_step {x A B : ℚ} (hx : B < x) (h : 0 < (x - A) * (x - B)) : A < x := by
  have h1 : 0 < x - B := sub_pos.mpr hx
  have h2 : 0 < x - A := by
    have := mul_pos h (inv_pos.mpr h1)
    rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt h1), mul_one] at this
  exact sub_pos.mp h2

/-- **(★) + the `d`-degree hypothesis + Erdős–Ko–Rado rule out `F`** — the paper's last paragraph.
`hEKR` is the (still unproved) classical EKR bound of milestone M2. -/
private theorem m3_2_final_step {n k d : ℕ} (hdk : d < k) (hn : 2 * k + 2 * d - 3 ≤ n)
    {F : Finset (Finset (Fin n))} (hUnif : IsUniformFamily k F)
    (hDeg : ∀ D ∈ T0EKR.uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1) < T0EKR.subsetDegree F D)
    (hEKR : (F.card : ℚ) ≤ ((Nat.choose (n - 1) (k - 1) : ℕ) : ℚ))
    (hstar : 0 < ((F.card : ℚ) - ((Nat.choose (n - 1) (k - 1) : ℕ) : ℚ)) * ((F.card : ℚ) - (((Nat.choose n d : ℕ) : ℚ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) / ((Nat.choose k d : ℕ) : ℚ)))) :
    False := by
  have hlb := hz_degree_lower_bound (n := n) (k := k) (d := d) hn hdk hUnif hDeg
  have hkd_pos : (0 : ℚ) < ((Nat.choose k d : ℕ) : ℚ) := by
    have : 0 < Nat.choose k d := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hBltx : ((Nat.choose n d : ℕ) : ℚ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) / ((Nat.choose k d : ℕ) : ℚ) < (F.card : ℚ) := by
    rw [div_lt_iff₀ hkd_pos]
    have hcast : ((Nat.choose n d * Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)
        < ((F.card * Nat.choose k d : ℕ) : ℚ) := by exact_mod_cast hlb
    push_cast at hcast
    linarith [hcast]
  have hx := hz_star_step hBltx hstar
  linarith

/-- **The M3.2 assembly chain, conditional on the two named gaps.**  All spectral inputs proved in
this file (Lemma 3.2, the elementary + strict halves of Lemma 3.3, `‖~h_0‖² = |F|²/C(n,k)`, the
disjoint-pair counts, the double counting) are wired together; the hypotheses `hGapA1`, `hGapComb`,
`hEKR` are exactly the inputs that are not proved (see the section comment). -/
private theorem m3_2_reduction_of_gaps {n k d : ℕ} (hd3 : 3 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n)
    {F : Finset (Finset (Fin n))} (hUnif : IsUniformFamily k F) (hInt : IsIntersecting F)
    (hDeg : ∀ D ∈ T0EKR.uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1) < T0EKR.subsetDegree F D)
    {hf : ℕ → Finset (Fin n) → ℚ}
    (hfi : ∀ i ≤ k, hf i ∈ kneserEigenspace n k i)
    (hfeq : indicatorFun F = ∑ i ∈ Finset.range (k + 1), hf i)
    (horth : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → layerIP n k (hf i) (hf j) = 0)
    (hnorm : ∑ i ∈ Finset.range (k + 1), layerIP n k (hf i) (hf i) = (F.card : ℚ))
    (hEKR : (F.card : ℚ) ≤ ((Nat.choose (n - 1) (k - 1) : ℕ) : ℚ))
    (hGapA1 : degreeQuadForm n d F
      = ∑ j ∈ Finset.range (d + 1), hzB n k d j * layerIP n k (hf j) (hf j))
    (hGapComb : ∀ w : ℕ → ℚ,
      (0 ≥ - ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * (F.card : ℚ) + ∑ i ∈ Finset.range (d + 1), hzA n k d i * w i) →
      (0 < (∑ j ∈ Finset.range (d + 1), hzB n k d j * w j)
            - 2 * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ) * (F.card : ℚ) + ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) ^ 2 * ((Nat.choose n d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ)) →
      (∀ i, 0 ≤ w i) →
      w 0 = (F.card : ℚ) ^ 2 / (Nat.choose n k : ℚ) →
      0 < ((F.card : ℚ) - ((Nat.choose (n - 1) (k - 1) : ℕ) : ℚ)) * ((F.card : ℚ) - (((Nat.choose n d : ℕ) : ℚ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) / ((Nat.choose k d : ℕ) : ℚ)))) :
    False := by
  have hn1 : 2 * k + 1 ≤ n := by omega
  have hd1 : 1 ≤ d := by omega
  have hdn : d ≤ n := by omega
  have h2d : 2 * d ≤ n := by omega
  have h32 := lemma_3_2 (n := n) (k := k) (d := d) hd1 hdk hn1 hUnif hInt hfi hfeq horth hnorm
  have h32' : 0 ≥ - ((((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)) * (F.card : ℚ)
      + ∑ i ∈ Finset.range (d + 1), hzA n k d i * layerIP n k (hf i) (hf i) := by
    simpa only [hzA] using h32
  have h33 := lemma_3_3_strict (n := n) (k := k) (d := d) hdk hdn h2d hUnif hDeg hGapA1
  have hw0 := h0_norm_sq (n := n) (k := k) (by omega) hUnif hfi hfeq horth
  have hnn : ∀ i, 0 ≤ layerIP n k (hf i) (hf i) := fun i => layerIP_self_nonneg _
  have hstar := hGapComb (fun i => layerIP n k (hf i) (hf i)) h32' h33 hnn hw0
  exact m3_2_final_step hdk hn hUnif hDeg hEKR hstar

/-! ## 9. Non-vacuity witnesses

`lemma_3_2` is stated for projection data `hf`; we check that this data always exists in the target
regime (`projection_norm_decomposition` supplies it for any `k`-uniform family with `2k < n`), so
the Lemma 3.2 inequality is a genuine statement about every `2`-uniform intersecting family in
`Fin 5` (not an empty one).  This also exercises the wiring
`projection_norm_decomposition → lemma_3_2`. -/
private example (F : Finset (Finset (Fin 5))) (hF : ∀ B ∈ F, B.card = 2) (hInt : IsIntersecting F) :
    ∃ hf : ℕ → Finset (Fin 5) → ℚ,
      (∀ i ≤ 2, hf i ∈ kneserEigenspace 5 2 i) ∧
      indicatorFun F = ∑ i ∈ Finset.range 3, hf i ∧
      (∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → layerIP 5 2 (hf i) (hf j) = 0) ∧
      (∑ i ∈ Finset.range 3, layerIP 5 2 (hf i) (hf i)) = (F.card : ℚ) ∧
      (0 ≥ - ((((2 - 1 : ℕ) : ℚ) / ((5 - 2 : ℕ) : ℚ)) * ((Nat.choose (5 - 2) 2 : ℕ) : ℚ)) * (F.card : ℚ)
        + ∑ i ∈ Finset.range 2,
            ((((((2 - 1 : ℕ) : ℚ) / ((5 - 2 : ℕ) : ℚ)) * ((Nat.choose (5 - 2) 2 : ℕ) : ℚ)) + (-1 : ℚ) ^ i * ((Nat.choose (5 - 2 - i) (2 - i) : ℕ) : ℚ))
              * layerIP 5 2 (hf i) (hf i))) := by
  obtain ⟨hf, hfi, hfeq, horth, hsum, hnn⟩ :=
    projection_norm_decomposition (n := 5) (k := 2) (by norm_num) hF
  have horth' : ∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → layerIP 5 2 (hf i) (hf j) = 0 :=
    fun i hi j hj hij => horth i (Finset.mem_range.mpr (by omega)) j
      (Finset.mem_range.mpr (by omega)) hij
  exact ⟨hf, hfi, hfeq, horth', hsum.trans hnn,
    lemma_3_2 (n := 5) (k := 2) (d := 1) (by norm_num) (by norm_num) (by norm_num)
      hF hInt hfi hfeq horth' (hsum.trans hnn)⟩

/-- The concrete `t = C(n−d−1,k−d−1)` and the two roots of `(★)` are non-degenerate for a concrete
parameter triple in the M3.2 regime (`n = 11`, `k = 4`, `d = 3`), so `m3_2_final_step` is not
vacuous: `C(n−d−1,k−d−1) = C(7,0) = 1`, `C(n,d)/C(k,d) = 165/4`, and `C(n−1,k−1) = C(10,3) = 120`. -/
private example : Nat.choose (11 - 3 - 1) (4 - 3 - 1) = 1 ∧ Nat.choose (11 - 1) (4 - 1) = 120 ∧
    Nat.choose 11 3 = 165 ∧ Nat.choose 4 3 = 4 ∧ 3 ≤ 3 ∧ 3 < 4 ∧ 2 * 4 + 2 * 3 - 3 ≤ 11 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end T0EKR.Proofs
