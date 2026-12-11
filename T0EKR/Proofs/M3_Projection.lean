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
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Finiteness.Basic
import T0EKR.Spec

/-!
# T0EKR.Proofs.M3_Projection — the projection / `‖h_j‖²` layer of M3.2

Blueprint `w8` card "M3 projection layer".  Starting point: the kernel-verified engine of
`T0EKR/Proofs/M3_JohnsonScheme_Spectral.lean` (branch `feat/t0-m3-r` @45412d9):

* `W i = starFiltration n k i = span{u_S : |S| ≤ i}` (the blueprint's `F_i`),
* `A = kneserLM n k` (the Kneser adjacency operator on the `k`-th layer),
* `A u_S = (−1)^{|S|} C(n−k−|S|, k−|S|) u_S  mod  W (|S|−1)` (its scalar action mod the
  previous layer, `kneserOp_starFun_sub_smul_mem`).

This file adds §1–§3 (all `private`, no milestone binding):

* **§1** re-copies the counting engine and the spectral-eigenvalue facts (private, since Lean
  `private` names do not cross file boundaries).
* **§2** the eigenvalue layer: `λ i = (−1)^i C(n−k−i, k−i)` is *injective* on `{0,…,k}` for
  `2k < n`, `(A − λ i)(W i) ≤ W (i−1)`, and the eigenspace
  `E i = W i ⊓ ker (A − λ i)`: `A = λ i` on `E i`, `E i ⊓ W (i−1) = ⊥`, and the direct-sum
  decomposition `W i = W (i−1) ⊔ E i` (i.e. `V i = V(i−1) ⊔ E i`).
* **§3** the projection / `‖h_j‖²` layer: the explicit inner product
  `⟨f,g⟩ = Σ_{|B| = k} f B * g B` of the `k`-th layer, self-adjointness of `A`, orthogonality
  `E i ⟂ E j` for `i ≠ j`, the existence of the orthogonal decomposition
  `h = h₀ + ⋯ + h_k` with `h_i ∈ E i`, and `Σ ‖h_i‖² = ‖h‖² = |F|` for the indicator vector of a
  `k`-uniform family.

Anti-cheat: no `sorry`/`axiom`/`unsafe`/`native_decide`/…; all declarations `private`.
-/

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



end T0EKR.Proofs
