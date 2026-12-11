import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import T0EKR.Spec

/-!
# T0EKR.Proofs.M3_StarIndep_Spectral — injectivity of the level incidence map (M3.2 gap 1)

Gap 1 of M3.2 (`w8/AUDIT_W8B.md`) is `dim F_i = C(n,i)` for `F_i = span{u_S : |S| = i}` on the
`k`-th layer, `i ≤ k`, `i + k ≤ n`; equivalently the star Gram matrix
`G_i(S,T) = C(n − |S ∪ T|, k − |S ∪ T|)` is nonsingular.

This file takes the **operator / zero-space** route, and closes the gap with an *elementary*
argument that avoids the Bose–Mesner eigenmatrix machinery of the Johnson scheme altogether:

* `zeta_inj` — the incidence ("zeta") transform of the Boolean lattice,
  `x ↦ (A ↦ Σ_{S ⊆ A, |S| = i} x_S)`, is **injective on the `i`-th level** as soon as
  `i ≤ k` and `i + k ≤ card U` (target level `k`).  This is *the* combinatorial engine.
  Proof: induction on `i`.  Subtracting the two equations at `B ∪ {u}` and `B ∪ {v}` produces,
  for every pair of ground elements, a level-`(i−1)` problem on `U \ {u,v}` (exactly where the
  hypothesis `i + k ≤ card U` is consumed); the induction hypothesis makes `x` invariant under
  swapping one element, and the Johnson graph on `i`-subsets is connected, so `x` is constant;
  a single non-zero equation `Σ_{S ⊆ A} x_S = C(k,i)·c = 0` then forces `c = 0`.
* `starGram_posdef` — consequently the explicit Gram matrix is **positive definite**:
  `x ≠ 0 ⇒ 0 < Σ_{S,T} x_S x_T · C(n − |S∪T|, k − |S∪T|)` (the `0` convention off `|S∪T| ≤ k`),
  via `xᵀ G x = Σ_{|A| = k} (Σ_{S ⊆ A} x_S)²`.
* `starVec_linearIndependent` — `{u_S : |S| = i}` is linearly independent on the `k`-th layer.
* `starSpan_finrank` — `finrank ℚ (span{u_S : |S| = i}) = C(n,i)`, i.e. `dim F_i = C(n,i)`.

Contrast with the spectral route (Godsil–Meagher (6.11) + Lemma A.1: `G_i` is a Bose–Mesner
element whose eigenvalues are the dual-Hahn values, all of which are positive) — see the closing
section for the arithmetic positivity lemmas that route needs, which are also proved here.

Everything is `private`; no milestone binding is declared (M3 stays OPEN, `roadmap.json` untouched).
-/

namespace T0EKR.Proofs

/-! ## 1. The incidence ("zeta") transform of the Boolean lattice: injectivity

For `U : Finset α`, `i ≤ k`, `i + k ≤ U.card`, the map
`ℚ^{i-subsets of U} → ℚ^{k-subsets of U}`, `x ↦ (A ↦ Σ_{S ⊆ A} x_S)` is injective.
Equivalently: if all `k`-level sums of `x` vanish then `x = 0`. -/

variable {α : Type*} [DecidableEq α]

/-- The `i`-subsets of `U` that are contained in `A` are exactly the `i`-subsets of `A`
(for `A ⊆ U`). -/
private theorem filter_powersetCard_subset_eq {U A : Finset α} (hAU : A ⊆ U) (i : ℕ) :
    (U.powersetCard i).filter (fun S => S ⊆ A) = A.powersetCard i := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨-, hc⟩, hSA⟩
    exact ⟨hSA, hc⟩
  · rintro ⟨hSA, hc⟩
    exact ⟨⟨hSA.trans hAU, hc⟩, hSA⟩

/-- Summing over the `i`-subsets of `U` with an indicator of `S ⊆ A` is summing over the
`i`-subsets of `A`, for `A ⊆ U`. -/
private theorem sum_powersetCard_ite_of_subset {U A : Finset α} (hAU : A ⊆ U) (i : ℕ)
    (x : Finset α → ℚ) :
    (∑ S ∈ U.powersetCard i, if S ⊆ A then x S else 0) = ∑ S ∈ A.powersetCard i, x S := by
  rw [← Finset.sum_filter, filter_powersetCard_subset_eq hAU i]

/-- **Invariance under a one-element swap.**  If for every pair `a, b` of ground elements of `U`
the values of `x` at `insert a T` and `insert b T` agree (for `|T| = i`, `T ⊆ U \ {a,b}`), then
`x` is constant on the `(i+1)`-subsets of `U`: the Johnson graph on them is connected and every
edge is exactly such a swap.  Proved by induction on `|S \ T|`. -/
private theorem eq_of_swap {i : ℕ} {U : Finset α} {x : Finset α → ℚ}
    (hstep : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∀ T, T ⊆ U \ {a, b} → T.card = i →
      x (insert a T) = x (insert b T)) :
    ∀ S T, S ⊆ U → T ⊆ U → S.card = i + 1 → T.card = i + 1 → x S = x T := by
  intro S T hSU hTU hS hT
  suffices H : ∀ d, ∀ S T, S ⊆ U → T ⊆ U → S.card = i + 1 → T.card = i + 1 →
      (S \ T).card ≤ d → x S = x T by
    exact H (S \ T).card S T hSU hTU hS hT le_rfl
  intro d
  induction d with
  | zero =>
    intro S T hSU hTU hS hT hle
    have hcard0 : (S \ T).card = 0 := Nat.le_zero.mp hle
    have hsub : S ⊆ T := by
      rw [← Finset.sdiff_eq_empty_iff_subset]; exact Finset.card_eq_zero.mp hcard0
    have : S = T := Finset.eq_of_subset_of_card_le hsub (by rw [hS, hT])
    rw [this]
  | succ d ih =>
    intro S T hSU hTU hS hT hle
    by_cases hsub : S ⊆ T
    · have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by rw [hS, hT])
      rw [hST]
    · obtain ⟨a, haS, haT⟩ : ∃ a, a ∈ S ∧ a ∉ T := by
        by_contra h
        simp only [not_exists, not_and, not_not] at h
        exact hsub fun y hy => h y hy
      have hTS : ∃ b, b ∈ T ∧ b ∉ S := by
        by_contra h
        simp only [not_exists, not_and, not_not] at h
        have hsub' : T ⊆ S := fun y hy => h y hy
        have hTS' : T = S := Finset.eq_of_subset_of_card_le hsub' (by rw [hS, hT])
        exact hsub (hTS' ▸ Finset.Subset.refl T)
      obtain ⟨b, hbT, hbS⟩ := hTS
      have hab : a ≠ b := fun h => haT (h ▸ hbT)
      have hbU : b ∈ U := hTU hbT
      have herase : (S.erase a).card = i := by
        rw [Finset.card_erase_of_mem haS, hS]; omega
      have hEraseU : S.erase a ⊆ U \ {a, b} := by
        intro y hy
        have hyS : y ∈ S := Finset.mem_of_mem_erase hy
        have hya : y ≠ a := Finset.ne_of_mem_erase hy
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨hSU hyS, fun h => ?_⟩
        rcases h with h | h
        · exact hya h
        · exact hbS (h ▸ hyS)
      have hkey : x S = x (insert b (S.erase a)) := by
        simpa only [Finset.insert_erase haS] using
          hstep a (hSU haS) b hbU hab (S.erase a) hEraseU herase
      have hcard' : (insert b (S.erase a) \ T).card ≤ d := by
        have hset : insert b (S.erase a) \ T = (S \ T) \ {a} := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hy | ⟨hya, hyS⟩, hyT⟩
            · exact absurd (by rw [hy]; exact hbT) hyT
            · exact ⟨⟨hyS, hyT⟩, hya⟩
          · rintro ⟨⟨hyS, hyT⟩, hya⟩
            exact ⟨Or.inr ⟨hya, hyS⟩, hyT⟩
        have haST : a ∈ S \ T := Finset.mem_sdiff.mpr ⟨haS, haT⟩
        have hcard1 : ((S \ T) \ {a}).card = (S \ T).card - 1 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem haST]
        rw [hset, hcard1]
        omega
      have hcard'' : (insert b (S.erase a)).card = i + 1 := by
        rw [Finset.card_insert_of_notMem (fun h => hbS (Finset.mem_of_mem_erase h)), herase]
      have hbU' : insert b (S.erase a) ⊆ U := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hbU
        · exact hSU (Finset.mem_of_mem_erase hy)
      exact hkey.trans (ih _ T hbU' hTU hcard'' hT hcard')

/-- **Injectivity of the incidence ("zeta") transform on the `i`-th level of the Boolean lattice.**
If `x` is supported on `i`-subsets of `U` and every `k`-subset `A ⊆ U` satisfies
`Σ_{S ⊆ A, |S| = i} x_S = 0`, then `x ≡ 0` — provided `i ≤ k` and `i + k ≤ |U|`.

The two hypotheses are exactly the classical ones: `i ≤ k` so that the target layer is above the
source layer (otherwise no `k`-set contains an `i`-set at all and the transform is `0`), and
`i + k ≤ |U|`, which is what makes the induction available — after the difference trick the
remaining problem lives on `U \ {u,v}` and reads `(i−1) + (k−1) ≤ |U| − 2`.

The hypothesis `i + k ≤ |U|` cannot be dropped when `i < k`: the no-go witness of
`M3_JohnsonScheme.lean` (`stars_dependent_four_three_two`, `(n,k,i) = (4,3,2)`) violates it and
gives a non-trivial kernel vector; a numerical sweep for `n ≤ 11` confirms that for `i < k`
injectivity holds exactly on `i + k ≤ n`.  (For `i = k` the map is the identity — every `k`-set
contains itself and no other `k`-set — so injectivity there is trivial; the theorem is therefore
stated with the sufficient hypothesis `i + k ≤ |U|`, not as an `iff`.) -/
private theorem zeta_inj (i : ℕ) : ∀ (U : Finset α) (k : ℕ) (x : Finset α → ℚ),
    (∀ S, x S ≠ 0 → S ⊆ U ∧ S.card = i) →
    (∀ A, A ⊆ U → A.card = k → (∑ S ∈ U.powersetCard i, if S ⊆ A then x S else 0) = 0) →
    i ≤ k → i + k ≤ U.card → ∀ S, x S = 0 := by
  induction i with
  | zero =>
    intro U k x hsup hbase _ hn S
    by_contra hx
    obtain ⟨hSU, hSc⟩ := hsup S hx
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hSc
    obtain ⟨A, hAU, hAc⟩ := Finset.exists_subset_card_eq (n := k) (s := U) (by omega)
    have hA : x ∅ = 0 := by
      simpa using hbase A hAU hAc
    exact hx (hS0 ▸ hA)
  | succ i ih =>
    intro U k x hsup hbase hik hn
    have hU2 : 2 ≤ U.card := by omega
    have hcardU' : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (U \ {u, v}).card = U.card - 2 := by
      intro u huU v hvU huv
      have hsub : ({u, v} : Finset α) ⊆ U := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact huU
        · rw [Finset.mem_singleton] at hy; rw [hy]; exact hvU
      have hc : ({u, v} : Finset α).card = 2 := by simp [huv]
      rw [Finset.card_sdiff_of_subset hsub, hc]
    have hpair : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ T, T ⊆ U \ {u, v} → T.card = i →
        x (insert u T) = x (insert v T) := by
      intro u huU v hvU huv T hT hTc
      have huT : u ∉ T := fun h => by have := hT h; simp at this
      have hvT : v ∉ T := fun h => by have := hT h; simp at this
      have hU'U : U \ {u, v} ⊆ U := Finset.sdiff_subset
      set ζ : Finset α → ℚ :=
        fun S => if S ⊆ U \ {u, v} ∧ S.card = i then x (insert u S) - x (insert v S) else 0
        with hζ
      have hsup' : ∀ S, ζ S ≠ 0 → S ⊆ U \ {u, v} ∧ S.card = i := by
        intro S hS
        by_contra h
        exact hS (by rw [hζ]; exact ite_eq_right h)
      have hbase' : ∀ B, B ⊆ U \ {u, v} → B.card = k - 1 →
          (∑ S ∈ (U \ {u, v}).powersetCard i, if S ⊆ B then ζ S else 0) = 0 := by
        intro B hBU' hBc
        have hBU : B ⊆ U := hBU'.trans hU'U
        have huB : u ∉ B := fun h => by have := hBU' h; simp at this
        have hvB : v ∉ B := fun h => by have := hBU' h; simp at this
        have hinsU : (insert u B) ⊆ U := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact huU
          · exact hBU hy
        have hinsV : (insert v B) ⊆ U := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hvU
          · exact hBU hy
        have hcU : (insert u B).card = k := by
          rw [Finset.card_insert_of_notMem huB, hBc]; omega
        have hcV : (insert v B).card = k := by
          rw [Finset.card_insert_of_notMem hvB, hBc]; omega
        have hinj : ∀ T ∈ B.powersetCard i, ∀ T' ∈ B.powersetCard i,
            insert u T = insert u T' → T = T' := by
          intro T hT T' hT' h
          have huT : u ∉ T := fun hh => huB ((Finset.mem_powersetCard.mp hT).1 hh)
          have huT' : u ∉ T' := fun hh => huB ((Finset.mem_powersetCard.mp hT').1 hh)
          have := congrArg (fun s : Finset α => s.erase u) h
          simpa [Finset.erase_insert, huT, huT'] using this
        have hinj' : ∀ T ∈ B.powersetCard i, ∀ T' ∈ B.powersetCard i,
            insert v T = insert v T' → T = T' := by
          intro T hT T' hT' h
          have hvT : v ∉ T := fun hh => hvB ((Finset.mem_powersetCard.mp hT).1 hh)
          have hvT' : v ∉ T' := fun hh => hvB ((Finset.mem_powersetCard.mp hT').1 hh)
          have := congrArg (fun s : Finset α => s.erase v) h
          simpa [Finset.erase_insert, hvT, hvT'] using this
        have hdisjU : Disjoint (B.powersetCard (i + 1)) ((B.powersetCard i).image (insert u)) := by
          rw [Finset.disjoint_left]
          intro S hS1 hS2
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS2
          exact huB ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self u T))
        have hdisjV : Disjoint (B.powersetCard (i + 1)) ((B.powersetCard i).image (insert v)) := by
          rw [Finset.disjoint_left]
          intro S hS1 hS2
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS2
          exact hvB ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self v T))
        have hsplitU : (∑ S ∈ (insert u B).powersetCard (i + 1), x S)
            = (∑ S ∈ B.powersetCard (i + 1), x S) + ∑ S ∈ B.powersetCard i, x (insert u S) := by
          rw [Finset.powersetCard_succ_insert huB i, Finset.sum_union hdisjU,
            Finset.sum_image hinj]
        have hsplitV : (∑ S ∈ (insert v B).powersetCard (i + 1), x S)
            = (∑ S ∈ B.powersetCard (i + 1), x S) + ∑ S ∈ B.powersetCard i, x (insert v S) := by
          rw [Finset.powersetCard_succ_insert hvB i, Finset.sum_union hdisjV,
            Finset.sum_image hinj']
        have hAu : (∑ S ∈ (insert u B).powersetCard (i + 1), x S) = 0 := by
          have := hbase (insert u B) hinsU hcU
          rwa [sum_powersetCard_ite_of_subset hinsU (i + 1) x] at this
        have hAv : (∑ S ∈ (insert v B).powersetCard (i + 1), x S) = 0 := by
          have := hbase (insert v B) hinsV hcV
          rwa [sum_powersetCard_ite_of_subset hinsV (i + 1) x] at this
        have hEq : (∑ S ∈ B.powersetCard i, x (insert u S))
            = ∑ S ∈ B.powersetCard i, x (insert v S) := by linarith
        rw [sum_powersetCard_ite_of_subset hBU' i ζ]
        have hval : ∀ S ∈ B.powersetCard i, ζ S = x (insert u S) - x (insert v S) := by
          intro S hS
          have hSB : S ⊆ B := (Finset.mem_powersetCard.mp hS).1
          have hSc : S.card = i := (Finset.mem_powersetCard.mp hS).2
          rw [hζ]
          exact ite_eq_left ⟨hSB.trans hBU', hSc⟩
        rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib]
        linarith
      have hres : ζ T = 0 := ih (U \ {u, v}) (k - 1) ζ hsup' hbase' (by omega)
        (by rw [hcardU' u huU v hvU huv]; omega) T
      have hvalT : ζ T = x (insert u T) - x (insert v T) := by
        rw [hζ]
        exact ite_eq_left ⟨hT, hTc⟩
      rw [hvalT] at hres
      linarith
    intro S
    by_cases hx : x S = 0
    · exact hx
    · exfalso
      obtain ⟨hSU, hSc⟩ := hsup S hx
      have hkU : k ≤ U.card := by omega
      obtain ⟨A, hAU, hAc⟩ := Finset.exists_subset_card_eq (n := k) (s := U) hkU
      have hne : (A.powersetCard (i + 1)).Nonempty := by
        rw [Finset.powersetCard_nonempty]; omega
      obtain ⟨S₀, hS₀⟩ := hne
      have hS₀S : S₀ ⊆ A := (Finset.mem_powersetCard.mp hS₀).1
      have hS₀c : S₀.card = i + 1 := (Finset.mem_powersetCard.mp hS₀).2
      have hconst : ∀ S' ∈ A.powersetCard (i + 1), x S' = x S₀ := by
        intro S' hS'
        exact eq_of_swap hpair S' S₀ ((Finset.mem_powersetCard.mp hS').1.trans hAU)
          (hS₀S.trans hAU) (Finset.mem_powersetCard.mp hS').2 hS₀c
      have hA0 : (∑ S' ∈ A.powersetCard (i + 1), x S') = 0 := by
        have := hbase A hAU hAc
        rwa [sum_powersetCard_ite_of_subset hAU (i + 1) x] at this
      have hsum : (∑ S' ∈ A.powersetCard (i + 1), x S')
          = ((A.powersetCard (i + 1)).card : ℚ) * x S₀ := by
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (A.powersetCard (i + 1)).card = Nat.choose k (i + 1) := by
        rw [Finset.card_powersetCard, hAc]
      have hzero : x S₀ = 0 := by
        rw [hsum, hcard] at hA0
        have hpos : (Nat.choose k (i + 1) : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos hik).ne'
        exact (mul_eq_zero.mp hA0).resolve_left hpos
      have hsame : x S = x S₀ :=
        eq_of_swap hpair S S₀ hSU (hS₀S.trans hAU) hSc hS₀c
      exact hx (by rw [hsame, hzero])

/-! ## 2. Star vectors on the `k`-th layer, Wilson's Gram formula, and positivity

We now instantiate §1 on `Fin n`.  `F_i = span{u_S : |S| = i}` where `u_S` is the indicator of
the star `{A : |A| = k, S ⊆ A}`.  The Gram entry is Wilson's formula
`⟨u_S, u_T⟩ = #(star S ∩ star T) = C(n − |S∪T|, k − |S∪T|)` (zero when `|S∪T| > k`), i.e.
`GramFun`.  The Gram quadratic form is `Σ_{|A| = k} (Σ_{S ⊆ A} x_S)²`, so its kernel is exactly the
kernel of the incidence transform, which §1 shows is trivial. -/

/-- The star at `S`: all `k`-subsets of `Fin n` containing `S`. -/
private def starFamily (n k : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => S ⊆ A)

private theorem mem_starFamily {n k : ℕ} {S A : Finset (Fin n)} :
    A ∈ starFamily n k S ↔ A.card = k ∧ S ⊆ A := by
  simp [starFamily, Finset.mem_powersetCard]

/-- The star indicator vector `u_S` on the `k`-th layer. -/
private def starVec (n k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) → ℚ :=
  fun A => if A ∈ starFamily n k S then 1 else 0

private theorem starVec_apply {n k : ℕ} {S A : Finset (Fin n)} :
    starVec n k S A = if A.card = k ∧ S ⊆ A then 1 else 0 := by
  rw [starVec]
  by_cases h : A ∈ starFamily n k S
  · rw [ite_eq_left h, ite_eq_left (mem_starFamily.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (mem_starFamily.mpr hc))]

/-- Pointwise value of a linear combination of stars: at a `k`-set `A` it is the sum of the
coefficients over the `S ⊆ A`. -/
private theorem sum_starVec_apply {n k : ℕ} (X : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → ℚ) {A : Finset (Fin n)} (hA : A.card = k) :
    (∑ S ∈ X, c S • starVec n k S) A = ∑ S ∈ X, if S ⊆ A then c S else 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, starVec_apply]
  by_cases h : S ⊆ A
  · rw [ite_eq_left ⟨hA, h⟩, mul_one, ite_eq_left h]
  · rw [ite_eq_right (fun hc => h hc.2), mul_zero, ite_eq_right h]

/-- The layer inner product on the `k`-th layer (equal to a sum over `T0EKR.uniformSubsets n k`). -/
private abbrev layerInner (n k : ℕ) (f g : Finset (Fin n) → ℚ) : ℚ :=
  ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f A * g A

/-- `layerInner` is the repo's layer sum over `T0EKR.uniformSubsets`. -/
private theorem layerInner_eq_uniformSubsets (n k : ℕ) (f g : Finset (Fin n) → ℚ) :
    layerInner n k f g = ∑ A ∈ T0EKR.uniformSubsets n k, f A * g A := rfl

/-- The Gram entry of the star basis, as an explicit binomial with the honest case split
(`0` when no `k`-set can contain both `S` and `T`). -/
private def GramFun (n k : ℕ) (S T : Finset (Fin n)) : ℕ :=
  if (S ∪ T).card ≤ k then Nat.choose (n - (S ∪ T).card) (k - (S ∪ T).card) else 0

/-- **Wilson's formula** in inner-product form: `⟨u_S, u_T⟩ = C(n − |S∪T|, k − |S∪T|)`
(with the `0` convention off `|S∪T| ≤ k`). -/
private theorem layerInner_starVec_eq_GramFun (n k : ℕ) (S T : Finset (Fin n)) :
    layerInner n k (starVec n k S) (starVec n k T) = (GramFun n k S T : ℚ) := by
  rw [layerInner]
  have h1 : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      starVec n k S A * starVec n k T A = if S ∪ T ⊆ A then (1 : ℚ) else 0 := by
    intro A hA
    have hc : A.card = k := (Finset.mem_powersetCard.mp hA).2
    rw [starVec_apply, starVec_apply]
    by_cases hS : S ⊆ A <;> by_cases hT : T ⊆ A <;>
      simp [hc, hS, hT, Finset.union_subset_iff]
  rw [Finset.sum_congr rfl h1, Finset.sum_boole, GramFun]
  by_cases h : (S ∪ T).card ≤ k
  · rw [ite_eq_left h]
    exact congrArg (Nat.cast : ℕ → ℚ) (by
      rw [Finset.card_filter_powersetCard_subset (S ∪ T) (Finset.univ : Finset (Fin n)) k
        (Finset.subset_univ _) h, Finset.card_univ, Fintype.card_fin])
  · rw [ite_eq_right h]
    exact congrArg (Nat.cast : ℕ → ℚ) (by
      rw [Finset.card_eq_zero.mpr ?_]
      refine Finset.eq_empty_iff_forall_notMem.mpr fun A hA => ?_
      rw [Finset.mem_filter] at hA
      have hAk : A.card = k := (Finset.mem_powersetCard.mp hA.1).2
      exact h (hAk ▸ Finset.card_le_card hA.2))

/-- **The star Gram matrix, fully explicit.**  For coefficient functions `a, b` on the families
`X`, `Y` of index sets,
`⟨Σ_{S∈X} a_S u_S, Σ_{T∈Y} b_T u_T⟩ = Σ_{S∈X} Σ_{T∈Y} a_S b_T · C(n − |S∪T|, k − |S∪T|)`,
i.e. the Gram matrix of the star basis *is* the explicit binomial matrix `GramFun`. -/
private theorem layerInner_sum_starVec (n k : ℕ) (X Y : Finset (Finset (Fin n)))
    (a b : Finset (Fin n) → ℚ) :
    layerInner n k (∑ S ∈ X, a S • starVec n k S) (∑ T ∈ Y, b T • starVec n k T)
      = ∑ S ∈ X, ∑ T ∈ Y, a S * b T * (GramFun n k S T : ℚ) := by
  rw [layerInner]
  have hpt : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ S ∈ X, a S • starVec n k S) A * (∑ T ∈ Y, b T • starVec n k T) A
        = ∑ S ∈ X, ∑ T ∈ Y, a S * b T * (starVec n k S A * starVec n k T A) := by
    intro A _
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hfac : (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        a S * b T * (starVec n k S A * starVec n k T A))
      = a S * b T * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          starVec n k S A * starVec n k T A := by
    rw [Finset.mul_sum]
  rw [hfac, show (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        starVec n k S A * starVec n k T A) = (GramFun n k S T : ℚ) from
      layerInner_starVec_eq_GramFun n k S T]

/-- The Gram quadratic form is a sum of squares (of the pointwise values of the combination). -/
private theorem layerInner_self_eq_sum_sq (n k : ℕ) (f : Finset (Fin n) → ℚ) :
    layerInner n k f f = ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (f A) ^ 2 := by
  rw [layerInner]
  exact Finset.sum_congr rfl fun A _ => by ring

/-- **Raw form of the linear independence of the level-`i` stars.**  If `x` is supported on the
`i`-subsets and `Σ_{|S| = i} x_S u_S = 0`, then `x ≡ 0` (for `i ≤ k`, `i + k ≤ n`).
This is `zeta_inj` applied to the pointwise values of the combination. -/
private theorem starVec_sum_eq_zero_imp (n k i : ℕ) (hik : i ≤ k) (hn : i + k ≤ n)
    (x : Finset (Fin n) → ℚ) (hx : ∀ S, S.card ≠ i → x S = 0)
    (hsum : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, x S • starVec n k S) = 0) :
    ∀ S, x S = 0 := by
  refine zeta_inj i (Finset.univ : Finset (Fin n)) k x ?_ ?_ hik (by simpa using hn)
  · intro S hS
    exact ⟨Finset.subset_univ S, by
      by_contra hc
      exact hS (hx S hc)⟩
  · intro A _ hA
    have hpt := congr_fun hsum A
    simp only [Pi.zero_apply] at hpt
    rw [← sum_starVec_apply ((Finset.univ : Finset (Fin n)).powersetCard i) x hA]
    exact hpt

/-- **The level-`i` stars are linearly independent on the `k`-th layer** for `i ≤ k`, `i + k ≤ n`.
This is exactly `dim F_i = C(n,i)`. -/
private theorem starVec_linearIndependent {n k i : ℕ} (hik : i ≤ k) (hn : i + k ≤ n) :
    LinearIndependent ℚ
      (fun S : {S : Finset (Fin n) // S.card = i} => starVec n k S.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  set x : Finset (Fin n) → ℚ := fun T => if h : T.card = i then c ⟨T, h⟩ else 0 with hx
  have hxne : ∀ T, T.card ≠ i → x T = 0 := by
    intro T hT
    show (if h : T.card = i then c ⟨T, h⟩ else 0) = 0
    exact dite_eq_right hT
  have hmem : ∀ T, T ∈ (Finset.univ : Finset (Fin n)).powersetCard i ↔ T.card = i := by
    intro T
    simp [Finset.mem_powersetCard]
  have hxval : ∀ a : {T : Finset (Fin n) // T.card = i}, x a.1 = c a := by
    intro a
    show (if h : a.1.card = i then c ⟨a.1, h⟩ else 0) = c a
    rw [dite_eq_left a.2]
  have hsum : (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard i, x T • starVec n k T) = 0 := by
    rw [Finset.sum_subtype (s := (Finset.univ : Finset (Fin n)).powersetCard i)
      (p := fun T : Finset (Fin n) => T.card = i) (h := hmem) (f := fun T => x T • starVec n k T)]
    rw [show (∑ a : {T : Finset (Fin n) // T.card = i}, x a.1 • starVec n k a.1)
        = ∑ a : {T : Finset (Fin n) // T.card = i}, c a • starVec n k a.1 from
      Fintype.sum_congr _ _ fun a => by rw [hxval a]]
    exact hc
  have hzero : x S.1 = 0 := starVec_sum_eq_zero_imp n k i hik hn x hxne hsum S.1
  rw [hxval S] at hzero
  exact hzero

/-- **Positive definiteness of the star Gram matrix.**  For `i ≤ k`, `i + k ≤ n`, and `x` a
non-zero coefficient function supported on the `i`-subsets of `Fin n`,
`0 < Σ_{S,T} x_S x_T C(n − |S∪T|, k − |S∪T|)`.  This is the precise form of "`G_i` is
non-singular": the quadratic form of the explicit Gram matrix has trivial kernel. -/
private theorem starGram_posdef {n k i : ℕ} (hik : i ≤ k) (hn : i + k ≤ n)
    (x : Finset (Fin n) → ℚ) (hxne : ∀ S, S.card ≠ i → x S = 0) (hx : x ≠ 0) :
    0 < ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            x S * x T * (GramFun n k S T : ℚ) := by
  set f : Finset (Fin n) → ℚ := ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
    x S • starVec n k S with hf
  have hgram : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          x S * x T * (GramFun n k S T : ℚ)) = layerInner n k f f := by
    rw [hf]
    exact (layerInner_sum_starVec n k _ _ x x).symm
  have hone : ∃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f A ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    refine hx (funext fun S => ?_)
    by_cases hSi : S.card = i
    · refine zeta_inj i (Finset.univ : Finset (Fin n)) k x ?_ ?_ hik (by simpa using hn) S
      · intro T hT
        exact ⟨Finset.subset_univ T, by
          by_contra hc
          exact hT (hxne T hc)⟩
      · intro A _ hA
        have hAU : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩
        have := h A hAU
        rw [hf, sum_starVec_apply _ x hA] at this
        exact this
    · rw [hxne S hSi]
      rfl
  obtain ⟨A, hA, hAne⟩ := hone
  rw [hgram, layerInner_self_eq_sum_sq]
  refine Finset.sum_pos' (fun B _ => sq_nonneg _) ⟨A, hA, ?_⟩
  rw [pow_two]
  exact mul_self_pos.mpr hAne

/-- **`dim F_i = C(n,i)`.**  The span of the level-`i` stars on the `k`-th layer has dimension
`C(n,i)` for `i ≤ k`, `i + k ≤ n` — gap 1 of M3.2. -/
private theorem starSpan_finrank {n k i : ℕ} (hik : i ≤ k) (hn : i + k ≤ n) :
    Module.finrank ℚ (Submodule.span ℚ
        (Set.range (fun S : {S : Finset (Fin n) // S.card = i} => starVec n k S.1)))
      = Nat.choose n i := by
  rw [finrank_span_eq_card (starVec_linearIndependent hik hn), Fintype.card_finset_len]
  simp

/-! ## 3. Explicit positivity of the Gram entries and of the dual-Hahn eigenvalue, and the
status of the spectral route

The classical route to `dim F_i = C(n,i)` is spectral: `G_i` lies in the Bose–Mesner algebra of the
Johnson scheme `J(n,i)` and its eigenvalues are the dual-Hahn values of Lemma A.1,
`λ_j = C(k−j, k−i)·C(n−i−j, k−i)` (`0 ≤ j ≤ i`; `0` for `j > i`), all of which are **positive**
when `2k ≤ n` and `i ≤ k`.  The standard statement of the underlying fact is: *the Boolean
inclusion matrix `In(k,l)` has full row rank whenever `k ≤ l` and `k + l ≤ n`* (Godsil–Meagher,
*Erdős–Ko–Rado Theorems: Algebraic Approaches*, CUP 2016, §7.2–7.3, Eberlein polynomials and the
full-row-rank theorem; see also
<https://arxiv.org/pdf/2212.10824> for the Bose–Mesner / dual-Hahn background).
The theorems of §2 prove that statement here by an elementary zero-space argument instead, so gap 1
does not need the eigenmatrix machinery.

What the *spectral* route still needs, stated precisely (gap 2 of the audit — Lemma A.1's
`j`-level statement, not gap 1): the identification of `E_j = F_j ∩ F_{j−1}^⊥` with the
`W_{j,k}ᵀ`-image and the Godsil–Meagher expansion
`W_{i,k}ᵀ W_{j,k} = Σ_{ℓ ≤ j} C(n−i−j, n−k−ℓ)·W_{ℓ,i}ᵀ W_{ℓ,j}` (present as
`M3_JohnsonScheme_GM611.lean` on the `t0-m3-p` branch) together with `ℓ < j ⇒ W_{ℓ,j} u = 0`
for `u` in the `E_j`-image.  The arithmetic half of that route is the positivity recorded below. -/

/-- **The dual-Hahn eigenvalue of the star Gram matrix is positive** (`2k ≤ n`, `j ≤ i ≤ k`):
`C(k−j, k−i) · C(n−i−j, k−i) > 0`.  This is the explicit positivity of Lemma A.1's eigenvalue that
the spectral route consumes at level `E_j`. -/
private theorem lemma_ai_eigenvalue_pos {n k i j : ℕ} (h2k : 2 * k ≤ n) (hji : j ≤ i) (hik : i ≤ k) :
    0 < Nat.choose (k - j) (k - i) * Nat.choose (n - i - j) (k - i) := by
  refine Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- **Wilson's Gram entries are positive** once a `k`-set can contain `S ∪ T`: for `k ≤ n` and
`|S ∪ T| ≤ k`, `C(n − |S∪T|, k − |S∪T|) > 0`.  In particular every `⟨u_S, u_S⟩` is positive, so
`G_i` has a positive diagonal (a necessary sanity condition alongside the definiteness of §2). -/
private theorem gramFun_pos {n k : ℕ} (hkn : k ≤ n) {S T : Finset (Fin n)}
    (hST : (S ∪ T).card ≤ k) : 0 < GramFun n k S T := by
  rw [GramFun, ite_eq_left hST]
  exact Nat.choose_pos (by omega)

/-- `‖u_S‖² = C(n − i, k − i) > 0` for `|S| = i ≤ k ≤ n`. -/
private theorem layerInner_starVec_self_pos {n k i : ℕ} (hkn : k ≤ n) {S : Finset (Fin n)}
    (hS : S.card = i) (hik : i ≤ k) :
    0 < layerInner n k (starVec n k S) (starVec n k S) := by
  rw [layerInner_starVec_eq_GramFun]
  exact_mod_cast gramFun_pos hkn (by rw [Finset.union_self, hS]; exact hik)

/-! ## 4. The form used by M3.2

M3.2 assumes `n ≥ 2k + 2d − 3` with `d < k`, hence `2k ≤ n`; with `i ≤ k` this gives
`i + k ≤ 2k ≤ n`, so the hypothesis of §2 is automatically available there. -/

/-- `dim F_i = C(n,i)` under the M3.2 range `2k ≤ n`, `i ≤ k`. -/
private theorem starSpan_finrank_of_two_mul_le {n k i : ℕ} (hik : i ≤ k) (h2k : 2 * k ≤ n) :
    Module.finrank ℚ (Submodule.span ℚ
        (Set.range (fun S : {S : Finset (Fin n) // S.card = i} => starVec n k S.1)))
      = Nat.choose n i :=
  starSpan_finrank hik (by omega)
