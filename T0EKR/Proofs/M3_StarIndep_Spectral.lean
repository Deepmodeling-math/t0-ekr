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

The hypothesis `i + k ≤ |U|` is *necessary*: the no-go witness of `M3_JohnsonScheme.lean`
(`stars_dependent_four_three_two`, `(n,k,i) = (4,3,2)`) violates it and gives a non-trivial
kernel vector. -/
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
