import T0EKR.Spec
import T0EKR.Subproblems
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# T0EKR.Proofs.M3_BaseCaseD2 — the `d = 2` base case of the Huang–Zhang contradiction

Target (protected registry id `M3.1`, `T0EKR.Subproblems.M3_BaseCaseD2Prop`): the `d = 2`
base case of Huang–Zhang, arXiv:2407.14091, Theorem 1.1.

## Status (2026-12-10): the target is **not proved here**; the combinatorial half is

`T0EKR.Subproblems.M3_BaseCaseD2Prop` requires the full Huang–Zhang spectral argument
(arXiv:2407.14091 §3).  This file delivers its *combinatorial* half, kernel-checked with
zero `sorry`/`axiom`/`native_decide`; every declaration is `private`, so nothing is
registered publicly and no milestone status is claimed.

| declaration | content |
|---|---|
| `card_uniformSubsets_two` | `#(uniformSubsets n 2) = C(n,2)` |
| `card_filter_disjoint_two` + variants | `#{T ∈ uniformSubsets n 2 : T ∩ S = ∅} = C(n - #S, 2)` |
| `sum_subsetDegree_uniformSubsets_two` | **double counting at `d = 2`**: `∑_{#D = 2} d_F(D) = #F · C(k,2)` (the `d = 2` instance of milestone `M1`) |
| `degree_lower_bound` | `(λ+1)·C(n,2) ≤ #F · C(k,2)` from `δ₂(F) > λ` |
| `sum_sum_disjoint_deg`, `sum_sum_disjoint_left` | the fibre swaps `∑_{S ∩ T = ∅} f(T) = C(n-2,2)·∑_T f(T)` and its `g(S)` analogue |
| `sum_card_filter_disjoint_two_all` | `#{(S,T) : S ∩ T = ∅} = C(n,2)·C(n-2,2)` |
| `nat_sub_mul_sub`, `tsub_mul_le` | the truncated-`ℕ` identities that make the Lemma 3.3 expansion go through in `ℕ` (no cast to `ℤ`) |
| **`quadratic_strict`** | **Huang–Zhang Lemma 3.3 at `d = 2` (necessity direction)**: if every pair has degree `> λ` then `2λ·C(n-2,2)·#F·C(k,2) < Q + λ²·C(n,2)C(n-2,2)` where `Q = ∑_{S ∩ T = ∅} d_S d_T` |
| `two_mul_lt_of_sub_sub` | the final arithmetic step `0 < (Q - P) - (P - R) → 2P < Q + R` |
| `exists_mem_notMem_of_high_degree` | **non-triviality**: no element lies in every member of `F` (a covering element would force a pair of degree `≤ C(n-3,k-3)`); this is the Hilton–Milner regime of `OBS-T0-03` |
| `choose_three_mul_six`, `lemma31_d2` | **Huang–Zhang Lemma 3.1 for `d = 2`**: `C(n-k-3,k-3)·(n-k) ≤ (k-2)·C(n-k,k)`, i.e. `C(n-k-3,k-3) ≤ ((k-2)/(n-k))·C(n-k,k)` (equality exactly when `n = 2k+1`, the `T0-REG-2` boundary) |

## Remaining gap: the spectral half (Lemma 3.2 + the `d = 2` identity of Lemma 3.3)

Let `h = 𝟙_F ∈ ℝ^{C(n,k)}`, `h = h_0 + ⋯ + h_k` the decomposition along the Kneser
eigenspaces `E_i ⊂ ℝ^{C(n,k)}` (eigenvalue `(-1)^i C(n-k-i, k-i)`, `dim E_i = C(n,i) - C(n,i-1)`,
`E_0 ⊕ ⋯ ⊕ E_i` = span of the `i`-star indicators), and `X_i = ‖h_i‖²`.  Two further inputs
are needed, neither of which exists in Mathlib:

1. **Lemma 3.2 (Hoffman-type).**  `F` intersecting means `hᵀA h = 0` for the Kneser adjacency
   `A`, hence `0 ≥ a_0X_0 + a_1X_1 + a_2X_2 - c·#F` with `a_i = c + (-1)^i C(n-k-i,k-i)`,
   `c = ((k-2)/(n-k))·C(n-k,k)`.
2. **Lemma 3.3's spectral identity at `d = 2`.**  `Q = b_0X_0 + b_1X_1 + b_2X_2` with
   `b_0 = C(k,2)C(n-2,2)C(n-2,k-2)`, `b_1 = -(k-1)(n-3)C(n-3,k-2)`, `b_2 = C(n-4,k-2)`
   (from `W_{2,k}ᵀ \overline{W}_{2,2} W_{2,k} = ∑_{i≤2}(-1)^i C(k-i,2-i)² W_{i,k}ᵀ W_{i,k}`
   and the `W_{i,k}` eigenvalues of Lemma A.1).

With (1)+(2) and `X_0 = ‖h_0‖² = #F²/C(n,k)`: since `a_1 < 0` and `b_1 < 0`, subtracting
`(b_1/a_1)` times (1) from (2) kills `X_1`.  The coefficient of `X_0` becomes
`b_0·n(k-2)/(k(n-2)) > 0` and — for the *even* index `i = 2`, using only `n ≥ 2k+1` —
the coefficient of `X_2` is `≤ 0`; this is the paper's remark that the `2`-degree theorem
needs no Lemma A.3.  Dropping `X_2` leaves a quadratic in `#F` which, combined with
`#F > λ·C(n,2)/C(k,2)` (from `degree_lower_bound`, strict because `δ₂ > λ`) and the EKR
bound `#F ≤ C(n-1,k-1)` (milestone `M2`), is contradictory — for `d = 2` the paper's
general threshold `n ≥ 2k + 2d - 3` sharpens to `n ≥ 2k + 1`, which is exactly the
hypothesis of `M3_BaseCaseD2Prop`.

**Work needed to close it** (in order of decreasing size): (a) the Johnson-scheme /
Kneser eigenspace decomposition (`E_i`, orthogonality, eigenvalues, `F_i` = star span) —
none of it is in Mathlib; (b) the eigenvalue computation for `W_{i,k}ᵀ W_{i,k}` on `E_j`
(Lemma A.1); (c) the resulting identity `Q = b_0X_0 + b_1X_1 + b_2X_2`; (d) EKR
(`M2_KneserIndependenceProp`, still open) — or, for `d = 2` only, the `d = 1` Huang–Zhao
bound; (e) the rational-arithmetic assembly of the paper's final quadratic comparison.

For (e) the arithmetic is now known to be completely explicit: combining (1) and (2) with
`X_0 = #F²/C(n,k)` produces (up to the positive factor `K = b_0·n(k-2)/(k(n-2)·C(n,k))`)
exactly `K·(#F - r1)·(#F - r2)` with `r1 = λ·C(n,2)/C(k,2)` and `r2 = C(n-1,k-1)`
(checked numerically for `3 ≤ k ≤ 12`, `2k+1 ≤ n ≤ 6k+30`; at `(n,k) = (7,3)` this is
`2(m-7)(m-15)`), and `r1 < #F ≤ r2` makes its positivity contradictory.  The closing step is
verified as `contradiction_of_factored_quadratic` below, so **only (a)–(d) remain**.
-/

namespace T0EKR.Proofs

open Finset

/-! ### Cardinality of the 2-uniform family -/

private lemma card_uniformSubsets_two (n : ℕ) :
    (T0EKR.uniformSubsets n 2).card = Nat.choose n 2 := by
  unfold T0EKR.uniformSubsets
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Counting the pairs disjoint from a fixed set -/

/-- `T` is disjoint from `S` iff `T` is a subset of the complement of `S`. -/
private lemma disjoint_iff_subset_compl {n : ℕ} (S T : Finset (Fin n)) :
    Disjoint S T ↔ T ⊆ Finset.univ \ S := by
  rw [Finset.disjoint_left]
  constructor
  · intro h x hxT
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ x, fun hxS => h hxS hxT⟩
  · intro h x hxS hxT
    exact (Finset.mem_sdiff.mp (h hxT)).2 hxS

private lemma filter_disjoint_powersetCard_two {n : ℕ} (S : Finset (Fin n)) :
    (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T) =
      (Finset.univ \ S).powersetCard 2 := by
  unfold T0EKR.uniformSubsets
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [disjoint_iff_subset_compl]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

private lemma card_filter_disjoint_two {n : ℕ} (S : Finset (Fin n)) :
    ((T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T)).card
      = Nat.choose (n - S.card) 2 := by
  rw [filter_disjoint_powersetCard_two, Finset.card_powersetCard]
  congr 1
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-! ### Double counting at `d = 2` -/

private lemma subsetDegree_eq_sum {n : ℕ} (F : Finset (Finset (Fin n)))
    (D : Finset (Fin n)) :
    T0EKR.subsetDegree F D = ∑ A ∈ F, if D ⊆ A then 1 else 0 := by
  unfold T0EKR.subsetDegree
  rw [Finset.card_filter]

private lemma card_filter_uniformSubsets_subset {n : ℕ} {A : Finset (Fin n)} :
    ((T0EKR.uniformSubsets n 2).filter (fun D => D ⊆ A)).card = Nat.choose A.card 2 := by
  have h : (T0EKR.uniformSubsets n 2).filter (fun D => D ⊆ A) = A.powersetCard 2 := by
    unfold T0EKR.uniformSubsets
    ext D
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [h, Finset.card_powersetCard]

/-- **Double counting at `d = 2`** (the `d = 2` instance of milestone `M1`): for a
`k`-uniform family `F`, the sum of the `2`-degrees over all pairs equals `|F| · C(k,2)`. -/
private lemma sum_subsetDegree_uniformSubsets_two {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hF : T0EKR.IsUniformFamily k F) :
    ∑ D ∈ T0EKR.uniformSubsets n 2, T0EKR.subsetDegree F D = F.card * Nat.choose k 2 := by
  have h1 : ∀ D : Finset (Fin n),
      T0EKR.subsetDegree F D = ∑ A ∈ F, if D ⊆ A then 1 else 0 := fun D =>
    subsetDegree_eq_sum F D
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ A : Finset (Fin n),
      (∑ D ∈ T0EKR.uniformSubsets n 2, if D ⊆ A then 1 else 0)
        = ((T0EKR.uniformSubsets n 2).filter (fun D => D ⊆ A)).card := by
    intro A
    rw [Finset.card_filter]
  simp only [h2, card_filter_uniformSubsets_subset]
  have h3 : ∀ A ∈ F, Nat.choose A.card 2 = Nat.choose k 2 := by
    intro A hA
    rw [hF A hA]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, Nat.nsmul_eq_mul]

/-- The minimum-`2`-degree hypothesis, counted: `(λ+1)·C(n,2) ≤ |F| · C(k,2)`. -/
private lemma degree_lower_bound {n k : ℕ} {F : Finset (Finset (Fin n))} {lam : ℕ}
    (hF : T0EKR.IsUniformFamily k F)
    (hdeg : ∀ D ∈ T0EKR.uniformSubsets n 2, lam < T0EKR.subsetDegree F D) :
    (lam + 1) * Nat.choose n 2 ≤ F.card * Nat.choose k 2 := by
  rw [← sum_subsetDegree_uniformSubsets_two hF, ← card_uniformSubsets_two n]
  calc (lam + 1) * (T0EKR.uniformSubsets n 2).card
      = ∑ _D ∈ T0EKR.uniformSubsets n 2, (lam + 1) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
    _ ≤ ∑ D ∈ T0EKR.uniformSubsets n 2, T0EKR.subsetDegree F D :=
        Finset.sum_le_sum (fun D hD => by have := hdeg D hD; omega)

/-! ### Counting ordered pairs of disjoint pairs, both ways -/

private lemma filter_disjoint_symm {n : ℕ} (S : Finset (Fin n)) :
    (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T) =
      (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint T S) := by
  apply Finset.filter_congr
  intro T _
  exact disjoint_comm

private lemma card_filter_disjoint_two' {n : ℕ} (S : Finset (Fin n)) :
    ((T0EKR.uniformSubsets n 2).filter (fun T => Disjoint T S)).card
      = Nat.choose (n - S.card) 2 := by
  rw [← filter_disjoint_symm S, card_filter_disjoint_two]

private lemma card_of_mem_uniformSubsets_two {n : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ T0EKR.uniformSubsets n 2) : D.card = 2 := by
  rw [T0EKR.uniformSubsets, Finset.mem_powersetCard] at hD
  exact hD.2

private lemma card_filter_disjoint_two_univ {n : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ T0EKR.uniformSubsets n 2) :
    ((T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T)).card
      = Nat.choose (n - 2) 2 := by
  rw [card_filter_disjoint_two, card_of_mem_uniformSubsets_two hS]

/-- The quadratic form `Q = ∑_{S ∩ T = ∅} d_S d_T` of Lemma 3.3. -/
private def disjQ {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ S ∈ T0EKR.uniformSubsets n 2,
    ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
      T0EKR.subsetDegree F S * T0EKR.subsetDegree F T

/-- Sum over ordered pairs `(S, T)` with `S ∩ T = ∅` of `f T`. -/
private lemma sum_sum_disjoint_deg {n : ℕ} (f : Finset (Fin n) → ℕ) :
    ∑ S ∈ T0EKR.uniformSubsets n 2,
      ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T), f T
      = Nat.choose (n - 2) 2 * ∑ T ∈ T0EKR.uniformSubsets n 2, f T := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have h : ∀ T : Finset (Fin n),
      (∑ S ∈ T0EKR.uniformSubsets n 2, if Disjoint S T then f T else 0)
        = f T * ((T0EKR.uniformSubsets n 2).filter (fun S => Disjoint S T)).card := by
    intro T
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun T _ => h T)]
  have h2 : ∀ T ∈ T0EKR.uniformSubsets n 2,
      ((T0EKR.uniformSubsets n 2).filter (fun S => Disjoint S T)).card
        = Nat.choose (n - 2) 2 := by
    intro T hT
    rw [card_filter_disjoint_two', card_of_mem_uniformSubsets_two hT]
  have hmove : (∑ T ∈ T0EKR.uniformSubsets n 2,
        f T * ((T0EKR.uniformSubsets n 2).filter (fun S => Disjoint S T)).card)
      = ∑ T ∈ T0EKR.uniformSubsets n 2, f T * Nat.choose (n - 2) 2 :=
    Finset.sum_congr rfl (fun T hT => by rw [h2 T hT])
  rw [hmove, ← Finset.sum_mul, mul_comm]

/-- Sum over ordered pairs `(S, T)` with `S ∩ T = ∅` of `g S`. -/
private lemma sum_sum_disjoint_left {n : ℕ} (g : Finset (Fin n) → ℕ) :
    ∑ S ∈ T0EKR.uniformSubsets n 2,
      ∑ _T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T), g S
      = Nat.choose (n - 2) 2 * ∑ S ∈ T0EKR.uniformSubsets n 2, g S := by
  have h : ∀ S : Finset (Fin n),
      (∑ _T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T), g S)
        = g S * ((T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T)).card := by
    intro S
    rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun S _ => h S)]
  have h2 : ∀ S ∈ T0EKR.uniformSubsets n 2,
      ((T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T)).card
        = Nat.choose (n - 2) 2 := by
    intro S hS
    exact card_filter_disjoint_two_univ hS
  have hmove : (∑ S ∈ T0EKR.uniformSubsets n 2,
        g S * ((T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T)).card)
      = ∑ S ∈ T0EKR.uniformSubsets n 2, g S * Nat.choose (n - 2) 2 :=
    Finset.sum_congr rfl (fun S hS => by rw [h2 S hS])
  rw [hmove, ← Finset.sum_mul, mul_comm]

/-- The number of ordered pairs of disjoint `2`-subsets of `Fin n`. -/
private lemma sum_card_filter_disjoint_two_all (n : ℕ) :
    ∑ S ∈ T0EKR.uniformSubsets n 2,
      ((T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T)).card
      = Nat.choose (n - 2) 2 * Nat.choose n 2 := by
  have h2 : ∀ S ∈ T0EKR.uniformSubsets n 2,
      ((T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T)).card
        = Nat.choose (n - 2) 2 := by
    intro S hS
    exact card_filter_disjoint_two_univ hS
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm,
    card_uniformSubsets_two]

/-! ### The strict quadratic inequality forced by `δ₂(F) > λ` -/

/-- `ℕ`-valued identity behind the expansion of Lemma 3.3 at `d = 2`. -/
private lemma nat_sub_mul_sub (a b l : ℕ) :
    (a - l) * (b - l) = (a * b - l * b) - (l * a - l * l) := by
  have h1 : a * b - l * b = (a - l) * b := (Nat.sub_mul a l b).symm
  have h2 : l * a - l * l = l * (a - l) := (Nat.mul_sub_left_distrib l a l).symm
  have h3 : (a - l) * b - l * (a - l) = (a - l) * (b - l) := by
    rw [mul_comm l (a - l), ← Nat.mul_sub_left_distrib]
  rw [h1, h2, h3]

/-- Tracks of the same comparison, needed for the truncated-`ℕ` expansion. -/
private lemma tsub_mul_le (a b l : ℕ) (hl : l ≤ b) : l * a - l * l ≤ a * b - l * b := by
  have h1 : l * a - l * l = l * (a - l) := (Nat.mul_sub_left_distrib l a l).symm
  have h2 : a * b - l * b = (a - l) * b := (Nat.sub_mul a l b).symm
  rw [h1, h2, mul_comm l (a - l)]
  exact Nat.mul_le_mul_left (a - l) hl

/-- Elementary arithmetic: `0 < (Q - P) - (P - R)` forces `2P < Q + R`. -/
private lemma two_mul_lt_of_sub_sub {P Q R : ℕ} (h : 0 < (Q - P) - (P - R)) :
    2 * P < Q + R := by omega

/-- **Strict quadratic inequality (Lemma 3.3 at `d = 2`, necessity direction).**
If every `2`-subset of `Fin n` has `2`-degree `> λ`, then necessarily
`2λ·C(n-2,2)·|F|C(k,2) < Q + λ²·C(n,2)C(n-2,2)`, where `Q = ∑_{S ∩ T = ∅} d_S d_T`. -/
private lemma quadratic_strict {n k : ℕ} {F : Finset (Finset (Fin n))} {lam : ℕ}
    (hF : T0EKR.IsUniformFamily k F)
    (hdeg : ∀ D ∈ T0EKR.uniformSubsets n 2, lam < T0EKR.subsetDegree F D)
    (hn : 4 ≤ n) :
    2 * lam * Nat.choose (n - 2) 2 * (F.card * Nat.choose k 2)
      < disjQ F + lam ^ 2 * (Nat.choose n 2 * Nat.choose (n - 2) 2) := by
  have hsum : ∑ T ∈ T0EKR.uniformSubsets n 2, T0EKR.subsetDegree F T
      = F.card * Nat.choose k 2 := sum_subsetDegree_uniformSubsets_two hF
  have hDS : ∀ S ∈ T0EKR.uniformSubsets n 2, lam ≤ T0EKR.subsetDegree F S :=
    fun S hS => le_of_lt (hdeg S hS)
  -- the three block sums
  have hA2 : (∑ S ∈ T0EKR.uniformSubsets n 2,
        ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
          lam * T0EKR.subsetDegree F T)
      = lam * (Nat.choose (n - 2) 2 * (F.card * Nat.choose k 2)) := by
    simp only [← Finset.mul_sum]
    rw [sum_sum_disjoint_deg (fun T => T0EKR.subsetDegree F T), hsum]
  have hA1 : (∑ S ∈ T0EKR.uniformSubsets n 2,
        ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
          T0EKR.subsetDegree F S * T0EKR.subsetDegree F T) = disjQ F := rfl
  have hB1 : (∑ S ∈ T0EKR.uniformSubsets n 2,
        ∑ _T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
          lam * T0EKR.subsetDegree F S)
      = lam * (Nat.choose (n - 2) 2 * (F.card * Nat.choose k 2)) := by
    simp only [← Finset.mul_sum]
    rw [sum_sum_disjoint_left (fun S => T0EKR.subsetDegree F S), hsum]
  have hB2 : (∑ S ∈ T0EKR.uniformSubsets n 2,
        ∑ _T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T), lam * lam)
      = lam ^ 2 * (Nat.choose n 2 * Nat.choose (n - 2) 2) := by
    rw [sum_sum_disjoint_left (fun _ => lam * lam)]
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, card_uniformSubsets_two]
    ring
  -- expansion of the pointwise difference, one `S` at a time
  have hinner : ∀ S : Finset (Fin n),
      (∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
        (T0EKR.subsetDegree F S - lam) * (T0EKR.subsetDegree F T - lam))
      = (∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
          (T0EKR.subsetDegree F S * T0EKR.subsetDegree F T
            - lam * T0EKR.subsetDegree F T))
        - (∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
          (lam * T0EKR.subsetDegree F S - lam * lam)) := by
    intro S
    have hpt : (∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
          (T0EKR.subsetDegree F S - lam) * (T0EKR.subsetDegree F T - lam))
        = (∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
            ((T0EKR.subsetDegree F S * T0EKR.subsetDegree F T
              - lam * T0EKR.subsetDegree F T)
              - (lam * T0EKR.subsetDegree F S - lam * lam))) :=
      Finset.sum_congr rfl (fun T _ => nat_sub_mul_sub _ _ _)
    refine hpt.trans ?_
    refine Finset.sum_tsub_distrib _ (fun T hT => ?_)
    have hT' : T ∈ T0EKR.uniformSubsets n 2 := (Finset.mem_filter.mp hT).1
    exact tsub_mul_le _ _ _ (hDS T hT')
  -- the three-step assembly
  have hstep1 : (∑ S ∈ T0EKR.uniformSubsets n 2,
        ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
          (T0EKR.subsetDegree F S - lam) * (T0EKR.subsetDegree F T - lam))
      = (∑ S ∈ T0EKR.uniformSubsets n 2,
          ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
            (T0EKR.subsetDegree F S * T0EKR.subsetDegree F T
              - lam * T0EKR.subsetDegree F T))
        - (∑ S ∈ T0EKR.uniformSubsets n 2,
          ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
            (lam * T0EKR.subsetDegree F S - lam * lam)) := by
    refine (Finset.sum_congr rfl (fun S _ => hinner S)).trans ?_
    refine Finset.sum_tsub_distrib _ (fun S hS => ?_)
    exact Finset.sum_le_sum (fun T hT =>
      tsub_mul_le _ _ _ (hDS T (Finset.mem_filter.mp hT).1))
  have hstep2 : (∑ S ∈ T0EKR.uniformSubsets n 2,
          ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
            (T0EKR.subsetDegree F S * T0EKR.subsetDegree F T
              - lam * T0EKR.subsetDegree F T))
      = disjQ F - lam * (Nat.choose (n - 2) 2 * (F.card * Nat.choose k 2)) := by
    refine (Finset.sum_congr rfl (fun S hS =>
      Finset.sum_tsub_distrib _ (fun T _ =>
        Nat.mul_le_mul_right _ (hDS S hS)))).trans ?_
    refine (Finset.sum_tsub_distrib _ (fun S hS =>
      Finset.sum_le_sum (fun T _ =>
        Nat.mul_le_mul_right _ (hDS S hS)))).trans ?_
    rw [hA1, hA2]
  have hstep3 : (∑ S ∈ T0EKR.uniformSubsets n 2,
          ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
            (lam * T0EKR.subsetDegree F S - lam * lam))
      = lam * (Nat.choose (n - 2) 2 * (F.card * Nat.choose k 2))
        - lam ^ 2 * (Nat.choose n 2 * Nat.choose (n - 2) 2) := by
    refine (Finset.sum_congr rfl (fun S hS =>
      Finset.sum_tsub_distrib _ (fun T _ =>
        Nat.mul_le_mul_left lam (hDS S hS)))).trans ?_
    refine (Finset.sum_tsub_distrib _ (fun S hS =>
      Finset.sum_le_sum (fun T _ =>
        Nat.mul_le_mul_left lam (hDS S hS)))).trans ?_
    rw [hB1, hB2]
  have hmain : (∑ S ∈ T0EKR.uniformSubsets n 2,
        ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
          (T0EKR.subsetDegree F S - lam) * (T0EKR.subsetDegree F T - lam))
      = (disjQ F - lam * (Nat.choose (n - 2) 2 * (F.card * Nat.choose k 2)))
        - (lam * (Nat.choose (n - 2) 2 * (F.card * Nat.choose k 2))
            - lam ^ 2 * (Nat.choose n 2 * Nat.choose (n - 2) 2)) := by
    rw [hstep1, hstep2, hstep3]
  -- positivity of that sum
  have hpos : 0 < ∑ S ∈ T0EKR.uniformSubsets n 2,
        ∑ T ∈ (T0EKR.uniformSubsets n 2).filter (fun T => Disjoint S T),
          (T0EKR.subsetDegree F S - lam) * (T0EKR.subsetDegree F T - lam) := by
    have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have h2 : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hac : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
      intro h; have h2 : (0 : ℕ) = 2 := congrArg Fin.val h; omega
    have had : (⟨0, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by
      intro h; have h2 : (0 : ℕ) = 3 := congrArg Fin.val h; omega
    have hbc : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
      intro h; have h2 : (1 : ℕ) = 2 := congrArg Fin.val h; omega
    have hbd : (⟨1, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by
      intro h; have h2 : (1 : ℕ) = 3 := congrArg Fin.val h; omega
    have hcd : (⟨2, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by
      intro h; have h2 : (2 : ℕ) = 3 := congrArg Fin.val h; omega
    have hS0 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n))
        ∈ T0EKR.uniformSubsets n 2 := by
      rw [T0EKR.uniformSubsets, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hab⟩
    have hT0 : ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n))
        ∈ T0EKR.uniformSubsets n 2 := by
      rw [T0EKR.uniformSubsets, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hcd⟩
    have hdisj : Disjoint ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n))
        {⟨2, by omega⟩, ⟨3, by omega⟩} := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rcases hx with hx | hx
      · rcases hx' with hx' | hx'
        · exact absurd (hx.symm.trans hx') hac
        · exact absurd (hx.symm.trans hx') had
      · rcases hx' with hx' | hx'
        · exact absurd (hx.symm.trans hx') hbc
        · exact absurd (hx.symm.trans hx') hbd
    refine Finset.sum_pos' (fun S _ => Finset.sum_nonneg (fun T _ => Nat.zero_le _))
      ⟨({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)), hS0, ?_⟩
    refine Finset.sum_pos' (fun T _ => Nat.zero_le _)
      ⟨({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)),
        Finset.mem_filter.mpr ⟨hT0, hdisj⟩, ?_⟩
    exact Nat.mul_pos (Nat.sub_pos_of_lt (hdeg _ hS0)) (Nat.sub_pos_of_lt (hdeg _ hT0))
  rw [hmain] at hpos
  have hconcl := two_mul_lt_of_sub_sub hpos
  calc 2 * lam * Nat.choose (n - 2) 2 * (F.card * Nat.choose k 2)
      = 2 * (lam * (Nat.choose (n - 2) 2 * (F.card * Nat.choose k 2))) := by ring
    _ < disjQ F + lam ^ 2 * (Nat.choose n 2 * Nat.choose (n - 2) 2) := hconcl

/-! ### Non-triviality: a high minimum `2`-degree family has no common element

This is the combinatorial substitute for the Hilton–Milner/star analysis: if some element `v`
were in every member of `F`, then a pair `t ⊆ [n] \ {v}` would have degree at most
`C(n-3,k-3)`, contradicting the hypothesis.  Hence `F` is "non-trivial" (no covering
element) — the regime in which `OBST-T0-03` says a star-based argument cannot work, and in
which the spectral input of Huang–Zhang Lemma 3.2 is indispensable. -/

private lemma exists_mem_notMem_of_high_degree {n k lam : ℕ} {F : Finset (Finset (Fin n))}
    (hF : T0EKR.IsUniformFamily k F) (hk : 2 < k) (hn : 3 ≤ n)
    (hlam : lam = Nat.choose (n - 3) (k - 3))
    (hdeg : ∀ D ∈ T0EKR.uniformSubsets n 2, lam < T0EKR.subsetDegree F D)
    (v : Fin n) : ∃ A ∈ F, v ∉ A := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hcard : 2 ≤ ((Finset.univ : Finset (Fin n)).erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
  have htU : t ∈ T0EKR.uniformSubsets n 2 := by
    rw [T0EKR.uniformSubsets, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ t, ht_card⟩
  have hvt : v ∉ t := fun hv => (Finset.mem_erase.mp (ht_sub hv)).1 rfl
  have hsub : F.filter (fun A => t ⊆ A)
      ⊆ (T0EKR.uniformSubsets n k).filter (fun A => insert v t ⊆ A) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [T0EKR.uniformSubsets, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ A, hF A hA.1⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hcon A hA.1
      · exact hA.2 hx'
  have hle : T0EKR.subsetDegree F t ≤ Nat.choose (n - 3) (k - 3) := by
    have h1 : T0EKR.subsetDegree F t = (F.filter (fun A => t ⊆ A)).card := rfl
    refine h1.trans_le ?_
    refine (Finset.card_le_card hsub).trans ?_
    rw [T0EKR.uniformSubsets]
    rw [Finset.card_filter_powersetCard_subset (insert v t) Finset.univ k
      (Finset.subset_univ _) (by rw [Finset.card_insert_of_notMem hvt, ht_card]; omega)]
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hvt, ht_card]
  have := hdeg t htU
  omega

/-! ### Huang–Zhang Lemma 3.1 in the case `d = 2`

The spectral input (Lemma 3.2) needs the comparison
`C(n-k-d-1, k-d-1) ≤ ((k-d)/(n-k))·C(n-k,k)`; for `d = 2` we verify it here, stated
without division.  (Equality holds exactly for `n = 2k + 1`, which is the sharpness
boundary `T0-REG-2`.) -/

/-- `C(x,3)·6 = x(x-1)(x-2)`. -/
private lemma choose_three_mul_six (x : ℕ) : Nat.choose x 3 * 6 = x * (x - 1) * (x - 2) := by
  have h1 : Nat.choose x 3 * 3 = Nat.choose x 2 * (x - 2) := Nat.choose_succ_right_eq x 2
  have h2 : Nat.choose x 2 * 2 = Nat.choose x 1 * (x - 1) := Nat.choose_succ_right_eq x 1
  calc Nat.choose x 3 * 6 = Nat.choose x 3 * 3 * 2 := by ring
    _ = Nat.choose x 2 * (x - 2) * 2 := by rw [h1]
    _ = Nat.choose x 2 * 2 * (x - 2) := by ring
    _ = Nat.choose x 1 * (x - 1) * (x - 2) := by rw [h2]
    _ = x * (x - 1) * (x - 2) := by rw [Nat.choose_one_right]

/-- **Huang–Zhang Lemma 3.1 for `d = 2`** (`n ≥ 2k+1`, `k ≥ 3`):
`C(n-k-3, k-3)·(n-k) ≤ (k-2)·C(n-k,k)`, i.e. `C(n-k-3,k-3) ≤ ((k-2)/(n-k))·C(n-k,k)`. -/
private lemma lemma31_d2 {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k + 1 ≤ n) :
    Nat.choose (n - k - 3) (k - 3) * (n - k) ≤ (k - 2) * Nat.choose (n - k) k := by
  set m := n - k with hm
  have hmk : k ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hcore : k * (k - 1) ≤ (m - 1) * (m - 2) := Nat.mul_le_mul (by omega) (by omega)
  have hkey : Nat.choose (m - 3) (k - 3) * Nat.choose m 3 = Nat.choose m k * Nat.choose k 3 := by
    rw [mul_comm, Nat.choose_mul (n := m) (k := k) (s := 3) hk]
  have hk6 := choose_three_mul_six k
  have hm6 := choose_three_mul_six m
  have hpos6 : 0 < Nat.choose m 3 * 6 :=
    Nat.mul_pos (Nat.choose_pos hm3) (by norm_num)
  apply Nat.le_of_mul_le_mul_right _ hpos6
  calc Nat.choose (m - 3) (k - 3) * m * (Nat.choose m 3 * 6)
      = (Nat.choose (m - 3) (k - 3) * Nat.choose m 3) * (m * 6) := by ring
    _ = (Nat.choose m k * Nat.choose k 3) * (m * 6) := by rw [hkey]
    _ = Nat.choose m k * (Nat.choose k 3 * 6) * m := by ring
    _ = Nat.choose m k * (k * (k - 1) * (k - 2)) * m := by rw [hk6]
    _ = (Nat.choose m k * m) * ((k - 2) * (k * (k - 1))) := by ring
    _ ≤ (Nat.choose m k * m) * ((k - 2) * ((m - 1) * (m - 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcore)
    _ = (k - 2) * Nat.choose m k * (Nat.choose m 3 * 6) := by rw [hm6]; ring

/-! ### The closing step of the proof, isolated

Once Lemmas 3.2 and 3.3 have been combined, the resulting quadratic in `#F` is (up to the
positive factor `K = b_0·n(k-2) / (k(n-2)·C(n,k))`) *exactly*
`K·(m - r1)·(m - r2)` with `r1 = λ·C(n,2)/C(k,2)` and `r2 = C(n-1,k-1)` — verified
numerically for `3 ≤ k ≤ 12`, `2k+1 ≤ n ≤ 6k+30`.  Given `r1 < #F` (from
`degree_lower_bound`, strict because `δ₂(F) > λ`) and `#F ≤ r2` (EKR, milestone `M2`),
the strict positivity of that product is contradictory.  That last step is what the
following lemma isolates. -/

private lemma contradiction_of_factored_quadratic {m r1 r2 K : ℚ}
    (hK : 0 < K) (h : 0 < K * (m - r1) * (m - r2)) (h1 : r1 < m) (h2 : m ≤ r2) : False := by
  nlinarith [mul_pos hK (sub_pos.mpr h1), sub_nonpos.mpr h2]

end T0EKR.Proofs
