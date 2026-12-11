import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# T0EKR.Proofs.M3_JohnsonScheme_GM611 — the binomial identity behind Lemma A.1

Blueprint `w7/BLUEPRINT_M32.md` §1 (Lemma A.1) and the paper (Huang–Zhang, arXiv:2407.14091v1,
Appendix A) reduce the eigenvalue of `W_{i,k}ᵀ W_{i,k}` on `E_j` to Godsil–Meagher (6.11):

```
W_{i,k}^T W_{j,k} = Σ_{ℓ=0}^{j} C(n−i−j, n−k−ℓ) · W_{ℓ,i}^T W_{ℓ,j} .
```

Entrywise, for `|S| = i`, `|R| = j`, `|S ∩ R| = m`, the left side is
`#(k-sets ⊇ S ∪ R) = C(n − (i+j−m), k − (i+j−m))` and the `ℓ`-th summand is
`C(n−i−j, n−k−ℓ) · C(m, ℓ)` (since `(W_{ℓ,i}^T W_{ℓ,j})_{S,R} = #{ℓ-subsets of S ∩ R}`).
So (6.11) is exactly the explicit binomial identity proved here:

```
C(n − (i+j−m), k − (i+j−m)) = Σ_{ℓ=0}^{j} C(n−i−j, n−k−ℓ) · C(m, ℓ)
    (2k ≤ n, j ≤ i ≤ k, m ≤ j, i+j−m ≤ k) .
```

The proof is Vandermonde (`Nat.add_choose_eq`) after noticing that
`n − k − ℓ = X − ℓ` with `X := n−k` and `A := n−i−j`, that the summand `C(m,ℓ)` vanishes for
`ℓ > m`, and that `m ≤ j` and `m ≤ X` (from `m ≤ j ≤ i ≤ k ≤ n/2`), so the truncated range
`range (j+1)` has the same sum as the full Vandermonde range `range (X+1)`.

Everything is `private`; no milestone binding is declared.
-/

namespace T0EKR.Proofs

/-- **Full-range Vandermonde, in the orientation needed below.** -/
private theorem sum_range_choose_mul_choose (A m X : ℕ) :
    (∑ ℓ ∈ Finset.range (X + 1), A.choose (X - ℓ) * m.choose ℓ) = (A + m).choose X := by
  rw [Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.choose i * m.choose j) X]
  rw [← Finset.sum_range_reflect (fun k => A.choose k * m.choose (X - k)) (X + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range_succ_iff] at hk
  have h₁ : X + 1 - 1 - k = X - k := by omega
  have h₂ : X - (X - k) = k := by omega
  rw [h₁, h₂]

/-- Truncating the range at `m + 1` is harmless because `C(m, ℓ) = 0` for `ℓ > m`. -/
private theorem sum_range_succ_of_choose_eq_zero {A m N : ℕ} (hmN : m ≤ N) :
    (∑ ℓ ∈ Finset.range (N + 1), A.choose (N - ℓ) * m.choose ℓ)
      = ∑ ℓ ∈ Finset.range (m + 1), A.choose (N - ℓ) * m.choose ℓ :=
  (Finset.sum_subset (f := fun ℓ => A.choose (N - ℓ) * m.choose ℓ)
    (show Finset.range (m + 1) ⊆ Finset.range (N + 1) from fun x hx => by
      simp only [Finset.mem_range_succ_iff] at hx ⊢
      omega)
    (fun x _ hxs => by
      simp only [Finset.mem_range_succ_iff] at hxs
      have h : m.choose x = 0 := Nat.choose_eq_zero_of_lt (n := m) (k := x) (by omega)
      rw [h, mul_zero])).symm

/-- The upper truncation at `j + 1` (`j ≥ m`) has the same effect. -/
private theorem sum_range_succ_truncate {A m j N : ℕ} (hmj : m ≤ j) :
    (∑ ℓ ∈ Finset.range (j + 1), A.choose (N - ℓ) * m.choose ℓ)
      = ∑ ℓ ∈ Finset.range (m + 1), A.choose (N - ℓ) * m.choose ℓ :=
  (Finset.sum_subset (f := fun ℓ => A.choose (N - ℓ) * m.choose ℓ)
    (show Finset.range (m + 1) ⊆ Finset.range (j + 1) from fun x hx => by
      simp only [Finset.mem_range_succ_iff] at hx ⊢
      omega)
    (fun x _ hxs => by
      simp only [Finset.mem_range_succ_iff] at hxs
      have h : m.choose x = 0 := Nat.choose_eq_zero_of_lt (n := m) (k := x) (by omega)
      rw [h, mul_zero])).symm

/-- **Godsil–Meagher (6.11), entrywise.**  For `2k ≤ n`, `j ≤ i ≤ k`, `m ≤ j` and `i+j−m ≤ k`,
`C(n − (i+j−m), k − (i+j−m)) = Σ_{ℓ=0}^{j} C(n−i−j, n−k−ℓ)·C(m, ℓ)`. -/
private theorem choose_sub_eq_sum_choose_mul_choose (n k i j m : ℕ) (hn : 2 * k ≤ n)
    (hji : j ≤ i) (hik : i ≤ k) (hmj : m ≤ j) (hkm : i + j - m ≤ k) :
    Nat.choose (n - (i + j - m)) (k - (i + j - m))
      = ∑ ℓ ∈ Finset.range (j + 1),
          Nat.choose (n - i - j) (n - k - ℓ) * Nat.choose m ℓ := by
  have hmX : m ≤ n - k := by omega
  have hA : n - (i + j - m) = n - i - j + m := by omega
  have hX : n - k ≤ n - i - j + m := by omega
  have hB : k - (i + j - m) = (n - i - j + m) - (n - k) := by omega
  have hsym : Nat.choose (n - (i + j - m)) (k - (i + j - m))
      = Nat.choose (n - i - j + m) (n - k) := by
    rw [hA]
    have hle : k - (i + j - m) ≤ n - i - j + m := by omega
    rw [← Nat.choose_symm (n := n - i - j + m) (k := k - (i + j - m)) hle]
    congr 1
    omega
  rw [hsym]
  rw [sum_range_succ_truncate (A := n - i - j) (N := n - k) hmj,
    ← sum_range_succ_of_choose_eq_zero (A := n - i - j) (N := n - k) hmX,
    sum_range_choose_mul_choose (n - i - j) m (n - k)]

/-! ## Concrete instances (falsifiability checks)

Each instance pins down both sides of the identity at explicit numbers, so that a formula typo
in the statement would make the `example` fail rather than silently pass. -/

/-- `C(12 − 2, 6 − 2) = C(8,4)·C(2,0) + C(8,3)·C(2,1) + C(8,2)·C(2,2)`, i.e. `210 = 70 + 112 + 28`. -/
private example : Nat.choose 10 4 = 70 + 112 + 28 := by decide

/-- `(n,k,i,j,m) = (12,6,2,2,2)` (both sides `210`). -/
private example : Nat.choose (12 - (2 + 2 - 2)) (6 - (2 + 2 - 2))
    = ∑ ℓ ∈ Finset.range (2 + 1), Nat.choose (12 - 2 - 2) (12 - 6 - ℓ) * Nat.choose 2 ℓ :=
  choose_sub_eq_sum_choose_mul_choose 12 6 2 2 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Boundary case `i + j - m = k` (`(n,k,i,j,m) = (20,8,5,3,3)`); here the entry is `C(18,8)`. -/
private example : Nat.choose (20 - (5 + 3 - 3)) (8 - (5 + 3 - 3))
    = ∑ ℓ ∈ Finset.range (3 + 1), Nat.choose (20 - 5 - 3) (20 - 8 - ℓ) * Nat.choose 3 ℓ :=
  choose_sub_eq_sum_choose_mul_choose 20 8 5 3 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Boundary case `j = 0` (`(n,k,i,j,m) = (14,6,4,0,0)`): `C(10,2) = C(10,2)·1`. -/
private example : Nat.choose (14 - (4 + 0 - 0)) (6 - (4 + 0 - 0))
    = ∑ ℓ ∈ Finset.range (0 + 1), Nat.choose (14 - 4 - 0) (14 - 6 - ℓ) * Nat.choose 0 ℓ :=
  choose_sub_eq_sum_choose_mul_choose 14 6 4 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end T0EKR.Proofs
