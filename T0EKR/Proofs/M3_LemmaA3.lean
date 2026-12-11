import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import T0EKR.Spec

/-!
# `T0EKR.Proofs.M3_LemmaA3` — Huang–Zhang Lemma A.3 (claim 2), complete arithmetic

This file formalizes **Lemma A.3** of Huang–Zhang, *On a `d`-degree Erdős–Ko–Rado Theorem*
(arXiv:2407.14091v1, Appendix A), the technical inequality that is the *only* place in the proof
of Theorem 1.1 where the hypothesis `n ≥ 2k + 2d - 3` (rather than `2k + 1`) is really used.

Statement (`k > d ≥ i ≥ 3`, `n ≥ 2k + 2d - 3`), with `(x)_t = x(x-1)⋯(x-t+1)` the falling
factorial (`Nat.descFactorial`):

```
S_i(n) = (k-1)_{i-1} / (n-k-1)_{i-1},
T_i(n) = [(d-1)_{i-1}]² (n-k-1)_{i-1} / ([(n-d-1)_{i-1}]² (k-1)_{i-1}),
k·S_i(n) - d·T_i(n) ≤ k - d.
```

The paper's proof structure (formalized here):

1. **Monotonicity in `n`.**  Writing ratios as `S_i(n+1)/S_i(n) = (n-k-i+1)/(n-k)` and
   `T_i(n+1)/T_i(n) = ((n-k)/(n-k-i+1))·((n-d-i+1)/(n-d))²`, the inequality
   `T_i(n+1)/T_i(n) ≥ S_i(n+1)/S_i(n)` is equivalent (after clearing denominators) to
   `(n-k-1)_m (n-d)_m ≤ (n-k)_m (n-d-1)_m` with `m = i-1`, whose true content is `(k-d)(i-1) ≥ 0`.
   Hence `n ↦ k·S_i(n) - d·T_i(n)` is non-increasing and `n₀ = 2k+2d-3` is the base case.
2. **Reduction to `i = 3` on the base case.**  At `n₀` the value `k·S_i - d·T_i` is non-increasing
   in `i`, so it suffices to check `i = 3`.
3. **`i = 3`.**  The paper's chain of elementary identities/inequalities plus the terminal cubic
   `(4d-12)k³ + (4d²-30d+66)k² - (2d³+3d²-53d+114)k + (6d³-15d²-15d+60) ≥ 0`.

Everything in this file is `private`: no milestone binding is claimed and nothing is exported.
-/

namespace T0EKR.Proofs

/-! ## 0. Factorial helper -/

/-- Factor the *first* factor out of a descending factorial:
`n.descFactorial (k+1) = n * (n-1).descFactorial k`. -/
private theorem df_succ_head (n k : ℕ) :
    n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
  cases n with
  | zero => rw [Nat.zero_descFactorial_succ]; simp
  | succ n => rw [Nat.succ_descFactorial_succ]; simp

/-! ## 1. The quantities `S_i`, `T_i` and the target -/

/-- `S_i(n) = (k-1)_{i-1} / (n-k-1)_{i-1}` (does not depend on `d`). -/
private def hzS (k i n : ℕ) : ℚ :=
  (((k - 1).descFactorial (i - 1) : ℕ) : ℚ) / (((n - k - 1).descFactorial (i - 1) : ℕ) : ℚ)

/-- `T_i(n) = [(d-1)_{i-1}]² (n-k-1)_{i-1} / ([(n-d-1)_{i-1}]² (k-1)_{i-1})`. -/
private def hzT (k d i n : ℕ) : ℚ :=
  ((((d - 1).descFactorial (i - 1) : ℕ) : ℚ) ^ 2
      * (((n - k - 1).descFactorial (i - 1) : ℕ) : ℚ))
    / ((((n - d - 1).descFactorial (i - 1) : ℕ) : ℚ) ^ 2
      * (((k - 1).descFactorial (i - 1) : ℕ) : ℚ))

/-- `k·S_i(n) - d·T_i(n)`. -/
private def hzf (k d i n : ℕ) : ℚ :=
  (k : ℚ) * hzS k i n - (d : ℚ) * hzT k d i n

/-! ## 2. Step ①: monotonicity in `n`

The clean content of the ratio comparison is `(k-d)(i-1) ≥ 0`, i.e. the pointwise product
inequality `(n-k-1)_m (n-d)_m ≤ (n-k)_m (n-d-1)_m` (`m = i-1`). -/

/-- Pointwise (term-by-term over the falling factorials) comparison of ratios:
`(n-k-1)_m · (n-d)_m ≤ (n-k)_m · (n-d-1)_m` for `d < k`.

Each factor satisfies `(n-k-1-j)(n-d-j) ≤ (n-k-j)(n-d-1-j)`, because with
`x = n-k-1-j ≤ y = n-d-1-j` one has `x(y+1) ≤ (x+1)y`. -/
private theorem hz_A3_ratio_core {k d n m : ℕ} (hdk : d < k) (hm : m ≤ n - k - 1) :
    (n - k - 1).descFactorial m * (n - d).descFactorial m
      ≤ (n - k).descFactorial m * (n - d - 1).descFactorial m := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun j hj => ?_)
  have hj' : j < m := Finset.mem_range.1 hj
  have h1 : n - k - j = (n - k - 1 - j) + 1 := by omega
  have h2 : n - d - j = (n - d - 1 - j) + 1 := by omega
  have hxy : n - k - 1 - j ≤ n - d - 1 - j := by omega
  rw [h1, h2]
  nlinarith [hxy]

/-- Positivity of the four cast falling factorials appearing below. -/
private theorem hz_cast_pos {a b : ℕ} (h : b ≤ a) :
    (0 : ℚ) < ((a.descFactorial b : ℕ) : ℚ) := by
  have h' : 0 < a.descFactorial b := Nat.descFactorial_pos.mpr h
  exact_mod_cast h'

/-- The ratio comparison `T_i(n+1)/T_i(n) ≥ S_i(n+1)/S_i(n)`, in the division-free
cross-multiplied form `T_i(n)·S_i(n+1) ≤ S_i(n)·T_i(n+1)`. -/
private theorem hz_A3_ratio {k d i n : ℕ} (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    hzT k d i n * hzS k i (n + 1) ≤ hzS k i n * hzT k d i (n + 1) := by
  have hmb : i - 1 ≤ n - k - 1 := by omega
  have hcore : (n - k - 1).descFactorial (i - 1) * (n - d).descFactorial (i - 1)
      ≤ (n - k).descFactorial (i - 1) * (n - d - 1).descFactorial (i - 1) :=
    hz_A3_ratio_core hdk hmb
  have hsq : ((((n - k - 1).descFactorial (i - 1) : ℕ) : ℚ)
        * (((n - d).descFactorial (i - 1) : ℕ) : ℚ)) ^ 2
      ≤ ((((n - k).descFactorial (i - 1) : ℕ) : ℚ)
        * (((n - d - 1).descFactorial (i - 1) : ℕ) : ℚ)) ^ 2 := by
    have h := Nat.pow_le_pow_left hcore 2
    exact_mod_cast h
  have hA0 : (((k - 1).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos (by omega : i - 1 ≤ k - 1))
  have hB0 : (((n - k - 1).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos hmb)
  have hB'0 : (((n - k).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos (by omega : i - 1 ≤ n - k))
  have hC0 : (((d - 1).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos (by omega : i - 1 ≤ d - 1))
  have hE0 : (((n - d - 1).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos (by omega : i - 1 ≤ n - d - 1))
  have hE'0 : (((n - d).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos (by omega : i - 1 ≤ n - d))
  simp only [hzS, hzT, show (n + 1) - k - 1 = n - k by omega,
    show (n + 1) - d - 1 = n - d by omega]
  field_simp
  nlinarith [hsq]

/-- `S_i(n+1) ≤ S_i(n)` (falling-factorial denominators increase with `n`). -/
private theorem hz_A3_S_le {k d i n : ℕ} (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    hzS k i (n + 1) ≤ hzS k i n := by
  have hmb : i - 1 ≤ n - k - 1 := by omega
  have hApos := hz_cast_pos (by omega : i - 1 ≤ k - 1)
  have hBle : (((n - k - 1).descFactorial (i - 1) : ℕ) : ℚ)
      ≤ (((n - k).descFactorial (i - 1) : ℕ) : ℚ) := by
    have h : (n - k - 1).descFactorial (i - 1) ≤ (n - k).descFactorial (i - 1) :=
      Nat.descFactorial_le (i - 1) (by omega)
    exact_mod_cast h
  have hBpos := hz_cast_pos hmb
  have hB'pos := hz_cast_pos (by omega : i - 1 ≤ n - k)
  simp only [hzS, show (n + 1) - k - 1 = n - k by omega]
  rw [le_div_iff₀ hBpos, div_mul_eq_mul_div, div_le_iff₀ hB'pos]
  exact mul_le_mul_of_nonneg_left hBle hApos.le

/-- `T_i(n) ≤ S_i(n)`; consequently `k·S_i(n) - d·T_i(n) ≥ 0`. -/
private theorem hz_A3_T_le_S {k d i n : ℕ} (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    hzT k d i n ≤ hzS k i n := by
  have hcore : (d - 1).descFactorial (i - 1) * (n - k - 1).descFactorial (i - 1)
      ≤ (k - 1).descFactorial (i - 1) * (n - d - 1).descFactorial (i - 1) :=
    Nat.mul_le_mul (Nat.descFactorial_le (i - 1) (by omega))
      (Nat.descFactorial_le (i - 1) (by omega))
  have hsq : ((((d - 1).descFactorial (i - 1) : ℕ) : ℚ)
        * (((n - k - 1).descFactorial (i - 1) : ℕ) : ℚ)) ^ 2
      ≤ ((((k - 1).descFactorial (i - 1) : ℕ) : ℚ)
        * (((n - d - 1).descFactorial (i - 1) : ℕ) : ℚ)) ^ 2 := by
    have h := Nat.pow_le_pow_left hcore 2
    exact_mod_cast h
  have hA0 : (((k - 1).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos (by omega : i - 1 ≤ k - 1))
  have hB0 : (((n - k - 1).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos (by omega : i - 1 ≤ n - k - 1))
  have hC0 : (((d - 1).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos (by omega : i - 1 ≤ d - 1))
  have hE0 : (((n - d - 1).descFactorial (i - 1) : ℕ) : ℚ) ≠ 0 :=
    ne_of_gt (hz_cast_pos (by omega : i - 1 ≤ n - d - 1))
  simp only [hzS, hzT]
  field_simp
  nlinarith [hsq]

/-- **Step ①**: `n ↦ k·S_i(n) - d·T_i(n)` is non-increasing. -/
private theorem hz_A3_step {k d i n : ℕ} (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    hzf k d i (n + 1) ≤ hzf k d i n := by
  have hratio := hz_A3_ratio hi hid hdk hn
  have hSle := hz_A3_S_le hi hid hdk hn
  have hTS := hz_A3_T_le_S hi hid hdk hn
  have hSpos : 0 < hzS k i n := by
    simp only [hzS]
    exact div_pos (hz_cast_pos (by omega : i - 1 ≤ k - 1))
      (hz_cast_pos (by omega : i - 1 ≤ n - k - 1))
  have hfnonneg : 0 ≤ hzf k d i n := by
    have hdnn : (0 : ℚ) ≤ (d : ℚ) := by positivity
    have h := mul_le_mul_of_nonneg_left hTS hdnn
    have hkd : ((d : ℚ) ≤ (k : ℚ)) := by exact_mod_cast (le_of_lt hdk)
    simp only [hzf]
    nlinarith [h, hSpos]
  have h1 : hzf k d i (n + 1) * hzS k i n ≤ hzf k d i n * hzS k i n := by
    have h2 : hzf k d i (n + 1) * hzS k i n ≤ hzf k d i n * hzS k i (n + 1) := by
      simp only [hzf]
      nlinarith [hratio, show (0 : ℚ) ≤ (d : ℚ) by positivity]
    have h3 : hzf k d i n * hzS k i (n + 1) ≤ hzf k d i n * hzS k i n :=
      mul_le_mul_of_nonneg_left hSle hfnonneg
    linarith
  exact le_of_mul_le_mul_right h1 hSpos

/-! ## 3. Step ③: the base case at `i = 3`

At `n₀ = 2k+2d-3` the paper's reduction is
```
d(α₃-β₃)(1+β₃/α₃) ≤ (k-d)(1-α₃)
```
with `α₃ = (k-1)(k-2)/((k+2d-4)(k+2d-5))`, `β₃ = (d-1)(d-2)/((2k+d-4)(2k+d-5))`; bounding
`1+β₃/α₃ ≤ (2k-4)/(k-1)` and using the two elementary identities
`(k-1)(k-2)(n-d-1)(n-d-2) - (d-1)(d-2)(n-k-1)(n-k-2) = (k-d)(n-3)((k+d-3)n-2dk+4)`
and `(n-k-1)(n-k-2) - (k-1)(k-2) = (n-3)(n-2k)`, it becomes
```
d(2k-4)((k+d-3)n-2dk+4) ≤ (n-2k)(k-1)(n-d-1)(n-d-2)   at n = 2k+2d-3,
```
which is the terminal cubic of Lemma A.3. -/

private theorem df_two (n : ℕ) : n.descFactorial 2 = n * (n - 1) := by
  cases n with
  | zero => rw [Nat.zero_descFactorial_succ]
  | succ m => rw [Nat.succ_descFactorial_succ, Nat.descFactorial_one]; simp

/-- The terminal polynomial inequality of Lemma A.3, over `ℚ`. -/
private theorem hz_A3_poly {k d : ℚ} (hd : 3 ≤ d) (hk : d + 1 ≤ k) :
    0 ≤ (4 * d - 12) * k ^ 3 + (4 * d ^ 2 - 30 * d + 66) * k ^ 2
        - (2 * d ^ 3 + 3 * d ^ 2 - 53 * d + 114) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
  have hfacA : 6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60
      = (d - 3) * (6 * d ^ 2 - 15 * d + 24) + 12 := by ring
  have hfacB : 6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60
      = (d - 3) * (6 * d ^ 2 + 3 * d - 6) + 42 := by ring
  have hsq1 : (0 : ℚ) ≤ 6 * d ^ 2 - 15 * d + 24 := by nlinarith [sq_nonneg (12 * d - 15)]
  have hsq2 : (0 : ℚ) ≤ 6 * d ^ 2 + 3 * d - 6 := by nlinarith [sq_nonneg (6 * d + 1), hd]
  have hA : (0 : ℚ) ≤ 6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60 := by
    rw [hfacA]
    have := mul_nonneg (show (0 : ℚ) ≤ d - 3 by linarith) hsq1
    linarith
  have hB : (0 : ℚ) ≤ 6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60 := by
    rw [hfacB]
    have := mul_nonneg (show (0 : ℚ) ≤ d - 3 by linarith) hsq2
    linarith
  have h1 : (0 : ℚ) ≤ 4 * d - 12 := by linarith
  have h2 : (0 : ℚ) ≤ 4 * d ^ 2 - 30 * d + 66 := by nlinarith [sq_nonneg (8 * d - 30)]
  have hk0 : (0 : ℚ) ≤ k := by linarith
  have hmul1 : (d + 1) * k ^ 2 ≤ k ^ 3 := by
    have : (0 : ℚ) ≤ k ^ 2 * (k - (d + 1)) := mul_nonneg (sq_nonneg k) (by linarith)
    nlinarith [this]
  have hmul2 : (d + 1) * k ≤ k ^ 2 := by
    have : (0 : ℚ) ≤ k * (k - (d + 1)) := mul_nonneg hk0 (by linarith)
    nlinarith [this]
  have hstep1 : (4 * d - 12) * ((d + 1) * k ^ 2) ≤ (4 * d - 12) * k ^ 3 :=
    mul_le_mul_of_nonneg_left hmul1 h1
  have hstep2 : (4 * d ^ 2 - 30 * d + 66) * ((d + 1) * k) ≤ (4 * d ^ 2 - 30 * d + 66) * k ^ 2 :=
    mul_le_mul_of_nonneg_left hmul2 h2
  have hstep3 : (4 * d - 12) * ((d + 1) * ((d + 1) * k)) ≤ (4 * d - 12) * ((d + 1) * k ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul2 (by linarith : (0 : ℚ) ≤ d + 1)) h1
  have hred : (4 * d - 12) * k ^ 3 + (4 * d ^ 2 - 30 * d + 66) * k ^ 2
        - (2 * d ^ 3 + 3 * d ^ 2 - 53 * d + 114) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60)
      ≥ (6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
    nlinarith [hstep1, hstep2, hstep3]
  have : (0 : ℚ) ≤ (6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
    have := mul_nonneg hA hk0
    linarith
  linarith

/-- Evaluate `k·S₃ - d·T₃` at `n = 2k+2d-3` in closed form. -/
private theorem hz_A3_eval3 (k d : ℕ) :
    hzf k d 3 (2 * k + 2 * d - 3)
      = (k : ℚ) * ((((k - 1) * (k - 2) : ℕ) : ℚ) / (((k + 2 * d - 4) * (k + 2 * d - 5) : ℕ) : ℚ))
        - (d : ℚ) * ((((((d - 1) * (d - 2) : ℕ) : ℚ)) ^ 2
              * (((k + 2 * d - 4) * (k + 2 * d - 5) : ℕ) : ℚ))
            / (((((2 * k + d - 4) * (2 * k + d - 5) : ℕ) : ℚ)) ^ 2
              * (((k - 1) * (k - 2) : ℕ) : ℚ))) := by
  have hA : ((k - 1).descFactorial 2) = (k - 1) * (k - 2) := df_two (k - 1)
  have hB : (((2 * k + 2 * d - 3) - k - 1).descFactorial 2) = (k + 2 * d - 4) * (k + 2 * d - 5) := by
    rw [df_two, show (2 * k + 2 * d - 3) - k - 1 = k + 2 * d - 4 by omega,
      show (k + 2 * d - 4) - 1 = k + 2 * d - 5 by omega]
  have hC : ((d - 1).descFactorial 2) = (d - 1) * (d - 2) := df_two (d - 1)
  have hE : (((2 * k + 2 * d - 3) - d - 1).descFactorial 2) = (2 * k + d - 4) * (2 * k + d - 5) := by
    rw [df_two, show (2 * k + 2 * d - 3) - d - 1 = 2 * k + d - 4 by omega,
      show (2 * k + d - 4) - 1 = 2 * k + d - 5 by omega]
  simp only [hzf, hzS, hzT, Nat.reduceSub, hA, hB, hC, hE]

/-- The terminal reduction of Lemma A.3 at `i = 3`: the cubic being non-negative is exactly the
inequality `d(2k-4)((k+d-3)n-2dk+4) ≤ (n-2k)(k-1)(n-d-1)(n-d-2)` at `n = 2k+2d-3`. -/
private theorem hz_A3_i3_reduced {k d : ℚ} (hd : 3 ≤ d) (hk : d + 1 ≤ k) :
    d * (2 * k - 4) * ((k + d - 3) * (2 * k + 2 * d - 3) - 2 * d * k + 4)
      ≤ (2 * d - 3) * (k - 1) * (2 * k + d - 4) * (2 * k + d - 5) := by
  have hpoly := hz_A3_poly hd hk
  have hid : (2 * d - 3) * (k - 1) * (2 * k + d - 4) * (2 * k + d - 5)
        - d * (2 * k - 4) * ((k + d - 3) * (2 * k + 2 * d - 3) - 2 * d * k + 4)
      = (4 * d - 12) * k ^ 3 + (4 * d ^ 2 - 30 * d + 66) * k ^ 2
        - (2 * d ^ 3 + 3 * d ^ 2 - 53 * d + 114) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
    ring
  linarith [hpoly, hid]

/-! ## 4. Step ② (engine): a general monotonicity principle for `k·a - d·b²/a`

The paper's proof that `k·S_i - d·T_i` *decreases in `i`* at the base case `n = 2k+2d-3` rests on
three facts about `α_i = (k-1)_{i-1}/(n-k-1)_{i-1}` and `β_i = (d-1)_{i-1}/(n-d-1)_{i-1}`:
`α` decreases, `α - β` decreases, and `β/α` decreases.  We isolate the *purely algebraic* content
of "three decreasing quantities imply `k S - d T` decreases" in the two lemmas below, so that the
binomial arithmetic later only has to establish those three facts.

The key sub-inequality (`hz_key_core`) has a one-line proof: with `v = 1-r`, `w = r-s`,

`u²(r - s²) = u² v(1-v) + u² w (2(1-v) - w) ≤ u² v(1-v) + 2 u² w (1-v) ≤ r(1-r)`,

using `w ≤ v(1-u)/u` (from `u(1-s) ≤ 1-r`) and `u(2-u) ≤ 1`. -/

/-- **Core inequality.**  `0 ≤ u ≤ 1`, `0 ≤ s ≤ r ≤ 1`, `u(1-s) ≤ 1-r` ⟹ `u²(r-s²) ≤ r(1-r)`.

With `u = β/α`, `s = β_{i+1}/β_i`, `r = α_{i+1}/α_i` (at the base case) this is exactly the
inequality `d·u²(r-s²) ≤ d·r(1-r) ≤ k·r(1-r)` needed for step ②. -/
private theorem hz_key_core {u s r : ℚ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs0 : 0 ≤ s)
    (hsr : s ≤ r) (hr1 : r ≤ 1) (h : u * (1 - s) ≤ 1 - r) :
    u ^ 2 * (r - s ^ 2) ≤ r * (1 - r) := by
  have hr0 : 0 ≤ r := le_trans hs0 hsr
  have hv0 : 0 ≤ 1 - r := by linarith
  have hrr : 0 ≤ r * (1 - r) := mul_nonneg hr0 hv0
  have hexp : r - s ^ 2 = r * (1 - r) + (r - s) * (2 * r - (r - s)) := by ring
  rcases eq_or_lt_of_le hu0 with hu | hu
  · rw [← hu]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact hrr
  · have hw0 : 0 ≤ r - s := by linarith
    have huw : u * (r - s) ≤ (1 - r) * (1 - u) := by
      have h1 : u * (1 - s) = u * (1 - r) + u * (r - s) := by ring
      linarith
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hwle : r - s ≤ (1 - r) * (1 - u) / u := by
      rw [le_div_iff₀ hu]
      linarith
    by_cases h2 : (2:ℚ) * r ≤ r - s
    · -- `2r - (r-s) ≤ 0`: the correction term is non-positive
      have hb : (r - s) * (2 * r - (r - s)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw0 (by linarith)
      have hfin : u ^ 2 * (r - s ^ 2) ≤ u ^ 2 * (r * (1 - r)) := by
        rw [hexp]; nlinarith [hb, sq_nonneg u]
      nlinarith [hfin, hu2, hrr]
    · have h2' : 0 ≤ 2 * r - (r - s) := by linarith
      have hstep : u ^ 2 * ((r - s) * (2 * r - (r - s)))
          ≤ (2 : ℚ) * (r * (1 - r)) * u * (1 - u) := by
        have h3 : (r - s) * (2 * r - (r - s)) ≤ 2 * r * (r - s) := by nlinarith [hw0, h2']
        have h4 : u ^ 2 * ((r - s) * (2 * r - (r - s))) ≤ u ^ 2 * (2 * r * (r - s)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
        have h5 : u ^ 2 * (2 * r * (r - s)) = 2 * r * (u * (r - s)) * u := by ring
        have h7 : 2 * r * (u * (r - s)) * u ≤ 2 * r * ((1 - r) * (1 - u)) * u := by
          have h8 := mul_le_mul_of_nonneg_right huw (le_of_lt hu)
          nlinarith [h8, hr0, hu0]
        nlinarith [h4, h5 ▸ h4, h7, hr0, hv0, hu0]
      have hfin : u ^ 2 * (r - s ^ 2)
          ≤ u ^ 2 * (r * (1 - r)) + (2 : ℚ) * (r * (1 - r)) * u * (1 - u) := by
        rw [hexp]; nlinarith [hstep]
      have hlast : u ^ 2 * (r * (1 - r)) + (2 : ℚ) * (r * (1 - r)) * u * (1 - u)
          ≤ r * (1 - r) := by
        nlinarith [hrr, sq_nonneg (1 - u), hu0, hu1]
      linarith

/-- **Monotonicity principle** (paper's step ②, algebraic content).  If
`0 < a'`, `a' ≤ a`, `0 ≤ b ≤ a`, `0 ≤ b'`, `a' - b' ≤ a - b`, `b'·a ≤ b·a'`, `0 ≤ d ≤ k`,
then `k·a' - d·b'²/a' ≤ k·a - d·b²/a`. -/
private theorem hz_rat_mono {a a' b b' k d : ℚ} (ha0 : 0 < a) (ha : 0 < a') (haa : a' ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a) (hb' : 0 ≤ b') (hdiff : a' - b' ≤ a - b)
    (hcross : b' * a ≤ b * a') (hk : 0 ≤ k) (hd : 0 ≤ d) (hdk : d ≤ k) :
    k * a' - d * b' ^ 2 / a' ≤ k * a - d * b ^ 2 / a := by
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · -- `b = 0` forces `b' = 0`
    have hb'0 : b' = 0 := by
      have h : b' * a ≤ 0 := by
        have h' := hcross
        rw [← hb0] at h'
        simpa using h'
      rcases eq_or_lt_of_le hb' with h' | h'
      · exact h'.symm
      · nlinarith
    rw [← hb0, hb'0]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]
    nlinarith
  · have hkey : (b / a) ^ 2 * (a' / a - (b' / b) ^ 2) ≤ (a' / a) * (1 - a' / a) :=
      hz_key_core (div_nonneg hb (le_of_lt ha0)) (by rw [div_le_one ha0]; exact hba)
        (div_nonneg hb' (le_of_lt hb0)) (by rw [div_le_div_iff₀ hb0 ha0]; linarith [hcross])
        (by rw [div_le_one ha0]; exact haa) (by
          have h1 : b * (1 - b' / b) = b - b' := by
            rw [mul_sub, mul_one, mul_div_cancel₀ b' (ne_of_gt hb0)]
          have h2 : a * (1 - a' / a) = a - a' := by
            rw [mul_sub, mul_one, mul_div_cancel₀ a' (ne_of_gt ha0)]
          have h3 : b * (1 - b' / b) ≤ a * (1 - a' / a) := by linarith
          have h4 := div_le_div_of_nonneg_right h3 (le_of_lt ha0)
          have e1 : b * (1 - b' / b) / a = (b / a) * (1 - b' / b) := by ring
          have e2 : a * (1 - a' / a) / a = 1 - a' / a := by
            rw [mul_sub, mul_one, mul_div_cancel₀ a' (ne_of_gt ha0), sub_div,
              div_self (ne_of_gt ha0)]
          rw [e1, e2] at h4
          exact h4)
    -- clear the divisions: the key inequality is equivalent to
    -- `b²a' - b'²a ≤ a·a'·(a-a')`
    have hMid : b ^ 2 * a' - b' ^ 2 * a ≤ a * (a' * (a - a')) := by
      have h1 : a ^ 2 * ((b / a) ^ 2 * (a' / a - (b' / b) ^ 2)) = b ^ 2 * (a' / a) - b' ^ 2 := by
        field_simp; try ring
      have h2 : a ^ 2 * ((a' / a) * (1 - a' / a)) = a' * (a - a') := by
        field_simp; try ring
      have h3 := mul_le_mul_of_nonneg_left hkey (sq_nonneg a)
      rw [h1, h2] at h3
      have h4 : b ^ 2 * (a' / a) - b' ^ 2 = (b ^ 2 * a' - b' ^ 2 * a) / a := by
        field_simp; try ring
      rw [h4] at h3
      have h5 := mul_le_mul_of_nonneg_right h3 (le_of_lt ha0)
      rw [div_mul_cancel₀ _ (ne_of_gt ha0)] at h5
      linarith [h5]
    have hcleared : d * (b ^ 2 * a' - b' ^ 2 * a) ≤ k * a * a' * (a - a') := by
      have hd0 : 0 ≤ d := hd
      have hnn : 0 ≤ a * (a' * (a - a')) :=
        mul_nonneg (le_of_lt ha0) (mul_nonneg (le_of_lt ha) (by linarith))
      have h1 : d * (b ^ 2 * a' - b' ^ 2 * a) ≤ d * (a * (a' * (a - a'))) :=
        mul_le_mul_of_nonneg_left hMid hd0
      have h2 : d * (a * (a' * (a - a'))) ≤ k * (a * (a' * (a - a'))) :=
        mul_le_mul_of_nonneg_right hdk hnn
      nlinarith [h1, h2]
    have hL : k * a' - d * b' ^ 2 / a' = (k * a' * a' - d * b' ^ 2) / a' := by
      field_simp; try ring
    have hR : k * a - d * b ^ 2 / a = (k * a * a - d * b ^ 2) / a := by
      field_simp; try ring
    rw [hL, hR, div_le_div_iff₀ ha ha0]
    nlinarith [hcleared]


/-! ## 5. The concrete ratios `αᵢ = hzAl`, `βᵢ = hzBe` at the base case `n = 2k+2d-3`

At `n = 2k+2d-3` the paper's `αᵢ = (k-1)_{i-1}/(n-k-1)_{i-1}` and `βᵢ = (d-1)_{i-1}/(n-d-1)_{i-1}`
become `αᵢ = (k-1)_{i-1}/(k+2d-4)_{i-1}` and `βᵢ = (d-1)_{i-1}/(2k+d-4)_{i-1}`.  We record the four
ingredient facts used by `hz_rat_mono`:

* `hzAl_succ_le`      : `α_{i+1} ≤ α_i`;
* `hzBe_le_Al`        : `β_i ≤ α_i` (hence `0 ≤ α_i - β_i`);
* `hz_cross`          : `β_{i+1}·α_i ≤ β_i·α_{i+1}` (i.e. `β/α` decreases);
* `hz_diff_le`        : `α_{i+1} - β_{i+1} ≤ α_i - β_i`.

All four are proved by clearing denominators (they are cross-multiplied `ℕ` inequalities) and doing
the elementary arithmetic with `Nat.descFactorial_succ`, `Nat.descFactorial_le` and `nlinarith`. -/

/-- `(k-1)_{i-1}`. -/
private def hzKA (k i : ℕ) : ℕ := (k - 1).descFactorial (i - 1)

/-- `(k+2d-4)_{i-1}` (the denominator of `αᵢ`). -/
private def hzPA (k d i : ℕ) : ℕ := (k + 2 * d - 4).descFactorial (i - 1)

/-- `(d-1)_{i-1}`. -/
private def hzDB (d i : ℕ) : ℕ := (d - 1).descFactorial (i - 1)

/-- `(2k+d-4)_{i-1}` (the denominator of `βᵢ`). -/
private def hzQA (k d i : ℕ) : ℕ := (2 * k + d - 4).descFactorial (i - 1)

/-- `αᵢ = (k-1)_{i-1}/(k+2d-4)_{i-1}`, the value of `hzS k i (2k+2d-3)`. -/
private def hzAl (k d i : ℕ) : ℚ := ((hzKA k i : ℕ) : ℚ) / ((hzPA k d i : ℕ) : ℚ)

/-- `βᵢ = (d-1)_{i-1}/(2k+d-4)_{i-1}`. -/
private def hzBe (k d i : ℕ) : ℚ := ((hzDB d i : ℕ) : ℚ) / ((hzQA k d i : ℕ) : ℚ)

/-- One-step recursion for the numerators of `α`. -/
private theorem hz_KA_succ {k i : ℕ} (hi : 1 ≤ i) : hzKA k (i + 1) = (k - i) * hzKA k i := by
  have h1 : i + 1 - 1 = i := by omega
  have h2 : i = (i - 1) + 1 := by omega
  have h3 : k - 1 - (i - 1) = k - i := by omega
  unfold hzKA
  rw [h1]
  conv_lhs => rw [h2, Nat.descFactorial_succ, h3]
  try rfl

/-- One-step recursion for the denominators of `α`. -/
private theorem hz_PA_succ {k d i : ℕ} (hi : 1 ≤ i) (_hid : i ≤ d) :
    hzPA k d (i + 1) = (k + 2 * d - 3 - i) * hzPA k d i := by
  have h1 : i + 1 - 1 = i := by omega
  have h2 : i = (i - 1) + 1 := by omega
  have h3 : k + 2 * d - 4 - (i - 1) = k + 2 * d - 3 - i := by omega
  unfold hzPA
  rw [h1]
  conv_lhs => rw [h2, Nat.descFactorial_succ, h3]
  try rfl

/-- One-step recursion for the numerators of `β`. -/
private theorem hz_DB_succ {d i : ℕ} (hi : 1 ≤ i) (_hid : i ≤ d) :
    hzDB d (i + 1) = (d - i) * hzDB d i := by
  have h1 : i + 1 - 1 = i := by omega
  have h2 : i = (i - 1) + 1 := by omega
  have h3 : d - 1 - (i - 1) = d - i := by omega
  unfold hzDB
  rw [h1]
  conv_lhs => rw [h2, Nat.descFactorial_succ, h3]
  try rfl

/-- One-step recursion for the denominators of `β`. -/
private theorem hz_QA_succ {k d i : ℕ} (hi : 1 ≤ i) (_hid : i ≤ d) :
    hzQA k d (i + 1) = (2 * k + d - 3 - i) * hzQA k d i := by
  have h1 : i + 1 - 1 = i := by omega
  have h2 : i = (i - 1) + 1 := by omega
  have h3 : 2 * k + d - 4 - (i - 1) = 2 * k + d - 3 - i := by omega
  unfold hzQA
  rw [h1]
  conv_lhs => rw [h2, Nat.descFactorial_succ, h3]
  try rfl

/-- Positivity of `αᵢ` (for `i ≤ d < k`). -/
private theorem hzAl_pos {k d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) (hdk : d < k) : 0 < hzAl k d i := by
  have h1 : 0 < hzKA k i := by
    unfold hzKA; exact Nat.descFactorial_pos.mpr (by omega)
  have h2 : 0 < hzPA k d i := by
    unfold hzPA; exact Nat.descFactorial_pos.mpr (by omega)
  unfold hzAl
  exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- Positivity of `βᵢ` (for `i ≤ d < k`). -/
private theorem hzBe_pos {k d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) (hdk : d < k) : 0 < hzBe k d i := by
  have h1 : 0 < hzDB d i := by
    unfold hzDB; exact Nat.descFactorial_pos.mpr (by omega)
  have h2 : 0 < hzQA k d i := by
    unfold hzQA; exact Nat.descFactorial_pos.mpr (by omega)
  unfold hzBe
  exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- (**F1**) `α` decreases in `i`: `α_{i+1} ≤ α_i`. -/
private theorem hzAl_succ_le {k d i : ℕ} (hi : 1 ≤ i) (hid : i + 1 ≤ d) (hdk : d < k) :
    hzAl k d (i + 1) ≤ hzAl k d i := by
  have hid' : i ≤ d := by omega
  have hnat : hzKA k (i + 1) * hzPA k d i ≤ hzKA k i * hzPA k d (i + 1) := by
    rw [hz_KA_succ hi, hz_PA_succ hi hid']
    have h1 : k - i ≤ k + 2 * d - 3 - i := by omega
    calc (k - i) * hzKA k i * hzPA k d i
        = (k - i) * (hzKA k i * hzPA k d i) := by ring
      _ ≤ (k + 2 * d - 3 - i) * (hzKA k i * hzPA k d i) := Nat.mul_le_mul_right _ h1
      _ = hzKA k i * ((k + 2 * d - 3 - i) * hzPA k d i) := by ring
  have hp : (0 : ℚ) < ((hzPA k d (i + 1) : ℕ) : ℚ) := by
    simpa [hzPA] using hz_cast_pos (a := k + 2 * d - 4) (b := i + 1 - 1) (by omega)
  have hq : (0 : ℚ) < ((hzPA k d i : ℕ) : ℚ) := by
    simpa [hzPA] using hz_cast_pos (a := k + 2 * d - 4) (b := i - 1) (by omega)
  simp only [hzAl]
  rw [div_le_div_iff₀ hp hq]
  exact_mod_cast hnat

end T0EKR.Proofs

