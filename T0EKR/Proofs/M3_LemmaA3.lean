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

set_option maxHeartbeats 800000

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

private theorem hzKA_p {k i : ℕ} (h : i - 1 ≤ k - 1) : (0 : ℚ) < ((hzKA k i : ℕ) : ℚ) :=
  hz_cast_pos (by simpa [hzKA] using h)

private theorem hzPA_p {k d i : ℕ} (h : i - 1 ≤ k + 2 * d - 4) :
    (0 : ℚ) < ((hzPA k d i : ℕ) : ℚ) :=
  hz_cast_pos (by simpa [hzPA] using h)

private theorem hzDB_p {d i : ℕ} (h : i - 1 ≤ d - 1) : (0 : ℚ) < ((hzDB d i : ℕ) : ℚ) :=
  hz_cast_pos (by simpa [hzDB] using h)

private theorem hzQA_p {k d i : ℕ} (h : i - 1 ≤ 2 * k + d - 4) :
    (0 : ℚ) < ((hzQA k d i : ℕ) : ℚ) :=
  hz_cast_pos (by simpa [hzQA] using h)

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
  have hp : (0 : ℚ) < ((hzPA k d (i + 1) : ℕ) : ℚ) := hzPA_p (by omega)
  have hq : (0 : ℚ) < ((hzPA k d i : ℕ) : ℚ) := hzPA_p (by omega)
  simp only [hzAl]
  rw [div_le_div_iff₀ hp hq]
  exact_mod_cast hnat


/-- (**F2**) `βᵢ ≤ αᵢ`, so that `αᵢ - βᵢ ≥ 0`.  Term-by-term: `(d-1)_{i-1} ≤ (k-1)_{i-1}` and
`(k+2d-4)_{i-1} ≤ (2k+d-4)_{i-1}` (both use `d < k`). -/
private theorem hzBe_le_Al {k d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) (hdk : d < k) :
    hzBe k d i ≤ hzAl k d i := by
  have hnat : hzDB d i * hzPA k d i ≤ hzKA k i * hzQA k d i :=
    Nat.mul_le_mul
      (Nat.descFactorial_le (i - 1) (by omega))
      (Nat.descFactorial_le (i - 1) (by omega))
  have hp : (0 : ℚ) < ((hzQA k d i : ℕ) : ℚ) := hzQA_p (by omega)
  have hq : (0 : ℚ) < ((hzPA k d i : ℕ) : ℚ) := hzPA_p (by omega)
  simp only [hzAl, hzBe]
  rw [div_le_div_iff₀ hp hq]
  exact_mod_cast hnat

/-- (**F3**) `β/α` decreases in `i`: `β_{i+1}·α_i ≤ β_i·α_{i+1}`. -/
private theorem hz_cross {k d i : ℕ} (hi : 1 ≤ i) (hid : i + 1 ≤ d) (hdk : d < k) :
    hzBe k d (i + 1) * hzAl k d i ≤ hzBe k d i * hzAl k d (i + 1) := by
  have hid' : i ≤ d := by omega
  have hnat : (d - i) * (k + 2 * d - 3 - i) ≤ (k - i) * (2 * k + d - 3 - i) := by
    have hA : k + 2 * d - 3 - i + (k - d) = 2 * k + d - 3 - i := by omega
    have hB : d - i + (k - d) = k - i := by omega
    calc (d - i) * (k + 2 * d - 3 - i)
        ≤ (d - i + (k - d)) * (k + 2 * d - 3 - i + (k - d)) :=
          Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      _ = (k - i) * (2 * k + d - 3 - i) := by rw [hA, hB]
  have hq : ((d - i : ℕ) : ℚ) * ((k + 2 * d - 3 - i : ℕ) : ℚ)
      ≤ ((k - i : ℕ) : ℚ) * ((2 * k + d - 3 - i : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hKA0 : ((hzKA k i : ℕ) : ℚ) ≠ 0 := ne_of_gt (hzKA_p (by omega))
  have hPA0 : ((hzPA k d i : ℕ) : ℚ) ≠ 0 := ne_of_gt (hzPA_p (by omega))
  have hDB0 : ((hzDB d i : ℕ) : ℚ) ≠ 0 := ne_of_gt (hzDB_p (by omega))
  have hQA0 : ((hzQA k d i : ℕ) : ℚ) ≠ 0 := ne_of_gt (hzQA_p (by omega))
  have hdi : ((d - i : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_sub (by omega : i ≤ d)]
    have : ((i : ℚ)) < d := by exact_mod_cast (by omega : i < d)
    linarith
  have hki : ((k - i : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_sub (by omega : i ≤ k)]
    have : ((i : ℚ)) < k := by exact_mod_cast (by omega : i < k)
    linarith
  have hPAs : ((k + 2 * d - 3 - i : ℕ) : ℚ) ≠ 0 := by
    have : 0 < ((k + 2 * d - 3 - i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < k + 2 * d - 3 - i)
    exact ne_of_gt this
  have hQAs : ((2 * k + d - 3 - i : ℕ) : ℚ) ≠ 0 := by
    have : 0 < ((2 * k + d - 3 - i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * k + d - 3 - i)
    exact ne_of_gt this
  simp only [hzAl, hzBe, hz_KA_succ hi, hz_PA_succ hi hid', hz_DB_succ hi hid',
    hz_QA_succ hi hid']
  push_cast
  field_simp
  nlinarith [hq]

/-- (**F4**) `αᵢ - βᵢ` decreases in `i` at the base case.  Writing `N = 2k+2d-3`, the difference is
equivalent to `(2d-3)·(N-d-i)·p·s ≥ (2k-3)·(N-k-i)·r·q` (with `p,q,r,s` the four falling
factorials), and each of the four factors matches term-by-term. -/
private theorem hz_diff_le {k d i : ℕ} (h3 : 3 ≤ i) (hid : i + 1 ≤ d) (hdk : d < k) :
    hzAl k d (i + 1) - hzBe k d (i + 1) ≤ hzAl k d i - hzBe k d i := by
  have hi : 1 ≤ i := by omega
  have hid' : i ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hkd : d + 1 ≤ k := hdk
  -- the four falling-factorial factorisations (first factors split off)
  have eKA : hzKA k i = (k - 3).descFactorial (i - 3) * ((k - 1) * (k - 2)) := by
    have h := Nat.descFactorial_mul_descFactorial (n := k - 1) (m := i - 1) (k := 2) (by omega)
    rw [show k - 1 - 2 = k - 3 by omega, show i - 1 - 2 = i - 3 by omega, df_two (k - 1)] at h
    exact h.symm
  have eDB : hzDB d i = (d - 3).descFactorial (i - 3) * ((d - 1) * (d - 2)) := by
    have h := Nat.descFactorial_mul_descFactorial (n := d - 1) (m := i - 1) (k := 2) (by omega)
    rw [show d - 1 - 2 = d - 3 by omega, show i - 1 - 2 = i - 3 by omega, df_two (d - 1)] at h
    exact h.symm
  have eQA : hzQA k d (i + 1) = (2 * k + d - 4 - 3).descFactorial (i - 3)
      * (2 * k + d - 4).descFactorial 3 := by
    unfold hzQA
    rw [show i + 1 - 1 = i by omega]
    exact (Nat.descFactorial_mul_descFactorial (n := 2 * k + d - 4) (m := i) (k := 3) h3).symm
  have ePA : hzPA k d (i + 1) = (k + 2 * d - 4 - 3).descFactorial (i - 3)
      * (k + 2 * d - 4).descFactorial 3 := by
    unfold hzPA
    rw [show i + 1 - 1 = i by omega]
    exact (Nat.descFactorial_mul_descFactorial (n := k + 2 * d - 4) (m := i) (k := 3) h3).symm
  -- the two-factor comparison `(2d-3)(k-1)(k-2) ≥ (2k-3)(d-1)(d-2)`, over `ℚ`
  have hI : (2 * (d : ℚ) - 3) * ((k - 1) * (k - 2)) ≥ (2 * (k : ℚ) - 3) * ((d - 1) * (d - 2)) := by
    have hfac : (2 * (d : ℚ) - 3) * ((k : ℚ) - 1) * ((k : ℚ) - 2)
        - (2 * (k : ℚ) - 3) * ((d : ℚ) - 1) * ((d : ℚ) - 2)
        = ((k : ℚ) - d) * (2 * (k : ℚ) * (d : ℚ) - 3 * (k : ℚ) - 3 * (d : ℚ) + 5) := by
      ring
    have h1 : (0 : ℚ) ≤ (k : ℚ) - d := by
      have : (d : ℚ) ≤ k := by exact_mod_cast (le_of_lt hdk)
      linarith
    have h2 : (0 : ℚ) ≤ 2 * (k : ℚ) * (d : ℚ) - 3 * (k : ℚ) - 3 * (d : ℚ) + 5 := by
      have hk2 : (1 : ℚ) ≤ (k : ℚ) - d := by
        have hcast : (d : ℚ) + 1 ≤ k := by exact_mod_cast hkd
        linarith
      have hd2 : (0 : ℚ) ≤ 2 * (d : ℚ) - 3 := by
        have hcast : (3 : ℚ) ≤ d := by exact_mod_cast hd3
        linarith
      have hh : (0 : ℚ) ≤ ((k : ℚ) - d - 1) * (2 * (d : ℚ) - 3) :=
        mul_nonneg (by linarith) hd2
      nlinarith [hh, sq_nonneg ((d : ℚ) - 1)]
    nlinarith [hfac, h1, h2]
  have hI' : (0 : ℚ) ≤ ((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ) := mul_nonneg (by positivity) (by positivity)
  -- the three falling-factorial comparisons
  have h1 : (d - 3).descFactorial (i - 3) ≤ (k - 3).descFactorial (i - 3) :=
    Nat.descFactorial_le (i - 3) (by omega)
  have h2 : (k + 2 * d - 4 - 3).descFactorial (i - 3) ≤ (2 * k + d - 4 - 3).descFactorial (i - 3) :=
    Nat.descFactorial_le (i - 3) (by omega)
  have h3' : (k + 2 * d - 4).descFactorial 3 ≤ (2 * k + d - 4).descFactorial 3 :=
    Nat.descFactorial_le 3 (by omega)
  -- assemble the ℕ inequality `(2d-3)·hzQA(i+1)·hzKA(i) ≥ (2k-3)·hzPA(i+1)·hzDB(i)`
  have hkey : (2 * (d : ℚ) - 3) * ((hzQA k d (i + 1) : ℕ) : ℚ) * ((hzKA k i : ℕ) : ℚ)
      ≥ (2 * (k : ℚ) - 3) * ((hzPA k d (i + 1) : ℕ) : ℚ) * ((hzDB d i : ℕ) : ℚ) := by
    have hIcast : (2 * (d : ℚ) - 3) * (((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ))
        ≥ (2 * (k : ℚ) - 3) * (((d - 1 : ℕ) : ℚ) * ((d - 2 : ℕ) : ℚ)) := by
      have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
      have hk2 : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
      have hd1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
      have hd2 : ((d - 2 : ℕ) : ℚ) = (d : ℚ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num
      rw [hk1, hk2, hd1, hd2]; exact hI
    have hg1 : ((d - 3).descFactorial (i - 3) : ℚ) ≤ ((k - 3).descFactorial (i - 3) : ℚ) := by
      exact_mod_cast h1
    have hg2 : ((k + 2 * d - 4 - 3).descFactorial (i - 3) : ℚ)
        ≤ ((2 * k + d - 4 - 3).descFactorial (i - 3) : ℚ) := by
      exact_mod_cast h2
    have hg3 : ((k + 2 * d - 4).descFactorial 3 : ℚ) ≤ ((2 * k + d - 4).descFactorial 3 : ℚ) := by
      exact_mod_cast h3'
    have ha : (0 : ℚ) ≤ ((d - 3).descFactorial (i - 3) : ℚ) := by positivity
    have hb : (0 : ℚ) ≤ ((k + 2 * d - 4 - 3).descFactorial (i - 3) : ℚ) := by positivity
    have hc : (0 : ℚ) ≤ ((k + 2 * d - 4).descFactorial 3 : ℚ) := by positivity
    have hgg : (0 : ℚ) ≤ ((d - 1 : ℕ) : ℚ) * ((d - 2 : ℕ) : ℚ) :=
      mul_nonneg (by positivity) (by positivity)
    have hk3 : (0 : ℚ) ≤ 2 * (k : ℚ) - 3 := by
      have : (3 : ℚ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
      linarith
    have hd4 : (0 : ℚ) ≤ (2 * (k : ℚ) - 3) * (((d - 1 : ℕ) : ℚ) * ((d - 2 : ℕ) : ℚ)) :=
      mul_nonneg hk3 hgg
    -- step 1: `(2d-3)·(k-1)(k-2)·(k-3)_{i-3} ≥ (2k-3)·(d-1)(d-2)·(d-3)_{i-3}`
    have hstep1 : (2 * (d : ℚ) - 3) * ((hzKA k i : ℕ) : ℚ)
        ≥ (2 * (k : ℚ) - 3) * ((hzDB d i : ℕ) : ℚ) := by
      have hka : ((hzKA k i : ℕ) : ℚ)
          = ((k - 3).descFactorial (i - 3) : ℚ) * (((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ)) := by
        rw [eKA]; push_cast; ring
      have hdb : ((hzDB d i : ℕ) : ℚ)
          = ((d - 3).descFactorial (i - 3) : ℚ) * (((d - 1 : ℕ) : ℚ) * ((d - 2 : ℕ) : ℚ)) := by
        rw [eDB]; push_cast; ring
      rw [hka, hdb]
      calc (2 * (d : ℚ) - 3) * (((k - 3).descFactorial (i - 3) : ℚ)
              * (((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ)))
          = ((2 * (d : ℚ) - 3) * (((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ)))
              * ((k - 3).descFactorial (i - 3) : ℚ) := by ring
        _ ≥ ((2 * (k : ℚ) - 3) * (((d - 1 : ℕ) : ℚ) * ((d - 2 : ℕ) : ℚ)))
              * ((k - 3).descFactorial (i - 3) : ℚ) :=
            mul_le_mul_of_nonneg_right hIcast (by positivity)
        _ ≥ ((2 * (k : ℚ) - 3) * (((d - 1 : ℕ) : ℚ) * ((d - 2 : ℕ) : ℚ)))
              * ((d - 3).descFactorial (i - 3) : ℚ) :=
            mul_le_mul_of_nonneg_left hg1 hd4
        _ = (2 * (k : ℚ) - 3) * (((d - 3).descFactorial (i - 3) : ℚ)
              * (((d - 1 : ℕ) : ℚ) * ((d - 2 : ℕ) : ℚ))) := by ring
    have hQAnn : (0 : ℚ) ≤ ((hzQA k d (i + 1) : ℕ) : ℚ) := by positivity
    have hDBnn : (0 : ℚ) ≤ ((hzDB d i : ℕ) : ℚ) := by positivity
    have hQle : ((hzPA k d (i + 1) : ℕ) : ℚ) ≤ ((hzQA k d (i + 1) : ℕ) : ℚ) := by
      rw [eQA, ePA]
      push_cast
      exact mul_le_mul hg2 hg3 hc (by positivity)
    calc (2 * (d : ℚ) - 3) * ((hzQA k d (i + 1) : ℕ) : ℚ) * ((hzKA k i : ℕ) : ℚ)
        ≥ (2 * (k : ℚ) - 3) * ((hzDB d i : ℕ) : ℚ) * ((hzQA k d (i + 1) : ℕ) : ℚ) := by
          have h := mul_le_mul_of_nonneg_right hstep1 hQAnn
          nlinarith [h]
      _ ≥ (2 * (k : ℚ) - 3) * ((hzPA k d (i + 1) : ℕ) : ℚ) * ((hzDB d i : ℕ) : ℚ) := by
          have h := mul_le_mul_of_nonneg_left hQle (mul_nonneg hk3 hDBnn)
          nlinarith [h]
  -- convert to the difference inequality
  set α : ℚ := ((hzKA k i : ℕ) : ℚ) with hαdef
  set β : ℚ := ((hzPA k d i : ℕ) : ℚ) with hβdef
  set γ : ℚ := ((hzDB d i : ℕ) : ℚ) with hγdef
  set δ : ℚ := ((hzQA k d i : ℕ) : ℚ) with hδdef
  have hα : 0 < α := hzKA_p (by omega)
  have hβ : 0 < β := hzPA_p (by omega)
  have hγ : 0 < γ := hzDB_p (by omega)
  have hδ : 0 < δ := hzQA_p (by omega)
  have hv : (0 : ℚ) < ((k + 2 * d - 3 - i : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < k + 2 * d - 3 - i)
  have hz : (0 : ℚ) < ((2 * k + d - 3 - i : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < 2 * k + d - 3 - i)
  have hAl1 : hzAl k d (i + 1) = ((k - i : ℕ) : ℚ) * α / (((k + 2 * d - 3 - i : ℕ) : ℚ) * β) := by
    simp only [hzAl, hz_KA_succ hi, hz_PA_succ hi hid']
    push_cast
    rw [← hαdef, ← hβdef]
  have hBe1 : hzBe k d (i + 1) = ((d - i : ℕ) : ℚ) * γ / (((2 * k + d - 3 - i : ℕ) : ℚ) * δ) := by
    simp only [hzBe, hz_DB_succ hi hid', hz_QA_succ hi hid']
    push_cast
    rw [← hγdef, ← hδdef]
  have hAl0 : hzAl k d i = α / β := by simp only [hzAl]; rw [← hαdef, ← hβdef]
  have hBe0 : hzBe k d i = γ / δ := by simp only [hzBe]; rw [← hγdef, ← hδdef]
  have hkeyv : (2 * (d : ℚ) - 3) * ((2 * k + d - 3 - i : ℕ) : ℚ) * δ * α
      ≥ (2 * (k : ℚ) - 3) * ((k + 2 * d - 3 - i : ℕ) : ℚ) * β * γ := by
    have eQAc : ((hzQA k d (i + 1) : ℕ) : ℚ) = ((2 * k + d - 3 - i : ℕ) : ℚ) * δ := by
      rw [hz_QA_succ hi hid', hδdef]
      push_cast
      ring
    have ePAc : ((hzPA k d (i + 1) : ℕ) : ℚ) = ((k + 2 * d - 3 - i : ℕ) : ℚ) * β := by
      rw [hz_PA_succ hi hid', hβdef]
      push_cast
      ring
    have h1 := hkey
    rw [eQAc, ePAc] at h1
    nlinarith [h1]
  have hkey' : (2 * (d : ℚ) - 3) * α / (((k + 2 * d - 3 - i : ℕ) : ℚ) * β)
      ≥ (2 * (k : ℚ) - 3) * γ / (((2 * k + d - 3 - i : ℕ) : ℚ) * δ) := by
    rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hkeyv]
  have e1 : α / β - ((k - i : ℕ) : ℚ) * α / (((k + 2 * d - 3 - i : ℕ) : ℚ) * β)
      = (2 * (d : ℚ) - 3) * α / (((k + 2 * d - 3 - i : ℕ) : ℚ) * β) := by
    have hk : ((k - i : ℕ) : ℚ) = (k : ℚ) - i := by rw [Nat.cast_sub (by omega : i ≤ k)]
    have h2d : ((2 * d - 3 : ℕ) : ℚ) = 2 * (d : ℚ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 2 * d)]; norm_num
    have hv' : ((k + 2 * d - 3 - i : ℕ) : ℚ) = ((k : ℚ) - i) + (2 * (d : ℚ) - 3) := by
      rw [show k + 2 * d - 3 - i = (k - i) + (2 * d - 3) by omega, Nat.cast_add, hk, h2d]
    have hX : ((k : ℚ) - i) + (2 * (d : ℚ) - 3) ≠ 0 := by rw [← hv']; exact ne_of_gt hv
    rw [hk, hv']
    field_simp
    ring
  have e2 : γ / δ - ((d - i : ℕ) : ℚ) * γ / (((2 * k + d - 3 - i : ℕ) : ℚ) * δ)
      = (2 * (k : ℚ) - 3) * γ / (((2 * k + d - 3 - i : ℕ) : ℚ) * δ) := by
    have hk : ((d - i : ℕ) : ℚ) = (d : ℚ) - i := by rw [Nat.cast_sub (by omega : i ≤ d)]
    have h2k : ((2 * k - 3 : ℕ) : ℚ) = 2 * (k : ℚ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 2 * k)]; norm_num
    have hv' : ((2 * k + d - 3 - i : ℕ) : ℚ) = ((d : ℚ) - i) + (2 * (k : ℚ) - 3) := by
      rw [show 2 * k + d - 3 - i = (d - i) + (2 * k - 3) by omega, Nat.cast_add, hk, h2k]
    have hY : ((d : ℚ) - i) + (2 * (k : ℚ) - 3) ≠ 0 := by rw [← hv']; exact ne_of_gt hz
    rw [hk, hv']
    field_simp
    ring
  rw [hAl1, hBe1, hAl0, hBe0]
  linarith [hkey', e1, e2]

/-! ## 6. Step ②: `i`-monotonicity at the base case — `hz_A3_i_mono`

At `n₀ = 2k+2d-3` we have `hzS k i n₀ = αᵢ` and `hzT k d i n₀ = βᵢ²/αᵢ`, so the paper's step ②
`k·S_{i+1} - d·T_{i+1} ≤ k·S_i - d·T_i` is exactly the conclusion of `hz_rat_mono` applied to
`a = αᵢ`, `a' = αᵢ₊₁`, `b = βᵢ`, `b' = βᵢ₊₁`, whose hypotheses are `hzAl_succ_le` (`a' ≤ a`),
`hzBe_le_Al` (`b ≤ a`), `hz_diff_le` (`a'-b' ≤ a-b`) and `hz_cross` (`b'a ≤ ba'`). -/

/-- `S_i` at the base case is `αᵢ`. -/
private theorem hzS_base (k d i : ℕ) : hzS k i (2 * k + 2 * d - 3) = hzAl k d i := by
  have h : 2 * k + 2 * d - 3 - k - 1 = k + 2 * d - 4 := by omega
  simp only [hzS, hzAl, hzKA, hzPA, h]

/-- `T_i` at the base case is `βᵢ²/αᵢ`. -/
private theorem hzT_base (k d i : ℕ) :
    hzT k d i (2 * k + 2 * d - 3) = (hzBe k d i) ^ 2 / hzAl k d i := by
  have h1 : 2 * k + 2 * d - 3 - k - 1 = k + 2 * d - 4 := by omega
  have h2 : 2 * k + 2 * d - 3 - d - 1 = 2 * k + d - 4 := by omega
  simp only [hzT, hzBe, hzAl, hzKA, hzPA, hzDB, hzQA, h1, h2]
  field_simp

/-- (**Step ②**) At the base case `n₀ = 2k+2d-3`, `k·S_i - d·T_i` is non-increasing in `i`. -/
private theorem hz_A3_i_mono {k d i : ℕ} (h3 : 3 ≤ i) (hid : i + 1 ≤ d) (hdk : d < k) :
    hzf k d (i + 1) (2 * k + 2 * d - 3) ≤ hzf k d i (2 * k + 2 * d - 3) := by
  have hi : 1 ≤ i := by omega
  have hid' : i ≤ d := by omega
  have h1 : 1 ≤ i + 1 := by omega
  rw [hzf, hzf, hzS_base, hzS_base, hzT_base, hzT_base]
  simpa only [mul_div_assoc] using
    (hz_rat_mono (a := hzAl k d i) (a' := hzAl k d (i + 1)) (b := hzBe k d i)
      (b' := hzBe k d (i + 1)) (k := (k : ℚ)) (d := (d : ℚ))
      (hzAl_pos hi hid' hdk) (hzAl_pos h1 (by omega) hdk)
      (hzAl_succ_le hi hid hdk) (le_of_lt (hzBe_pos hi hid' hdk)) (hzBe_le_Al hi hid' hdk)
      (le_of_lt (hzBe_pos h1 (by omega) hdk)) (hz_diff_le h3 hid hdk) (hz_cross hi hid hdk)
      (Nat.cast_nonneg k) (Nat.cast_nonneg d) (by exact_mod_cast le_of_lt hdk))

/-! ## 7. Step ③: the base case at `i = 3`, and the assembled Lemma A.3

At `i = 3` and `n₀ = 2k+2d-3` we have `α₃ = a/b`, `β₃ = c/e` with

`a = (k-1)(k-2)`, `b = (k+2d-4)(k+2d-5)`, `c = (d-1)(d-2)`, `e = (2k+d-4)(2k+d-5)`.

The paper's chain is
`d(α₃-β₃)(1+β₃/α₃) ≤ d(α₃-β₃)(2k-4)/(k-1) ≤ (k-d)(1-α₃)`,
where the first inequality is `1+β₃/α₃ ≤ (2k-4)/(k-1)` (term-by-term comparison of `β₃/α₃` with
`(k-3)/(k-1)`) and the second is exactly `hz_A3_i3_reduced` after clearing denominators and using
the two closed forms of `a·e - c·b` and `b - a` at `n₀`.  The last step is the elementary
equivalence `kα - dβ²/α ≤ k - d ⟺ d(α-β)(1+β/α) ≤ (k-d)(1-α)` (multiply by `α > 0`).

With this, `hz_A3_i_mono` (step ②) and `hz_A3_step` (step ①) assemble into the full Lemma A.3:
`hz_A3_main`, `k·S_i(n) - d·T_i(n) ≤ k - d` for `k > d ≥ i ≥ 3` and `n ≥ 2k+2d-3`. -/

private theorem hz_A3_i3 {k d : ℕ} (hd : 3 ≤ d) (hdk : d < k) :
    hzf k d 3 (2 * k + 2 * d - 3) ≤ (k : ℚ) - (d : ℚ) := by
  have hd' : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hk' : (d : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast (show d + 1 ≤ k by omega)
  have hk2 : (2 : ℚ) < (k : ℚ) := by linarith
  have hk3 : (3 : ℚ) < (k : ℚ) := by linarith
  set a : ℚ := ((k : ℚ) - 1) * ((k : ℚ) - 2) with hadef
  set b : ℚ := ((k : ℚ) + 2 * (d : ℚ) - 4) * ((k : ℚ) + 2 * (d : ℚ) - 5) with hbdef
  set c : ℚ := ((d : ℚ) - 1) * ((d : ℚ) - 2) with hcdef
  set e : ℚ := (2 * (k : ℚ) + (d : ℚ) - 4) * (2 * (k : ℚ) + (d : ℚ) - 5) with hedef
  have ha0 : 0 < a := by rw [hadef]; exact mul_pos (by linarith) (by linarith)
  have hb0 : 0 < b := by rw [hbdef]; exact mul_pos (by linarith) (by linarith)
  have hc0 : 0 < c := by rw [hcdef]; exact mul_pos (by linarith) (by linarith)
  have he0 : 0 < e := by rw [hedef]; exact mul_pos (by linarith) (by linarith)
  have hka : hzKA k 3 = (k - 1) * (k - 2) := by
    unfold hzKA; rw [show 3 - 1 = 2 by norm_num, df_two, show k - 1 - 1 = k - 2 by omega]
  have hpa : hzPA k d 3 = (k + 2 * d - 4) * (k + 2 * d - 5) := by
    unfold hzPA
    rw [show 3 - 1 = 2 by norm_num, df_two, show k + 2 * d - 4 - 1 = k + 2 * d - 5 by omega]
  have hα : hzAl k d 3 = a / b := by
    rw [hzAl, hka, hpa, hadef, hbdef]
    push_cast
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega),
      Nat.cast_sub (show 4 ≤ k + 2 * d by omega), Nat.cast_sub (show 5 ≤ k + 2 * d by omega)]
    push_cast
    ring
  have hda : hzDB d 3 = (d - 1) * (d - 2) := by
    unfold hzDB; rw [show 3 - 1 = 2 by norm_num, df_two, show d - 1 - 1 = d - 2 by omega]
  have hqa : hzQA k d 3 = (2 * k + d - 4) * (2 * k + d - 5) := by
    unfold hzQA
    rw [show 3 - 1 = 2 by norm_num, df_two, show 2 * k + d - 4 - 1 = 2 * k + d - 5 by omega]
  have hβ : hzBe k d 3 = c / e := by
    rw [hzBe, hda, hqa, hcdef, hedef]
    push_cast
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 2 ≤ d by omega),
      Nat.cast_sub (show 4 ≤ 2 * k + d by omega), Nat.cast_sub (show 5 ≤ 2 * k + d by omega)]
    push_cast
    ring
  rw [hzf, hzS_base, hzT_base, hα, hβ]
  -- ## the paper's chain
  have hα0 : (0 : ℚ) < a / b := div_pos ha0 hb0
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hkd0 : (0 : ℚ) < (k : ℚ) - (d : ℚ) := by linarith
  -- (i) `β ≤ α`
  have hβleα : c / e ≤ a / b := by
    rw [← hα, ← hβ]
    exact hzBe_le_Al (by norm_num) hd hdk
  have hdiffnn : (0 : ℚ) ≤ a / b - c / e := sub_nonneg.mpr hβleα
  -- (ii) `1 + β/α ≤ (2k-4)/(k-1)`
  have hbound : 1 + (c / e) / (a / b) ≤ (2 * (k : ℚ) - 4) / ((k : ℚ) - 1) := by
    have h2' : (2 * (k : ℚ) - 4) / ((k : ℚ) - 1) = 1 + ((k : ℚ) - 3) / ((k : ℚ) - 1) := by
      field_simp
      ring
    rw [h2']
    have hle : (c / e) / (a / b) ≤ ((k : ℚ) - 3) / ((k : ℚ) - 1) := by
      have h1 : (c / e) / (a / b) = c * b / (e * a) := by
        field_simp
      rw [h1, div_le_div_iff₀ (mul_pos he0 ha0) hk1]
      rw [hcdef, hbdef, hedef, hadef]
      have h1' : ((d : ℚ) - 1) * ((d : ℚ) - 2) ≤ ((k : ℚ) - 2) * ((k : ℚ) - 3) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have h2'' : ((k : ℚ) + 2 * (d : ℚ) - 4) * ((k : ℚ) + 2 * (d : ℚ) - 5)
          ≤ (2 * (k : ℚ) + (d : ℚ) - 4) * (2 * (k : ℚ) + (d : ℚ) - 5) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have hmul : ((d : ℚ) - 1) * ((d : ℚ) - 2)
            * (((k : ℚ) + 2 * (d : ℚ) - 4) * ((k : ℚ) + 2 * (d : ℚ) - 5))
          ≤ ((k : ℚ) - 2) * ((k : ℚ) - 3)
            * ((2 * (k : ℚ) + (d : ℚ) - 4) * (2 * (k : ℚ) + (d : ℚ) - 5)) :=
        mul_le_mul h1' h2'' (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hk1)
      nlinarith [hmul2]
    linarith
  -- (iii) the reduced inequality `d(α-β)(2k-4)/(k-1) ≤ (k-d)(1-α)`
  have hXK : (d : ℚ) * (2 * (k : ℚ) - 4)
        * (((k : ℚ) + (d : ℚ) - 3) * (2 * (k : ℚ) + 2 * (d : ℚ) - 3)
            - 2 * (d : ℚ) * (k : ℚ) + 4)
      ≤ (2 * (d : ℚ) - 3) * ((k : ℚ) - 1) * e := by
    rw [hedef]
    simpa only [mul_assoc] using hz_A3_i3_reduced (k := (k : ℚ)) (d := (d : ℚ)) hd' hk'
  have hid1 : a * e - c * b = ((k : ℚ) - (d : ℚ)) * (2 * ((k : ℚ) + (d : ℚ) - 3))
      * (((k : ℚ) + (d : ℚ) - 3) * (2 * (k : ℚ) + 2 * (d : ℚ) - 3)
          - 2 * (d : ℚ) * (k : ℚ) + 4) := by
    rw [hadef, hbdef, hcdef, hedef]; ring
  have hid2 : b - a = 2 * ((k : ℚ) + (d : ℚ) - 3) * (2 * (d : ℚ) - 3) := by
    rw [hadef, hbdef]; ring
  have hfac : (0 : ℚ) < 2 * ((k : ℚ) - (d : ℚ)) * ((k : ℚ) + (d : ℚ) - 3) := by
    have h2 : (0 : ℚ) < (k : ℚ) + (d : ℚ) - 3 := by linarith
    exact mul_pos (mul_pos (by norm_num) hkd0) h2
  have hcleared : (d : ℚ) * (a * e - c * b) * (2 * (k : ℚ) - 4)
      ≤ ((k : ℚ) - (d : ℚ)) * (b - a) * e * ((k : ℚ) - 1) := by
    rw [hid1, hid2]
    have hmul := mul_le_mul_of_nonneg_left hXK (le_of_lt hfac)
    nlinarith [hmul]
  have hred : (d : ℚ) * (a / b - c / e) * ((2 * (k : ℚ) - 4) / ((k : ℚ) - 1))
      ≤ ((k : ℚ) - (d : ℚ)) * (1 - a / b) := by
    have hbe : (0 : ℚ) < b * e := mul_pos hb0 he0
    have h1 : a / b - c / e = (a * e - c * b) / (b * e) := by
      field_simp
    have h2 : (1 : ℚ) - a / b = (b - a) / b := by
      field_simp
    rw [h1, h2]
    have eL : (d : ℚ) * ((a * e - c * b) / (b * e)) * ((2 * (k : ℚ) - 4) / ((k : ℚ) - 1))
        = ((d : ℚ) * (a * e - c * b) * (2 * (k : ℚ) - 4)) / ((b * e) * ((k : ℚ) - 1)) := by
      field_simp
    have eR : ((k : ℚ) - (d : ℚ)) * ((b - a) / b) = (((k : ℚ) - (d : ℚ)) * (b - a)) / b := by
      field_simp
    rw [eL, eR, div_le_div_iff₀ (mul_pos hbe hk1) hb0]
    nlinarith [hcleared]
  -- (iv) assemble: `d(α-β)(1+β/α) ≤ (k-d)(1-α)`
  have hP : (d : ℚ) * (a / b - c / e) * (1 + (c / e) / (a / b))
      ≤ ((k : ℚ) - (d : ℚ)) * (1 - a / b) := by
    have h1 : (d : ℚ) * (a / b - c / e) * (1 + (c / e) / (a / b))
        ≤ (d : ℚ) * (a / b - c / e) * ((2 * (k : ℚ) - 4) / ((k : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (by positivity) hdiffnn)
    linarith [h1, hred]
  -- (v) `(k-d)(1-α)` form ↔ `kα - dβ²/α ≤ k-d`
  have hstep : (d : ℚ) * ((a / b) - (c / e)) * ((a / b) + (c / e))
      ≤ ((k : ℚ) - (d : ℚ)) * ((a / b) - (a / b) * (a / b)) := by
    have hmul := mul_le_mul_of_nonneg_left hP (le_of_lt hα0)
    have e1 : (a / b) * (1 + (c / e) / (a / b)) = (a / b) + (c / e) := by
      field_simp
    have e2 : (a / b) * (1 - a / b) = (a / b) - (a / b) * (a / b) := by ring
    calc (d : ℚ) * ((a / b) - (c / e)) * ((a / b) + (c / e))
        = (a / b) * ((d : ℚ) * ((a / b) - (c / e)) * (1 + (c / e) / (a / b))) := by
          field_simp
      _ ≤ (a / b) * (((k : ℚ) - (d : ℚ)) * (1 - a / b)) := hmul
      _ = ((k : ℚ) - (d : ℚ)) * ((a / b) - (a / b) * (a / b)) := by ring
  have hgoal2 : (k : ℚ) * (a / b) * (a / b) - (d : ℚ) * (c / e) * (c / e)
      ≤ ((k : ℚ) - (d : ℚ)) * (a / b) := by
    nlinarith [hstep]
  have h1 : ((k : ℚ) * (a / b) - (d : ℚ) * ((c / e) ^ 2 / (a / b))) * (a / b)
      = (k : ℚ) * (a / b) * (a / b) - (d : ℚ) * (c / e) * (c / e) := by
    field_simp
  exact le_of_mul_le_mul_right (by rw [h1]; exact hgoal2) hα0

/-- **Lemma A.3 at the base case `n₀ = 2k+2d-3`, all `i`**: combining step ③ (`i = 3`) with the
`i`-monotonicity of step ②. -/
private theorem hz_A3_base {k d i : ℕ} (h3 : 3 ≤ i) (hid : i ≤ d) (hdk : d < k) :
    hzf k d i (2 * k + 2 * d - 3) ≤ (k : ℚ) - (d : ℚ) := by
  have hd : 3 ≤ d := by omega
  have key : ∀ i, 3 ≤ i → i ≤ d → hzf k d i (2 * k + 2 * d - 3) ≤ (k : ℚ) - (d : ℚ) := by
    intro i
    induction i with
    | zero => intro h _; omega
    | succ j ih =>
      intro h3j hidj
      rcases (by omega : j = 2 ∨ 3 ≤ j) with hj | hj
      · subst hj; exact hz_A3_i3 hd hdk
      · exact (hz_A3_i_mono hj hidj hdk).trans (ih hj (by omega))
  exact key i h3 hid

/-- Step ① iterated: for `n ≥ n₀`, `k·S_i(n) - d·T_i(n) ≤ k·S_i(n₀) - d·T_i(n₀)`. -/
private theorem hz_A3_n_mono {k d i n : ℕ} (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    hzf k d i n ≤ hzf k d i (2 * k + 2 * d - 3) := by
  refine Nat.le_induction (m := 2 * k + 2 * d - 3)
    (P := fun a _ => hzf k d i a ≤ hzf k d i (2 * k + 2 * d - 3)) (le_refl _) ?_ n hn
  intro a ha ih
  exact (hz_A3_step hi hid hdk ha).trans ih

/-- **Lemma A.3 of Huang–Zhang (`k·S_i(n) - d·T_i(n) ≤ k - d`)** for `k > d ≥ i ≥ 3` and
`n ≥ 2k + 2d - 3`, assembled from step ① (`hz_A3_step` / `hz_A3_n_mono`) and the base case
(`hz_A3_base`). -/
private theorem hz_A3_main {k d i n : ℕ} (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    (k : ℚ) * hzS k i n - (d : ℚ) * hzT k d i n ≤ (k : ℚ) - (d : ℚ) := by
  change hzf k d i n ≤ (k : ℚ) - (d : ℚ)
  exact (hz_A3_n_mono hi hid hdk hn).trans (hz_A3_base hi hid hdk)

end T0EKR.Proofs
