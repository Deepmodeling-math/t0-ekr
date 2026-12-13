import T0EKR.Spec
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The scalar step of Huang–Zhang, Theorem 1.1. The two spectral inequalities
use the same squared lengths w i. Lemma 3.2 is multiplied by n-k, and the
constant projection is specified by choose(n,k) * w 0 = |F|².
-/

namespace T0EKR.Proofs

open Finset
noncomputable section

/-- Real binomial coefficients with natural indices. -/
def hzChoose (a b : ℕ) : ℝ := Nat.choose a b

/-- Unsigned Kneser eigenvalue at level i. -/
def hzK (n k i : ℕ) : ℝ := hzChoose (n - k - i) (k - i)

/-- Shift in Lemma 3.2 after multiplication by n-k. -/
def hzC (n k d : ℕ) : ℝ := ((k : ℝ) - d) * hzK n k 0

def hzA (n k d i : ℕ) : ℝ :=
  hzC n k d + (-1 : ℝ)^i * ((n : ℝ) - k) * hzK n k i

def hzMag (n k d i : ℕ) : ℝ :=
  hzChoose (k - i) (d - i) * hzK n d i * hzChoose (n - d - i) (k - d)

/-- Signed coefficient from Lemma 3.3. -/
def hzB (n k d i : ℕ) : ℝ := (-1 : ℝ)^i * hzMag n k d i

def hzT (n k d : ℕ) : ℝ := hzChoose (n - d - 1) (k - d - 1)

def hzF (n k d : ℕ) : ℝ := 2 * hzT n k d * hzK n d 0 * hzChoose k d

def hzG (n k d : ℕ) : ℝ := hzT n k d ^ 2 * hzChoose n d * hzK n d 0

private lemma choose_pos_real {a b : ℕ} (h : b ≤ a) : 0 < hzChoose a b := by
  unfold hzChoose
  exact_mod_cast Nat.choose_pos h

private lemma choose_step {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a : ℝ) * hzChoose (a - 1) (b - 1) = (b : ℝ) * hzChoose a b := by
  have h := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.mul_comm (Nat.choose a b)] at h
  unfold hzChoose
  exact_mod_cast h

private lemma choose_chain {a b c : ℕ} (h : c ≤ b) :
    hzChoose a b * hzChoose b c = hzChoose a c * hzChoose (a - c) (b - c) := by
  unfold hzChoose
  exact_mod_cast Nat.choose_mul (n := a) h

private lemma choose_swap {a b c : ℕ} (h : b + c ≤ a) :
    hzChoose a b * hzChoose (a - b) c = hzChoose a c * hzChoose (a - c) b := by
  have e := choose_chain (a := a) (b := a - c) (c := b) (by omega)
  rw [show a - c - b = a - b - c by omega] at e
  unfold hzChoose at e ⊢
  rw [Nat.choose_symm (show c ≤ a by omega), Nat.choose_symm (show c ≤ a - b by omega)] at e
  exact e.symm

/- Combining two binomial chain rules computes the product of the two
unsigned spectra. Its dependence on i is precisely the square of hzK n d i. -/
private lemma mag_product_aux {n k d i : ℕ} (hn : 2 * k ≤ n) (hdk : d ≤ k) (hi : i ≤ d) :
    hzMag n k d i * hzK n k i =
      (hzChoose (n - 2*d) (k - d) * hzChoose (n - d - k) (k - d)) * hzK n d i ^ 2 := by
  have hs := choose_swap (a := n - d - i) (b := k - d) (c := k - i) (by omega)
  rw [show n - d - i - (k - d) = n - k - i by omega,
      show n - d - i - (k - i) = n - d - k by omega] at hs
  have hc := choose_chain (a := n - d - i) (b := k - i) (c := d - i) (by omega)
  rw [show n - d - i - (d - i) = n - 2*d by omega,
      show k - i - (d - i) = k - d by omega] at hc
  unfold hzMag hzK
  rw [mul_assoc (hzChoose (k-i) (d-i) * hzChoose (n-d-i) (d-i))
    (hzChoose (n-d-i) (k-d)), hs]
  linear_combination hzChoose (n - d - k) (k - d) * hzChoose (n - d - i) (d - i) * hc

private lemma mag_product {n k d i : ℕ} (hn : 2 * k ≤ n) (hdk : d ≤ k) (hi : i ≤ d) :
    hzMag n k d i * hzK n k i * hzK n d 0 =
      hzChoose k d * hzChoose (n - d) (k - d) * hzK n k 0 * hzK n d i ^ 2 := by
  have h0 := mag_product_aux hn hdk (Nat.zero_le d)
  change hzChoose k d * hzK n d 0 * hzChoose (n - d) (k - d) * hzK n k 0 = _ at h0
  have hR : 0 < hzK n d 0 := choose_pos_real (by omega : d ≤ n - d)
  apply mul_right_cancel₀ hR.ne'
  rw [mag_product_aux hn hdk hi]
  linear_combination -(hzK n d i ^ 2) * h0

/- X i = p n k d i and Y i = p n d k i have the same first term W.
These are W times the two falling factorial ratios in Appendix A. -/
private def p (n k d i : ℕ) : ℝ :=
  (d : ℝ) * hzK n d 0 * ((n : ℝ) - k) * hzK n k i

private def base (n k d : ℕ) : ℝ :=
  (k : ℝ) * d * hzK n k 0 * hzK n d 0

private lemma base_symm (n k d : ℕ) : base n d k = base n k d := by
  unfold base
  ring

private lemma p_pos {n k d i : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hnk : 2 * k ≤ n) (hnd : 2 * d ≤ n) : 0 < p n k d i := by
  have hk' : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
  have hD : 0 < hzK n d 0 := choose_pos_real (by omega : d ≤ n - d)
  have hK : 0 < hzK n k i := choose_pos_real (by omega : k - i ≤ n - k - i)
  exact mul_pos (mul_pos (mul_pos (by exact_mod_cast hd) hD) (sub_pos.mpr hk')) hK

private lemma p_step {n k : ℕ} (d i : ℕ) (hi : i < k) (hn : 2 * k ≤ n) :
    ((n : ℝ) - k - i) * p n k d (i + 1) = ((k : ℝ) - i) * p n k d i := by
  have e := choose_step (by omega : 0 < n - k - i) (by omega : 0 < k - i)
  rw [Nat.cast_sub (by omega : i ≤ n - k), Nat.cast_sub (by omega : k ≤ n),
      Nat.cast_sub hi.le, show n - k - i - 1 = n - k - (i+1) by omega,
      show k - i - 1 = k - (i+1) by omega] at e
  unfold p hzK
  linear_combination (d : ℝ) * hzChoose (n - d - 0) (d - 0) * ((n : ℝ) - k) * e

private lemma p_one {n k : ℕ} (d : ℕ) (hk : 0 < k) (hn : 2 * k ≤ n) :
    p n k d 1 = base n k d := by
  have e := choose_step (by omega : 0 < n - k) hk
  rw [Nat.cast_sub (by omega : k ≤ n)] at e
  unfold p base hzK
  simp only [Nat.sub_zero]
  linear_combination (d : ℝ) * hzChoose (n - d) d * e

private lemma p_three {n k : ℕ} (d : ℕ) (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    ((n : ℝ) - k - 1) * ((n : ℝ) - k - 2) * p n k d 3 =
      ((k : ℝ) - 1) * ((k : ℝ) - 2) * base n k d := by
  have e₁ := p_step d 1 (by omega : 1 < k) hn
  have e₂ := p_step d 2 (by omega : 2 < k) hn
  rw [p_one d (by omega : 0 < k) hn] at e₁
  simp only [Nat.cast_ofNat, Nat.cast_one] at e₁ e₂
  linear_combination ((n : ℝ) - k - 1) * e₂ + ((k : ℝ) - 2) * e₁

/- A fixed comparison between multiples of Y and X persists at later levels. -/
private lemma p_compare_step {n k d i : ℕ} (hd : 0 < d) (hdk : d < k)
    (hn : 2 * k ≤ n) (hi : i < d) {u v : ℝ} (hu : 0 ≤ u)
    (h : u * p n d k i ≤ v * p n k d i) :
    u * p n d k (i+1) ≤ v * p n k d (i+1) := by
  have hkd : (d : ℝ) < k := by exact_mod_cast hdk
  have hki : (i : ℝ) < k := by exact_mod_cast hi.trans hdk
  have hb : 0 < (n : ℝ) - k - i := by
    have h' : (2 : ℝ) * k ≤ n := by exact_mod_cast hn
    linarith
  have hy := p_pos (i := i) hd (hd.trans hdk) (by omega : 2 * d ≤ n) hn
  have hy' := p_pos (i := i+1) hd (hd.trans hdk) (by omega : 2 * d ≤ n) hn
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ ((n : ℝ) - d - i) * (u * p n d k (i+1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hu hy'.le)
    _ = ((d : ℝ) - i) * (u * p n d k i) := by
      linear_combination u * p_step k i hi (by omega : 2 * d ≤ n)
    _ ≤ ((k : ℝ) - i) * (u * p n d k i) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hu hy.le)
    _ ≤ ((k : ℝ) - i) * (v * p n k d i) := mul_le_mul_of_nonneg_left h (sub_pos.mpr hki).le
    _ = _ := by linear_combination -v * p_step d i (hi.trans hdk) hn

private lemma p_le {n k d i : ℕ} (hd : 2 ≤ d) (hdk : d < k)
    (hn : 2 * k ≤ n) (hi : 1 ≤ i) (hid : i ≤ d) : p n d k i ≤ p n k d i := by
  induction i, hi using Nat.le_induction with
  | base =>
    exact le_of_eq (by
      rw [p_one k (by omega : 0 < d) (by omega : 2 * d ≤ n),
        p_one d (by omega : 0 < k) hn, base_symm n k d])
  | succ i _ ih =>
    have e : (1 : ℝ) * p n d k i ≤ 1 * p n k d i := by
      simpa only [one_mul] using ih (by omega)
    simpa only [one_mul] using p_compare_step (by omega) hdk hn (by omega : i < d) zero_le_one e

private lemma gap_start {n k d : ℝ} (hd : 3 ≤ d) (hdk : d ≤ k)
    (hn : 2*k + 2*d - 3 ≤ n) :
    (n - 2*d) * (d-1) * (d-2) ≤ (n - 2*k) * (k-1) * (k-2) := by
  have h : 0 ≤ (n - 2*k) * (k+d-3) - 2*(d-1)*(d-2) := by
    have h1 := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ k+d-3 by linarith)
    have h2 := mul_nonneg (show 0 ≤ 2*d-3 by linarith) (sub_nonneg.mpr hdk)
    linarith only [h1, h2, sq_nonneg (d-3), hd]
  linarith only [mul_nonneg (sub_nonneg.mpr hdk) h]

private lemma p_gap {n k d i : ℕ} (hd : 3 ≤ d) (hdk : d < k)
    (hn : 2*k + 2*d - 3 ≤ n) (hi : 3 ≤ i) (hid : i ≤ d) :
    ((n : ℝ) - 2*d) * p n d k i ≤ ((n : ℝ) - 2*k) * p n k d i := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdk' : (d : ℝ) < k := by exact_mod_cast hdk
  have hn' : (2 : ℝ)*k + 2*d ≤ (n : ℝ) + 3 := by
    exact_mod_cast (show 2*k + 2*d ≤ n + 3 by omega)
  have hu : 0 ≤ (n : ℝ) - 2*d := by linarith
  induction i, hi using Nat.le_induction with
  | base =>
    have e := p_three k hd (by omega : 2*d ≤ n)
    rw [base_symm n k d] at e
    have f := p_three d (by omega : 3 ≤ k) (by omega : 2*k ≤ n)
    have hw : 0 ≤ base n k d := by
      unfold base hzK hzChoose
      positivity
    have hy := p_pos (i := 3) (by omega : 0 < d) (by omega : 0 < k)
      (by omega : 2*d ≤ n) (by omega : 2*k ≤ n)
    have hp : 0 < ((n : ℝ)-k-1)*((n : ℝ)-k-2) :=
      mul_pos (by linarith) (by linarith)
    have hab : ((n : ℝ)-k-1)*((n : ℝ)-k-2) ≤ ((n : ℝ)-d-1)*((n : ℝ)-d-2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    apply le_of_mul_le_mul_left _ hp
    apply le_trans (mul_le_mul_of_nonneg_right hab (mul_nonneg hu hy.le))
    have g := mul_le_mul_of_nonneg_right (gap_start hd' hdk'.le (by linarith : (2 : ℝ)*k + 2*d - 3 ≤ n)) hw
    linear_combination g + ((n : ℝ)-2*d)*e - ((n : ℝ)-2*k)*f
  | succ i _ ih =>
    exact p_compare_step (by omega) hdk (by omega) (by omega : i < d) hu (ih (by omega))

/- For d ≥ 4, an affine bound from the square (X-Y)² is enough.
At i=3, translate by k=d+1+x, d=4+y, n=2k+2d-3+z. -/
private lemma three_poly (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let d := 4+y
    let k := d+1+x
    let n := 2*k+2*d-3+z
    2*d*(n-2*d)*(n-k-1)*(n-k-2) ≤ (k+d)*(n-2*k)*(n-d-1)*(n-d-2) := by
  dsimp only
  apply sub_nonneg.mp
  have e : 0 ≤ (1+x) *
      (4*x^2*(y+z+1) + x*(12*y^2+18*y*z+50*y+4*z^2+50*z+38) +
       6*y^3+17*y^2*z+39*y^2+8*y*z^2+97*y*z+69*y+z^3+24*z^2+137*z+18) := by
    positivity
  exact le_trans e (le_of_eq (by ring))

private lemma three_bound {n k d : ℝ} (hd : 4 ≤ d) (hdk : d+1 ≤ k)
    (hn : 2*k+2*d-3 ≤ n) :
    2*d*(n-2*d)*(n-k-1)*(n-k-2) ≤ (k+d)*(n-2*k)*(n-d-1)*(n-d-2) := by
  have h := three_poly (k-(d+1)) (d-4) (n-(2*k+2*d-3))
    (sub_nonneg.mpr hdk) (sub_nonneg.mpr hd) (sub_nonneg.mpr hn)
  dsimp only at h
  rw [show 4 + (d-4) = d by ring, show d+1+(k-(d+1)) = k by ring,
      show 2*k+2*d-3+(n-(2*k+2*d-3)) = n by ring] at h
  exact h

private lemma affine_start {n k d X Y W : ℝ} (hd : 4 ≤ d) (hdk : d+1 ≤ k)
    (hn : 2*k+2*d-3 ≤ n) (hw : 0 ≤ W)
    (hx : (n-k-1)*(n-k-2)*X = (k-1)*(k-2)*W)
    (hy : (n-d-1)*(n-d-2)*Y = (d-1)*(d-2)*W) :
    (k+d)*X - 2*d*Y ≤ (k-d)*W := by
  have h := mul_le_mul_of_nonneg_right (three_bound hd hdk hn)
    (mul_nonneg (by linarith : 0 ≤ n-3) hw)
  have ha : 0 < (n-k-1)*(n-k-2) := mul_pos (by linarith) (by linarith)
  have hb : 0 < (n-d-1)*(n-d-2) := mul_pos (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linear_combination h + (k+d)*(n-d-1)*(n-d-2)*hx - 2*d*(n-k-1)*(n-k-2)*hy

private lemma affine_step {n k d i X Y X' Y' : ℝ} (hd : 0 ≤ d) (hdk : d ≤ k)
    (hn : 2*k ≤ n) (hi : i < k) (hy : 0 ≤ Y)
    (ex : (n-k-i)*X' = (k-i)*X) (ey : (n-d-i)*Y' = (d-i)*Y)
    (h : (n-2*d)*Y ≤ (n-2*k)*X) :
    (k+d)*X' - 2*d*Y' ≤ (k+d)*X - 2*d*Y := by
  have hdY : 0 ≤ Y - Y' := by
    apply le_of_mul_le_mul_left _ (show 0 < n-d-i by linarith)
    linarith only [ey, mul_nonneg (show 0 ≤ n-2*d by linarith) hy]
  have drop : Y - Y' ≤ X - X' := by
    apply le_of_mul_le_mul_left _ (show 0 < n-k-i by linarith)
    linarith only [h, ex, ey, mul_nonneg (sub_nonneg.mpr hdk) hdY]
  have hdX : 0 ≤ X - X' := hdY.trans drop
  linarith only [mul_nonneg (sub_nonneg.mpr hdk) hdX, mul_le_mul_of_nonneg_left drop hd]

private lemma affine_bound {n k d i : ℕ} (hd : 4 ≤ d) (hdk : d < k)
    (hn : 2*k+2*d-3 ≤ n) (hi : 3 ≤ i) (hid : i ≤ d) :
    ((k : ℝ)+d)*p n k d i - 2*(d : ℝ)*p n d k i ≤ ((k : ℝ)-d)*base n k d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdk' : (d : ℝ)+1 ≤ k := by exact_mod_cast (show d+1 ≤ k by omega)
  have hn' : (2 : ℝ)*k + 2*d ≤ (n : ℝ) + 3 := by
    exact_mod_cast (show 2*k + 2*d ≤ n + 3 by omega)
  induction i, hi using Nat.le_induction with
  | base =>
    have e := p_three k (by omega : 3 ≤ d) (by omega : 2*d ≤ n)
    rw [base_symm n k d] at e
    exact affine_start hd' hdk' (by linarith) (by unfold base hzK hzChoose; positivity)
      (p_three d (by omega : 3 ≤ k) (by omega : 2*k ≤ n)) e
  | succ i h3 ih =>
    have hki : (i : ℝ) < k := by exact_mod_cast (show i < k by omega)
    have hy := p_pos (i := i) (by omega : 0 < d) (by omega : 0 < k)
      (by omega : 2*d ≤ n) (by omega : 2*k ≤ n)
    exact (affine_step (by linarith) (by linarith) (by linarith) hki hy.le
      (p_step d i (by omega : i < k) (by omega : 2*k ≤ n))
      (p_step k i (by omega : i < d) (by omega : 2*d ≤ n))
      (p_gap (by omega) hdk hn h3 (by omega))).trans (ih (by omega))

/- For d=3 the single odd tail term can be discarded even without its
negative contribution from Lemma 3.3. -/
private lemma cubic_bound {n k : ℝ} (hk : 4 ≤ k) (hn : 2*k+3 ≤ n) :
    k*(k-1)*(k-2) ≤ (k-3)*(n-k-1)*(n-k-2) := by
  have eq : (k-3)*(k+2)*(k+1) - k*(k-1)*(k-2) =
      3*(k-4)^2 + 15*(k-4) + 6 := by ring
  have h : k*(k-1)*(k-2) ≤ (k-3)*(k+2)*(k+1) := by
    linarith only [eq, sq_nonneg (k-4), hk]
  apply h.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))

private lemma cubic_drop {n k : ℕ} (hk : 3 < k) (hn : 2*k+3 ≤ n) :
    (k : ℝ)*p n k 3 3 ≤ ((k : ℝ)-3)*base n k 3 := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hn' : (2 : ℝ)*k + 3 ≤ n := by exact_mod_cast hn
  have g := mul_le_mul_of_nonneg_right (cubic_bound hk' hn')
    (show 0 ≤ base n k 3 by unfold base hzK hzChoose; positivity)
  have e := p_three 3 hk.le (by omega : 2*k ≤ n)
  apply le_of_mul_le_mul_left _ (show 0 < ((n : ℝ)-k-1)*((n : ℝ)-k-2) from
    mul_pos (by linarith) (by linarith))
  linear_combination g + (k : ℝ)*e

/- Cross multipliers. Both are positive in the theorem's range. -/
private def wtA (n k d : ℕ) : ℝ :=
  (k : ℝ)*d*((n : ℝ)-k)*hzChoose k d*hzK n d 0*hzChoose (n-d) (k-d)

private def wtB (n k d : ℕ) : ℝ :=
  (k : ℝ)^2*((n : ℝ)-d)^2*hzK n k 0

private def common (n k d : ℕ) : ℝ :=
  hzChoose k d * hzChoose (n-d) (k-d) * ((n : ℝ)-k)

private lemma cross_product {n k d i : ℕ} (hdk : d < k) (hn : 2*k ≤ n) (hi : i ≤ d) :
    wtB n k d * hzMag n k d i * p n k d i =
      common n k d * d * p n d k i ^ 2 := by
  unfold wtB p common
  linear_combination (k : ℝ)^2 * ((n : ℝ)-d)^2 * hzK n k 0 * (d : ℝ) *
    ((n : ℝ)-k) * mag_product hn hdk.le hi

private lemma negative_level {n k d i : ℕ} (hd : 2 ≤ d) (hdk : d < k)
    (hn : 2*k+2*d-3 ≤ n) (hi : 1 ≤ i) (hid : i ≤ d) (hne : i ≠ 2) :
    (k : ℝ) * p n k d i ^ 2 - d * p n d k i ^ 2 ≤
      ((k : ℝ)-d) * base n k d * p n k d i := by
  have hx := p_pos (i := i) (by omega : 0 < k) (by omega : 0 < d)
    (by omega : 2*k ≤ n) (by omega : 2*d ≤ n)
  by_cases h1 : i = 1
  · subst i
    rw [p_one d (by omega : 0 < k) (by omega : 2*k ≤ n),
        p_one k (by omega : 0 < d) (by omega : 2*d ≤ n), base_symm n k d]
    exact le_of_eq (by ring)
  have h3 : 3 ≤ i := by omega
  by_cases hd3 : d = 3
  · subst d
    have hi3 : i = 3 := by omega
    subst i
    have e := mul_le_mul_of_nonneg_right (cubic_drop hdk (by omega : 2*k+3 ≤ n)) hx.le
    simp only [Nat.cast_ofNat]
    linarith only [e, sq_nonneg (p n 3 k 3)]
  have h := mul_le_mul_of_nonneg_right (affine_bound (by omega) hdk hn h3 hid) hx.le
  linarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
    (sq_nonneg (p n k d i - p n d k i))]

private lemma positive_level {n k d i : ℕ} (hd : 2 ≤ d) (hdk : d < k)
    (hn : 2*k ≤ n) (hi : 1 ≤ i) (hid : i ≤ d) :
    (d : ℝ) * p n d k i ^ 2 ≤ (k : ℝ) * p n k d i ^ 2 := by
  have hy := p_pos (i := i) (by omega : 0 < d) (by omega : 0 < k) (by omega : 2*d ≤ n) hn
  have h := p_le hd hdk hn hi hid
  have hdk' : (d : ℝ) ≤ k := by exact_mod_cast hdk.le
  rw [sq, sq]
  exact mul_le_mul hdk' (mul_le_mul h h hy.le (hy.le.trans h))
    (mul_nonneg hy.le hy.le) (Nat.cast_nonneg _)

/-- Claim 2, with the level-one cancellation included. For d=2 the only
indices are 1 (equality) and 2 (positive sign). -/
private lemma cross_le {n k d i : ℕ} (hd : 2 ≤ d) (hdk : d < k)
    (hn : 2*k+2*d-3 ≤ n) (hi : 1 ≤ i) (hid : i ≤ d) :
    wtB n k d * hzB n k d i ≤ wtA n k d * hzA n k d i := by
  have hnk : 2*k ≤ n := by omega
  have hx := p_pos (i := i) (by omega : 0 < k) (by omega : 0 < d) hnk (by omega : 2*d ≤ n)
  have hdk' : (d : ℝ) < k := by exact_mod_cast hdk
  have hnk' : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
  have hc : 0 ≤ common n k d := by
    unfold common hzChoose
    exact mul_nonneg (by positivity) (sub_pos.mpr hnk').le
  have hw : 0 ≤ base n k d := by unfold base hzK hzChoose; positivity
  have ha : wtA n k d * hzA n k d i =
      common n k d * (((k : ℝ)-d)*base n k d + (-1 : ℝ)^i * k * p n k d i) := by
    unfold wtA hzA hzC common base p
    ring
  rw [ha]
  apply le_of_mul_le_mul_right _ hx
  have hb := cross_product hdk hnk hid
  unfold hzB
  rcases neg_one_pow_eq_or ℝ i with he | ho
  · rw [he]
    have ht := mul_nonneg (mul_nonneg (sub_pos.mpr hdk').le hw) hx.le
    have hh := (positive_level hd hdk hnk hi hid).trans
      (le_add_of_nonneg_left ht)
    linear_combination hb + mul_le_mul_of_nonneg_left hh hc
  · rw [ho]
    have hne : i ≠ 2 := by
      intro he
      rw [he] at ho
      norm_num at ho
    have hh := negative_level hd hdk hn hi hid hne
    linear_combination -hb + mul_le_mul_of_nonneg_left hh hc

/- Keep the constant term, compare every other summand, then combine
the inequalities. This step does not require individual signs of A i. -/
private lemma combine_levels (d : ℕ) (a b w : ℕ → ℝ) (u v c f g m : ℝ)
    (hu : 0 ≤ u) (hv : 0 < v) (hw : ∀ i ≤ d, 0 ≤ w i)
    (ht : ∀ i, 1 ≤ i → i ≤ d → v * b i ≤ u * a i)
    (ha : (∑ i ∈ range (d+1), a i * w i) ≤ c*m)
    (hb : 0 < (∑ i ∈ range (d+1), b i * w i) - f*m + g) :
    0 < v*(b 0*w 0 - f*m + g) - u*(a 0*w 0 - c*m) := by
  have htail : v * (∑ i ∈ range d, b (i+1) * w (i+1)) ≤
      u * (∑ i ∈ range d, a (i+1) * w (i+1)) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    have h : i+1 ≤ d := mem_range.mp hi
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ht _ (by omega) h) (hw _ h)
  rw [sum_range_succ'] at ha hb
  linarith only [htail, mul_le_mul_of_nonneg_left ha hu, mul_pos hv hb]

/-- Equation (1) of the paper, before cancelling any positive factors.
N,U,V,R,H,Z count respectively the subsets of sizes k,d,d,d,k-d,k
of ambient sets of sizes n,n,k,n-d,n-d,n-k. -/
theorem hz_factorization (n k d N U V R H Z T m x : ℝ)
    (h₀ : N*x = m^2) (hT : (n-d)*T = (k-d)*H) (hI : N*V = U*H) :
    N * (k^2*(n-d)^2*Z * (V*R*H*x - 2*T*R*V*m + T^2*U*R) -
      k*d*(n-k)*V*R*H * ((n-d)*Z*x - (k-d)*Z*m)) =
    k*Z*R*(n-d)^2*T * ((n*m - k*N)*(V*m - U*T)) := by
  let q := n*(n-d)*V*x - (k*(n-d)+n*(k-d))*V*m + k*(n-d)*T*U
  have hq : N*q = (n-d)*((n*m - k*N)*(V*m - U*T)) := by
    unfold q
    linear_combination n*(n-d)*V*h₀ - n*m*(k-d)*hI + n*m*U*hT
  have hc :
      k*(n-d)^2*(V*H*x - 2*T*V*m + T^2*U) -
        d*(n-k)*V*H*((n-d)*x - (k-d)*m) = (n-d)*T*q := by
    unfold q
    linear_combination -(n*(n-d)*V*x + d*(n-k)*V*m)*hT
  calc
    _ = k*Z*R*N*((n-d)*T*q) := by rw [← hc]; ring
    _ = k*Z*R*(n-d)*T*(N*q) := by ring
    _ = _ := by rw [hq]; ring

private lemma size_upper {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hk : 0 < k) (hn : 2*k ≤ n) (hu : IsUniformFamily k F) (hi : IsIntersecting F) :
    (n : ℝ)*F.card ≤ (k : ℝ)*hzChoose n k := by
  have hs : F.card ≤ Nat.choose (n-1) (k-1) := by
    apply Finset.erdos_ko_rado (𝒜 := F) (r := k)
    · intro A hA B hB
      exact (hi A hA B hB).not_disjoint
    · intro A hA
      exact hu A hA
    · omega
  rw [← choose_step (by omega : 0 < n) hk]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold hzChoose
  exact_mod_cast hs

/-- The second factor is positive by counting incidences with d-subsets. -/
theorem hz_size_lower {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hdn : d ≤ n) (hu : IsUniformFamily k F)
    (hhigh : ∀ D ∈ uniformSubsets n d, Nat.choose (n-d-1) (k-d-1) < subsetDegree F D) :
    hzChoose n d * hzT n k d < hzChoose k d * F.card := by
  have h : (uniformSubsets n d).card * (Nat.choose (n-d-1) (k-d-1) + 1) ≤
      F.card * Nat.choose k d := by
    apply Finset.card_mul_le_card_mul (fun D A : Finset (Fin n) => D ⊆ A)
    · intro D hD
      exact hhigh D hD
    · intro A hA
      rw [← hu A hA, ← card_powersetCard]
      apply card_le_card
      intro D hD
      obtain ⟨hD', hDA⟩ := (mem_bipartiteBelow _).mp hD
      exact mem_powersetCard.mpr ⟨hDA, (mem_powersetCard.mp hD').2⟩
  unfold uniformSubsets at h
  rw [card_powersetCard, card_fin, Nat.mul_comm F.card] at h
  have hlt := lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.choose_pos hdn)) h
  unfold hzT hzChoose
  exact_mod_cast hlt

/-- The scalar contradiction. The spectral inputs are the squared projection
lengths with the constant projection identity, Lemma 3.2 multiplied by n-k
and the strict version of Lemma 3.3. All coefficient bounds, counting and
the classical EKR upper bound are discharged here. -/
theorem hz_scalar_contradiction {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hd : 2 ≤ d) (hdk : d < k) (hn : 2*k+2*d-3 ≤ n)
    (hu : IsUniformFamily k F) (hi : IsIntersecting F)
    (hhigh : ∀ D ∈ uniformSubsets n d, Nat.choose (n-d-1) (k-d-1) < subsetDegree F D)
    (w : ℕ → ℝ) (hw : ∀ i ≤ d, 0 ≤ w i)
    (h₀ : hzChoose n k * w 0 = (F.card : ℝ)^2)
    (h32 : (∑ i ∈ range (d+1), hzA n k d i * w i) ≤ hzC n k d * F.card)
    (h33 : 0 < (∑ i ∈ range (d+1), hzB n k d i * w i) - hzF n k d * F.card + hzG n k d) :
    False := by
  have hnk : 2*k ≤ n := by omega
  have hk : 0 < k := by omega
  have hnk' : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
  have hnd' : (d : ℝ) < n := by exact_mod_cast (show d < n by omega)
  have hz : 0 < hzK n k 0 := choose_pos_real (by omega : k ≤ n-k)
  have ha : 0 ≤ wtA n k d := by
    have hsub := sub_pos.mpr hnk'
    unfold wtA hzK hzChoose
    positivity
  have hb : 0 < wtB n k d := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hsub := sub_pos.mpr hnd'
    unfold wtB
    positivity
  have h := combine_levels d (hzA n k d) (hzB n k d) w (wtA n k d) (wtB n k d)
    (hzC n k d) (hzF n k d) (hzG n k d) F.card ha hb hw
    (fun _ h1 h2 => cross_le hd hdk hn h1 h2) h32 h33
  have hA0 : hzA n k d 0 = ((n : ℝ)-d)*hzK n k 0 := by
    unfold hzA hzC
    rw [pow_zero]
    ring
  have hB0 : hzB n k d 0 = hzChoose k d * hzK n d 0 * hzChoose (n-d) (k-d) := by
    simp only [hzB, hzMag, pow_zero, one_mul, Nat.sub_zero]
  rw [hA0, hB0] at h
  have hT := choose_step (by omega : 0 < n-d) (by omega : 0 < k-d)
  rw [Nat.cast_sub (by omega : d ≤ n), Nat.cast_sub hdk.le] at hT
  have he := hz_factorization n k d (hzChoose n k) (hzChoose n d) (hzChoose k d)
    (hzK n d 0) (hzChoose (n-d) (k-d)) (hzK n k 0) (hzT n k d) F.card (w 0)
    h₀ hT (choose_chain hdk.le)
  have hpos := mul_pos (choose_pos_real (by omega : k ≤ n)) h
  unfold wtA wtB hzC hzF hzG at hpos
  rw [he] at hpos
  have h₁ := sub_nonpos.mpr (size_upper hk hnk hu hi)
  have h₂ := sub_pos.mpr (hz_size_lower (by omega : d ≤ n) hu hhigh)
  have hscale : 0 ≤ (k : ℝ)*hzK n k 0*hzK n d 0*((n : ℝ)-d)^2*hzT n k d := by
    unfold hzT hzK hzChoose
    positivity
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hscale
    (mul_nonpos_of_nonpos_of_nonneg h₁ h₂.le))) hpos

/-- The sharp d=2 specialization uses n ≥ 2k+1. Its tail consists just of
the even level 2, and level 1 cancels exactly. -/
theorem hz_scalar_contradiction_d2 {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hk : 2 < k) (hn : 2*k+1 ≤ n) (hu : IsUniformFamily k F) (hi : IsIntersecting F)
    (hhigh : ∀ D ∈ uniformSubsets n 2, Nat.choose (n-3) (k-3) < subsetDegree F D)
    (w : ℕ → ℝ) (hw : ∀ i ≤ 2, 0 ≤ w i)
    (h₀ : hzChoose n k * w 0 = (F.card : ℝ)^2)
    (h32 : hzA n k 2 0*w 0 + hzA n k 2 1*w 1 + hzA n k 2 2*w 2 ≤ hzC n k 2 * F.card)
    (h33 : 0 < hzB n k 2 0*w 0 + hzB n k 2 1*w 1 + hzB n k 2 2*w 2 -
      hzF n k 2 * F.card + hzG n k 2) : False := by
  have hsum (f : ℕ → ℝ) : (∑ i ∈ range (2+1), f i) = f 0 + f 1 + f 2 := by
    rw [sum_range_succ f 2, sum_range_succ f 1, sum_range_one]
  refine hz_scalar_contradiction (d := 2) le_rfl hk (by omega) hu hi ?_ w hw h₀ ?_ ?_
  · simpa only [Nat.sub_sub] using hhigh
  · rw [hsum]
    exact h32
  · rw [hsum]
    exact h33

end
end T0EKR.Proofs
