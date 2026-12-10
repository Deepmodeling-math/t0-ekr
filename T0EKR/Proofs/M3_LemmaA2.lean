import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import T0EKR.Spec

/-!
# T0EKR.Proofs.M3_LemmaA2 — Huang–Zhang Lemma A.2 (binomial identity)

Pure-arithmetic component of the Huang–Zhang spectral proof
(Hao Huang, Yi Zhang, *On a `d`-degree Erdős–Ko–Rado Theorem*, arXiv:2407.14091v1,
Appendix A, Lemma A.2).

For `j ≤ d ≤ k ≤ n` and `d + j ≤ n` (the latter holds automatically in the paper's
regime `k ≤ n/2`, `j ≤ d < k`, where `d + j ≤ 2d < 2k ≤ n`), the identity

```
Σ_{i=j}^{d} (−1)^i · C(k−i, d−i)² · C(k−j, k−i) · C(n−i−j, k−i)
   = (−1)^j · C(k−j, d−j) · C(n−d−j, d−j) · C(n−d−j, k−d)
```

holds.  Since `(−1)^i` is not a natural number we state and prove it in `ℤ`.

The proof follows the paper: after dividing by the right-hand side the identity becomes the
"coefficient sum" `Σ_a (−1)^a C(D,a) C(N−a, D−a) = C(N−D, D)` (a Chu–Vandermonde /
negative-binomial special case), which is proved here by comparing the coefficient of `x^D`
in the polynomial identity `Σ_a (−1)^a C(D,a) x^a (1+x)^{N−a} = (1+x)^{N−D}`.

Everything is `private`: no milestone binding is claimed and nothing is exported.
-/

namespace T0EKR.Proofs

open Finset
open Polynomial

/-- The term of the alternating geometric sum, matched against the binomial theorem. -/
private lemma poly_geom_term (D a : ℕ) :
    ((-(Polynomial.X : ℤ[X])) ^ a * (Polynomial.X + 1) ^ (D - a) * (Nat.choose D a : ℤ[X]))
      = Polynomial.C ((-1 : ℤ) ^ a * (Nat.choose D a : ℤ)) * (Polynomial.X ^ a
          * (Polynomial.X + 1) ^ (D - a)) := by
  have hs : (-1 : ℤ[X]) = Polynomial.C (-1 : ℤ) := by
    rw [Polynomial.C_neg, Polynomial.C_1]
  have ht : ((Nat.choose D a : ℤ[X])) = Polynomial.C ((Nat.choose D a : ℤ)) := by
    rw [Polynomial.C_eq_natCast]
  rw [neg_pow, hs, ← Polynomial.C_pow, ht, Polynomial.C_mul]
  ring

/-- The key polynomial identity: `∑_a (−1)^a C(D,a) x^a (1+x)^{D−a} = 1`
(the binomial theorem for `(−x) + (1+x) = 1`). -/
private lemma poly_geom (D : ℕ) :
    (∑ a ∈ Finset.range (D + 1),
        Polynomial.C ((-1 : ℤ) ^ a * (Nat.choose D a : ℤ)) * (Polynomial.X ^ a
          * (Polynomial.X + 1) ^ (D - a)) : ℤ[X]) = 1 := by
  have h := add_pow (-(Polynomial.X : ℤ[X])) (Polynomial.X + 1) D
  rw [show (-(Polynomial.X : ℤ[X]) + (Polynomial.X + 1)) = 1 by ring, one_pow] at h
  conv_rhs => rw [h]
  exact (Finset.sum_congr rfl fun a _ => poly_geom_term D a).symm

/-- Replacing the top exponent `D` by any `N ≥ D`: the extra factor `(1+x)^{N−D}` pulls out. -/
private lemma poly_geom_shift (D N : ℕ) (hDN : D ≤ N) :
    (∑ a ∈ Finset.range (D + 1),
        Polynomial.C ((-1 : ℤ) ^ a * (Nat.choose D a : ℤ)) * (Polynomial.X ^ a
          * (Polynomial.X + 1) ^ (N - a)) : ℤ[X]) = (Polynomial.X + 1) ^ (N - D) := by
  have key : ∀ a ∈ Finset.range (D + 1),
      Polynomial.C ((-1 : ℤ) ^ a * (Nat.choose D a : ℤ)) * (Polynomial.X ^ a
          * (Polynomial.X + 1) ^ (N - a))
        = (Polynomial.C ((-1 : ℤ) ^ a * (Nat.choose D a : ℤ)) * (Polynomial.X ^ a
            * (Polynomial.X + 1) ^ (D - a))) * (Polynomial.X + 1) ^ (N - D) := by
    intro a ha
    have ha' : a ≤ D := Finset.mem_range_succ_iff.mp ha
    rw [show N - a = (D - a) + (N - D) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul, poly_geom D, one_mul]

/-- Coefficient extraction: the `D`-th coefficient of the `a`-th summand. -/
private lemma coeff_geom_term (D N a : ℕ) (ha : a ≤ D) :
    (Polynomial.C ((-1 : ℤ) ^ a * (Nat.choose D a : ℤ)) * (Polynomial.X ^ a
        * (Polynomial.X + 1) ^ (N - a)) : ℤ[X]).coeff D
      = (-1 : ℤ) ^ a * (Nat.choose D a : ℤ) * (Nat.choose (N - a) (D - a) : ℤ) := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  simp only [ha, ↓reduceIte]
  rw [Polynomial.coeff_X_add_one_pow]

/-- **Chu–Vandermonde / coefficient-sum identity** (the "divided form" of Lemma A.2):
`∑_a (−1)^a C(D,a) C(N−a, D−a) = C(N−D, D)` for `D ≤ N`. -/
private lemma alt_choose_sum (D N : ℕ) (hDN : D ≤ N) :
    (∑ a ∈ Finset.range (D + 1),
        (-1 : ℤ) ^ a * (Nat.choose D a : ℤ) * (Nat.choose (N - a) (D - a) : ℤ))
      = (Nat.choose (N - D) D : ℤ) := by
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff D) (poly_geom_shift D N hDN)
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_X_add_one_pow] at hcoeff
  rw [← hcoeff]
  exact Finset.sum_congr rfl fun a ha =>
    (coeff_geom_term D N a (Finset.mem_range_succ_iff.mp ha)).symm

/-! ### The main identity -/

/-- Cross identity:
`C(K−a, D−a) · C(N−a, K−a) = C(N−D, K−D) · C(N−a, D−a)` (`a ≤ D ≤ K`). -/
private lemma choose_cross (a D K N : ℕ) (ha : a ≤ D) (hDK : D ≤ K) :
    Nat.choose (K - a) (D - a) * Nat.choose (N - a) (K - a)
      = Nat.choose (N - D) (K - D) * Nat.choose (N - a) (D - a) := by
  have h1 : N - a - (D - a) = N - D := by omega
  have h2 : K - a - (D - a) = K - D := by omega
  calc Nat.choose (K - a) (D - a) * Nat.choose (N - a) (K - a)
      = Nat.choose (N - a) (K - a) * Nat.choose (K - a) (D - a) := by ring
    _ = Nat.choose (N - a) (D - a) * Nat.choose (N - a - (D - a)) (K - a - (D - a)) :=
          Nat.choose_mul (n := N - a) (k := K - a) (s := D - a) (by omega)
    _ = Nat.choose (N - a) (D - a) * Nat.choose (N - D) (K - D) := by rw [h1, h2]
    _ = Nat.choose (N - D) (K - D) * Nat.choose (N - a) (D - a) := by ring

/-- Diagonal identity: `C(K,D) · C(D,a) = C(K,a) · C(K−a, D−a)` (`a ≤ D`). -/
private lemma choose_diag (a D K : ℕ) (ha : a ≤ D) :
    Nat.choose K D * Nat.choose D a = Nat.choose K a * Nat.choose (K - a) (D - a) :=
  Nat.choose_mul (n := K) (k := D) (s := a) ha

/-- The `a`-sum form of Lemma A.2 (abstract `D ≤ K ≤ N` version). -/
private lemma lemmaA2_core (D K N : ℕ) (hDK : D ≤ K) (hND : D ≤ N) :
    (∑ a ∈ Finset.range (D + 1),
        (-1 : ℤ) ^ a * (Nat.choose (K - a) (D - a) : ℤ) ^ 2 * (Nat.choose K a : ℤ)
          * (Nat.choose (N - a) (K - a) : ℤ))
      = (Nat.choose K D : ℤ) * (Nat.choose (N - D) D : ℤ)
          * (Nat.choose (N - D) (K - D) : ℤ) := by
  have key : ∀ a ∈ Finset.range (D + 1),
      (-1 : ℤ) ^ a * (Nat.choose (K - a) (D - a) : ℤ) ^ 2 * (Nat.choose K a : ℤ)
          * (Nat.choose (N - a) (K - a) : ℤ)
        = ((Nat.choose (N - D) (K - D) : ℤ) * (Nat.choose K D : ℤ))
            * ((-1 : ℤ) ^ a * (Nat.choose D a : ℤ) * (Nat.choose (N - a) (D - a) : ℤ)) := by
    intro a ha
    have ha' : a ≤ D := Finset.mem_range_succ_iff.mp ha
    have h1 : (Nat.choose (K - a) (D - a) : ℤ) * (Nat.choose (N - a) (K - a) : ℤ)
        = (Nat.choose (N - D) (K - D) : ℤ) * (Nat.choose (N - a) (D - a) : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, choose_cross a D K N ha' hDK]
    have h2 : (Nat.choose K a : ℤ) * (Nat.choose (K - a) (D - a) : ℤ)
        = (Nat.choose K D : ℤ) * (Nat.choose D a : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, choose_diag a D K ha']
    calc (-1 : ℤ) ^ a * (Nat.choose (K - a) (D - a) : ℤ) ^ 2 * (Nat.choose K a : ℤ)
          * (Nat.choose (N - a) (K - a) : ℤ)
        = (-1 : ℤ) ^ a * ((Nat.choose (K - a) (D - a) : ℤ)
              * (Nat.choose (N - a) (K - a) : ℤ))
            * ((Nat.choose K a : ℤ) * (Nat.choose (K - a) (D - a) : ℤ)) := by ring
      _ = ((Nat.choose (N - D) (K - D) : ℤ) * (Nat.choose K D : ℤ))
            * ((-1 : ℤ) ^ a * (Nat.choose D a : ℤ) * (Nat.choose (N - a) (D - a) : ℤ)) := by
          rw [h1, h2]; ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, alt_choose_sum D N hND]
  ring

/-- **Huang–Zhang Lemma A.2** (`arXiv:2407.14091v1`, Appendix A): for `j ≤ d ≤ k ≤ n` with
`d + j ≤ n`,

```
Σ_{i=j}^{d} (−1)^i · C(k−i, d−i)² · C(k−j, k−i) · C(n−i−j, k−i)
   = (−1)^j · C(k−j, d−j) · C(n−d−j, d−j) · C(n−d−j, k−d) .
``` -/
private theorem hz_lemma_A2 (j d k n : ℕ) (hjd : j ≤ d) (hdk : d ≤ k) (_hkn : k ≤ n)
    (hdj : d + j ≤ n) :
    (∑ i ∈ Finset.Icc j d,
        (-1 : ℤ) ^ i * (Nat.choose (k - i) (d - i) : ℤ) ^ 2
          * (Nat.choose (k - j) (k - i) : ℤ) * (Nat.choose (n - i - j) (k - i) : ℤ))
      = (-1 : ℤ) ^ j * (Nat.choose (k - j) (d - j) : ℤ)
          * (Nat.choose (n - d - j) (d - j) : ℤ) * (Nat.choose (n - d - j) (k - d) : ℤ) := by
  let F : ℕ → ℤ := fun i => (-1 : ℤ) ^ i * (Nat.choose (k - i) (d - i) : ℤ) ^ 2
      * (Nat.choose (k - j) (k - i) : ℤ) * (Nat.choose (n - i - j) (k - i) : ℤ)
  have hsplit : (∑ a ∈ Finset.range (d - j + 1), F (j + a))
      = F d + ∑ a ∈ Finset.range (d - j), F (j + a) := by
    rw [Finset.sum_range_succ, show j + (d - j) = d by omega, add_comm]
  have key : ∀ a ∈ Finset.range (d - j + 1),
      F (j + a) = (-1 : ℤ) ^ j * ((-1 : ℤ) ^ a
        * (Nat.choose ((k - j) - a) ((d - j) - a) : ℤ) ^ 2 * (Nat.choose (k - j) a : ℤ)
        * (Nat.choose ((n - 2 * j) - a) ((k - j) - a) : ℤ)) := by
    intro a ha
    have ha' : a ≤ d - j := by have := Finset.mem_range_succ_iff.mp ha; omega
    have h1 : k - (j + a) = (k - j) - a := by omega
    have h2 : d - (j + a) = (d - j) - a := by omega
    have h3 : n - (j + a) - j = (n - 2 * j) - a := by omega
    simp only [F]
    rw [h1, h2, h3, pow_add, Nat.choose_symm (show a ≤ k - j by omega)]
    ring
  rw [Finset.Icc_eq_cons_Ico hjd, Finset.sum_cons, Finset.sum_Ico_eq_sum_range, ← hsplit,
    Finset.sum_congr rfl key, ← Finset.mul_sum, lemmaA2_core (d - j) (k - j) (n - 2 * j)
      (by omega) (by omega)]
  rw [show n - 2 * j - (d - j) = n - d - j by omega,
    show k - j - (d - j) = k - d by omega]
  ring

/-- The `ℚ`-valued version of the coefficient-sum identity, with the right-hand side divided
out: the coefficients sum to `1` (the form in which Huang–Zhang state Lemma A.2's proof). -/
private lemma alt_choose_sum_div (D N : ℕ) (hDN : D ≤ N)
    (hpos : (Nat.choose (N - D) D : ℚ) ≠ 0) :
    (∑ a ∈ Finset.range (D + 1),
        (-1 : ℚ) ^ a * (Nat.choose D a : ℚ) * (Nat.choose (N - a) (D - a) : ℚ))
      / (Nat.choose (N - D) D : ℚ) = 1 := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (alt_choose_sum D N hDN)
  push_cast at h
  rw [h, div_self hpos]

/-- **Lemma A.2 in divided form**: the alternating sum of the (rational) terms, divided by the
signed right-hand side, is `1`. -/
private theorem hz_lemma_A2_div (j d k n : ℕ) (hjd : j ≤ d) (hdk : d ≤ k) (_hkn : k ≤ n)
    (hdj : d + j ≤ n)
    (hpos : (-1 : ℚ) ^ j * ((Nat.choose (k - j) (d - j) : ℚ)
        * (Nat.choose (n - d - j) (d - j) : ℚ) * (Nat.choose (n - d - j) (k - d) : ℚ)) ≠ 0) :
    (∑ i ∈ Finset.Icc j d,
        (-1 : ℚ) ^ i * (Nat.choose (k - i) (d - i) : ℚ) ^ 2
          * (Nat.choose (k - j) (k - i) : ℚ) * (Nat.choose (n - i - j) (k - i) : ℚ))
      / ((-1 : ℚ) ^ j * ((Nat.choose (k - j) (d - j) : ℚ)
          * (Nat.choose (n - d - j) (d - j) : ℚ) * (Nat.choose (n - d - j) (k - d) : ℚ))) = 1 := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (hz_lemma_A2 j d k n hjd hdk _hkn hdj)
  push_cast at h
  rw [h, show (-1 : ℚ) ^ j * (Nat.choose (k - j) (d - j) : ℚ)
        * (Nat.choose (n - d - j) (d - j) : ℚ) * (Nat.choose (n - d - j) (k - d) : ℚ)
      = (-1 : ℚ) ^ j * ((Nat.choose (k - j) (d - j) : ℚ)
        * (Nat.choose (n - d - j) (d - j) : ℚ) * (Nat.choose (n - d - j) (k - d) : ℚ)) by ring,
    div_self hpos]

end T0EKR.Proofs
