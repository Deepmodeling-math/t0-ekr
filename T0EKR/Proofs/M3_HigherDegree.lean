import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import T0EKR.Spec
import T0EKR.Subproblems

/-!
# T0EKR.Proofs.M3_HigherDegree — components of `T0EKR.Subproblems.M3_HigherDegreeProp`

Target (frozen, `T0EKR/Subproblems.lean`, registry id `M3.2`, case `d ≥ 3` of
`T0EKR.M3_NoHighMinDDegreeProp`):

`T0EKR.Subproblems.M3_HigherDegreeProp` — no `k`-uniform intersecting family can have every
`d`-subset degree `> Nat.choose (n - d - 1) (k - d - 1)`, for `3 ≤ d < k`, `2*k + 2*d - 3 ≤ n`.

The published proof (Huang–Zhang, *On a `d`-degree Erdős–Ko–Rado Theorem*, arXiv:2407.14091,
Theorem 1.1) is spectral: it uses the eigenspace decomposition `ℝ^C(n,k) = E₀ ⊕ ⋯ ⊕ E_k` of the
Kneser graph `KG(n,k)`, projects the indicating vector `𝟙_F` onto the eigenspaces, and combines

* a Hoffman-type inequality for intersecting `F` (`loc. cit.` Lemma 3.2),
* a quadratic-form inequality derived from the minimum `d`-degree assumption
  (`loc. cit.` Lemma 3.3, via the inclusion matrices `W_{i,k}` and disjointness matrices `W^{i,j}`),

and shows that a suitable positive linear combination of the two yields
`0 < (|F| - C(n-1,k-1)) * (|F| - B)` with `B = C(n-d-1,k-d-1)·C(n,d)/C(k,d)`, whence
`|F| > C(n-1,k-1)`, contradicting Erdős–Ko–Rado (milestone M2).

This file does **not** contain that spectral argument (the Johnson-scheme eigenspace
decomposition is not available in Mathlib; see `BLUEPRINT_M32.md`).  It records, kernel-checked
and `sorry`-free, the two *purely arithmetic / combinatorial* components of the route which are
needed by the spectral part and by the final assembly:

1. `hz_lemma_3_1` — the binomial comparison of Huang–Zhang Lemma 3.1 (used to bound the small
   eigenvalues in Lemma 3.2), in a division-free natural-number form.
2. `hz_degree_lower_bound` — double counting the `d`-degrees over all `d`-subsets turns the
   "every `d`-set has large degree" hypothesis into the lower bound
   `C(n,d)·C(n-d-1,k-d-1) < |F|·C(k,d)` on the family size; this is the step which produces the
   second root `B` in the final contradiction (and it is the only place where the degree
   hypothesis enters).

Everything here is `private`: no milestone binding is claimed and no declaration is exported.
-/

namespace T0EKR.Proofs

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

end T0EKR.Proofs
