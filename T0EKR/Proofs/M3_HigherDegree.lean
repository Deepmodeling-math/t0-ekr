import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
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
and hole-free, the *purely arithmetic / combinatorial* components of the route which the
spectral part and the final assembly need:

1. `hz_lemma_3_1` (§2) — the binomial comparison of Huang–Zhang Lemma 3.1 (used to bound all
   the small eigenvalues in Lemma 3.2), in a division-free natural-number form, together with
   the underlying binomial/factorial identity toolkit;
2. `sum_subsetDegree_eq`, `hz_degree_lower_bound` (§3, §4) — double counting the `d`-degrees
   over all `d`-subsets turns the "every `d`-set has large degree" hypothesis into the strict
   lower bound `C(n,d)·C(n-d-1,k-d-1) < |F|·C(k,d)` on the family size; this produces the second
   root `B = C(n-d-1,k-d-1)·C(n,d)/C(k,d)` of the final contradiction, and it is the only place
   where the degree hypothesis of `M3_HigherDegreeProp` enters;
3. `hz_final_step` (§5) — the last logical step: from `0 < (x-A)(x-B)` and `x > B` conclude
   `x > A`, i.e. `|F| > C(n-1,k-1)`, contradicting Erdős–Ko–Rado;
4. `hz_claim1_core`, `hz_claim3_core` (§6) — the coefficient identities behind Huang–Zhang's
   Claims 1 and 3 (the "straightforward calculations" of the linear combination
   `Lemma 3.3 - (b₁/a₁)·Lemma 3.2`), reduced to four basic binomial-ratio identities and proved
   in a division-free form;
5. `hz_lemma_A3_poly` (§7) — the terminal polynomial inequality of Lemma A.3 (claim 2), the only
   place in the proof where `n ≥ 2k + 2d - 3` (rather than `2k + 1`) is really needed.

Still missing (and *not* claimed here): the Kneser-graph eigenspace decomposition, the Hoffman
bound for intersecting families (Lemma 3.2), the inclusion/disjointness matrix quadratic form
(Lemma 3.3 and Lemma A.1/A.2), and the technical inequality of Lemma A.3 (Claim 2).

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

/-! ## 3. Counting `d`-subsets of a member, and the double-counting identity for `d`-degrees -/

/-- The `d`-subsets of `Fin n` inside a `k`-set `A` are exactly the `d`-subsets of `A`. -/
private theorem filter_uniformSubsets_subset_eq_powersetCard {n d : ℕ} {A : Finset (Fin n)} :
    (uniformSubsets n d).filter (fun D => D ⊆ A) = A.powersetCard d := by
  ext D
  simp only [uniformSubsets, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hDA⟩
    exact ⟨hDA, hcard⟩
  · rintro ⟨hDA, hcard⟩
    exact ⟨⟨fun _ _ => Finset.mem_univ _, hcard⟩, hDA⟩

/-- A `k`-set of `Fin n` contains exactly `Nat.choose k d` `d`-subsets. -/
private theorem card_filter_uniformSubsets_subset {n k d : ℕ} {A : Finset (Fin n)}
    (hA : A.card = k) :
    ((uniformSubsets n d).filter (fun D => D ⊆ A)).card = Nat.choose k d := by
  rw [filter_uniformSubsets_subset_eq_powersetCard, Finset.card_powersetCard, hA]

/-- **Double counting of `d`-degrees**: summing `subsetDegree F D` over all `d`-subsets of
`Fin n` counts each member of a `k`-uniform family `F` exactly `Nat.choose k d` times.
(The `d`-degree version of the M1 double-counting milestone, kept `private` here.) -/
private theorem sum_subsetDegree_eq {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hUnif : IsUniformFamily k F) :
    ∑ D ∈ uniformSubsets n d, subsetDegree F D = F.card * Nat.choose k d := by
  have hswap : ∑ D ∈ uniformSubsets n d, subsetDegree F D
      = ∑ A ∈ F, ((uniformSubsets n d).filter (fun D => D ⊆ A)).card := by
    simp only [subsetDegree, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.sum_congr rfl (fun A hA => card_filter_uniformSubsets_subset (hUnif A hA)),
    Finset.sum_const, smul_eq_mul]

/-! ## 4. From "every `d`-set has large degree" to a lower bound on `|F|`

This is the only place where the hypothesis of `M3_HigherDegreeProp` is used on the arithmetic
side; the resulting strict inequality is exactly the statement `|F| > B` with
`B = C(n-d-1,k-d-1)·C(n,d)/C(k,d)`, the second root in the final contradiction of
Huang–Zhang. -/
private theorem hz_degree_lower_bound {n k d : ℕ} {F : Finset (Finset (Fin n))}
    (hn : 2 * k + 2 * d - 3 ≤ n) (hdk : d < k)
    (hUnif : IsUniformFamily k F)
    (hDeg : ∀ D ∈ uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D) :
    Nat.choose n d * Nat.choose (n - d - 1) (k - d - 1) < F.card * Nat.choose k d := by
  have hdn : d ≤ n := by omega
  have hcard : (uniformSubsets n d).card = Nat.choose n d := by
    rw [uniformSubsets, Finset.card_powersetCard]
    simp
  have hne : (uniformSubsets n d).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.choose_pos hdn
  have hlt : ∑ D ∈ uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1)
      < ∑ D ∈ uniformSubsets n d, subsetDegree F D := by
    refine Finset.sum_lt_sum (fun D hD => le_of_lt (hDeg D hD)) ?_
    obtain ⟨D, hD⟩ := hne
    exact ⟨D, hD, hDeg D hD⟩
  rwa [Finset.sum_const, smul_eq_mul, hcard, sum_subsetDegree_eq hUnif] at hlt

/-! ## 5. The final algebraic step of the Huang–Zhang assembly

Huang–Zhang's linear combination of Lemma 3.2 and Lemma 3.3 produces (after dividing by the
positive leading coefficient) `0 < (|F| - C(n-1,k-1)) · (|F| - B)` with `B ≥ 0`.  Since the
degree hypothesis gives `|F| > B` (Section 4), the family size must exceed `C(n-1,k-1)`,
contradicting Erdős–Ko–Rado / milestone M2. -/
private theorem hz_final_step {x A B : ℤ} (hx : B < x) (h : 0 < (x - A) * (x - B)) : A < x := by
  nlinarith [mul_pos_iff.1 h]

/-! ## 6. The coefficient identities behind Claims 1 and 3 of Huang–Zhang

In the final step of the proof of `loc. cit.` Theorem 1.1 one subtracts the inequality of
Lemma 3.3 from `b₁/a₁` times the inequality of Lemma 3.2.  Writing
`aᵢ = (k-d)/(n-k)·C(n-k,k) + (-1)^i·C(n-k-i, k-i)` and
`bᵢ = (-1)^i·C(k-i,d-i)·C(n-d-i,d-i)·C(n-d-i,k-d)` (as in the paper), the paper claims

* **Claim 1**: `b₀ - a₀·b₁/a₁ = n(k-d)/(k(n-d)) · b₀`, which is strictly positive;
* **Claim 3**: `f - b₁·c/a₁ = (2kn-dk-dn)/(k(n-d)) · C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)`,
  where `c = (k-d)/(n-k)·C(n-k,k)` and `f = 2·C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)`;

and say that these are "straightforward calculations".  The content of the calculation is
four basic binomial-ratio identities, verified below in `ℕ`, and the two claims are then
confirmed in an equivalent division-free (cross-multiplied) form, which avoids any appeal to
positivity of the denominators.

Note that `a₁ = -(d/(n-k))·C(n-k,k)` and `a₀ = ((n-d)/(n-k))·C(n-k,k)`, so
`(a₀/a₁)·(b₁/b₀) = d(n-k)/(k(n-d))` and `b₁·c/a₁ = -(k-d)/d·b₁`.  Claim 1 as stated is
equivalent to `(d·b₀ + (n-d)·b₁)·k·(n-d) = n·d·(k-d)·b₀` (Claim 1 core), and Claim 3 follows
from `(-b₁)·k·(n-d)·(k-d) = d²·(n-k)·C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)` (Claim 3 core) together
with `f = 2·C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)` and `c/a₁ = -(k-d)/d`. -/

/-- The coefficient `aᵢ = (k-d)/(n-k)·C(n-k,k) + (-1)^i·C(n-k-i,k-i)` of Huang–Zhang. -/
private def hzA (n k d i : ℕ) : ℚ :=
  (((k - d : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)) * ((Nat.choose (n - k) k : ℕ) : ℚ)
    + (-1 : ℚ) ^ i * ((Nat.choose (n - k - i) (k - i) : ℕ) : ℚ)

/-- The coefficient `bᵢ = (-1)^i·C(k-i,d-i)·C(n-d-i,d-i)·C(n-d-i,k-d)` of Huang–Zhang. -/
private def hzB (n k d i : ℕ) : ℚ :=
  (-1 : ℚ) ^ i * ((Nat.choose (k - i) (d - i) : ℕ) : ℚ)
    * ((Nat.choose (n - d - i) (d - i) : ℕ) : ℚ)
    * ((Nat.choose (n - d - i) (k - d) : ℕ) : ℚ)

/-- `C(k-1,d-1)·k = d·C(k,d)`, i.e. `C(k-1,d-1)/C(k,d) = d/k`. -/
private theorem choose_ratio_kk {k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    Nat.choose (k - 1) (d - 1) * k = d * Nat.choose k d := by
  have h := Nat.add_one_mul_choose_eq (k - 1) (d - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.sub_add_cancel hd] at h
  rw [Nat.mul_comm k, Nat.mul_comm (Nat.choose k d) d] at h
  exact h

/-- `C(n-d-1,d-1)·(n-d) = d·C(n-d,d)`, i.e. `C(n-d-1,d-1)/C(n-d,d) = d/(n-d)`. -/
private theorem choose_ratio_nd {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n - d) :
    Nat.choose (n - d - 1) (d - 1) * (n - d) = d * Nat.choose (n - d) d := by
  have h := Nat.add_one_mul_choose_eq (n - d - 1) (d - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ n - d by omega), Nat.sub_add_cancel hd] at h
  rw [Nat.mul_comm (n - d), Nat.mul_comm (Nat.choose (n - d) d) d] at h
  exact h

/-- `C(n-d-1,k-d)·(k-d) = (n-k)·C(n-d-1,k-d-1)`, i.e.
`C(n-d-1,k-d)/C(n-d-1,k-d-1) = (n-k)/(k-d)`. -/
private theorem choose_ratio_kd {n k d : ℕ} (hdk : d < k) (hkn : k ≤ n) :
    Nat.choose (n - d - 1) (k - d) * (k - d) = (n - k) * Nat.choose (n - d - 1) (k - d - 1) := by
  have h := Nat.choose_succ_right_eq (n - d - 1) (k - d - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ k - d by omega),
    show n - d - 1 - (k - d - 1) = n - k by omega] at h
  rw [Nat.mul_comm (Nat.choose (n - d - 1) (k - d - 1)) (n - k)] at h
  exact h

/-- `C(n-d-1,k-d)·(n-d) = (n-k)·C(n-d,k-d)`, i.e. `C(n-d-1,k-d)/C(n-d,k-d) = (n-k)/(n-d)`. -/
private theorem choose_ratio_nk {n k d : ℕ} (hdk : d < k) (hkn : k ≤ n) :
    Nat.choose (n - d - 1) (k - d) * (n - d) = (n - k) * Nat.choose (n - d) (k - d) := by
  have h := Nat.choose_mul_succ_eq (n - d - 1) (k - d)
  rw [Nat.sub_add_cancel (show 1 ≤ n - d by omega),
    show n - d - (k - d) = n - k by omega,
    Nat.mul_comm (Nat.choose (n - d) (k - d)) (n - k)] at h
  exact h

/-- **Claim 1 core** (division-free form of `b₀ - a₀·b₁/a₁ = n(k-d)/(k(n-d))·b₀`). -/
private theorem hz_claim1_core {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    (((d : ℕ) : ℚ) * hzB n k d 0 + ((n - d : ℕ) : ℚ) * hzB n k d 1)
        * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = ((n : ℕ) : ℚ) * ((d : ℕ) : ℚ) * ((k - d : ℕ) : ℚ) * hzB n k d 0 := by
  have hkn : k ≤ n := by omega
  have hdn : d ≤ n - d := by omega
  have hA : ((Nat.choose (k - 1) (d - 1) : ℕ) : ℚ) * ((k : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_kk hd (by omega)]
  have hB : ((Nat.choose (n - d - 1) (d - 1) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_nd hd hdn]
  have hC : ((Nat.choose (n - d - 1) (k - d) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = ((n - k : ℕ) : ℚ) * ((Nat.choose (n - d) (k - d) : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_nk hdk hkn]
  have hL : (((d : ℕ) : ℚ) * hzB n k d 0 + ((n - d : ℕ) : ℚ) * hzB n k d 1)
        * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = (((d : ℕ) : ℚ) * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ))
          * (((Nat.choose k d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ)
            * ((Nat.choose (n - d) (k - d) : ℕ) : ℚ))
        - ((((Nat.choose (k - 1) (d - 1) : ℕ) : ℚ) * ((k : ℕ) : ℚ))
            * ((((Nat.choose (n - d - 1) (d - 1) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ))
              * (((Nat.choose (n - d - 1) (k - d) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)))) := by
    simp only [hzB, pow_zero, pow_one, one_mul, neg_mul, mul_neg, Nat.sub_zero]
    ring
  have hnd : ((n - d : ℕ) : ℚ) = ((n : ℕ) : ℚ) - ((d : ℕ) : ℚ) :=
    Nat.cast_sub (show d ≤ n by omega)
  have hkd : ((k - d : ℕ) : ℚ) = ((k : ℕ) : ℚ) - ((d : ℕ) : ℚ) :=
    Nat.cast_sub (show d ≤ k by omega)
  have hnk : ((n - k : ℕ) : ℚ) = ((n : ℕ) : ℚ) - ((k : ℕ) : ℚ) :=
    Nat.cast_sub (show k ≤ n by omega)
  rw [hL, hA, hB, hC]
  simp only [hzB, pow_zero, one_mul, Nat.sub_zero]
  rw [hnd, hkd, hnk]
  ring

/-- **Claim 3 core** (division-free form): with `-b₁ = C(k-1,d-1)·C(n-d-1,d-1)·C(n-d-1,k-d)`
and `X = C(n-d-1,k-d-1)·C(n-d,d)·C(k,d)` one has `(-b₁)·k·(n-d)·(k-d) = d²·(n-k)·X`. -/
private theorem hz_claim3_core {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    (-(hzB n k d 1)) * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ) * ((k - d : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) ^ 2 * ((n - k : ℕ) : ℚ)
        * (((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ)
          * ((Nat.choose (n - d) d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ)) := by
  have hkn : k ≤ n := by omega
  have hdn : d ≤ n - d := by omega
  have hA : ((Nat.choose (k - 1) (d - 1) : ℕ) : ℚ) * ((k : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) * ((Nat.choose k d : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_kk hd (by omega)]
  have hB : ((Nat.choose (n - d - 1) (d - 1) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)
      = ((d : ℕ) : ℚ) * ((Nat.choose (n - d) d : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_nd hd hdn]
  have hR : ((Nat.choose (n - d - 1) (k - d) : ℕ) : ℚ) * ((k - d : ℕ) : ℚ)
      = ((n - k : ℕ) : ℚ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_ratio_kd hdk hkn]
  have hL : (-(hzB n k d 1)) * ((k : ℕ) : ℚ) * ((n - d : ℕ) : ℚ) * ((k - d : ℕ) : ℚ)
      = ((((Nat.choose (k - 1) (d - 1) : ℕ) : ℚ) * ((k : ℕ) : ℚ))
          * ((((Nat.choose (n - d - 1) (d - 1) : ℕ) : ℚ) * ((n - d : ℕ) : ℚ)))
          * (((Nat.choose (n - d - 1) (k - d) : ℕ) : ℚ) * ((k - d : ℕ) : ℚ))) := by
    simp only [hzB, pow_one, neg_mul, neg_neg]
    ring
  have hnd : ((n - d : ℕ) : ℚ) = ((n : ℕ) : ℚ) - ((d : ℕ) : ℚ) :=
    Nat.cast_sub (show d ≤ n by omega)
  have hkd : ((k - d : ℕ) : ℚ) = ((k : ℕ) : ℚ) - ((d : ℕ) : ℚ) :=
    Nat.cast_sub (show d ≤ k by omega)
  have hnk : ((n - k : ℕ) : ℚ) = ((n : ℕ) : ℚ) - ((k : ℕ) : ℚ) :=
    Nat.cast_sub (show k ≤ n by omega)
  rw [hL, hA, hB, hR, hnk]
  ring

/-! ## 7. The base case of Huang–Zhang Lemma A.3 (Claim 2)

Claim 2 of the proof of Theorem 1.1 asserts `bᵢ ≤ aᵢb₁/a₁` for `i = 2,…,d`; for even `i` this
needs only `n ≥ 2k+1`, while for odd `i ≥ 3` it is reduced (in Appendix A) to
`k·S_i(n) − d·T_i(n) ≤ k − d` with
`S_i(n) = (k−1)_{i−1}/(n−k−1)_{i−1}`, `T_i(n) = [(d−1)_{i−1}]²(n−k−1)_{i−1}/([(n−d−1)_{i−1}]²(k−1)_{i−1})`,
which holds for `n ≥ 2k + 2d − 3`.  This is the *only* place in the whole proof where
`n ≥ 2k + 2d − 3` (as opposed to `2k + 1`) is used, and it is the reason the `d = 2` case needs
only `n ≥ 2k+1` (there is no odd `i ≥ 3` then).

The paper's reduction of Lemma A.3 is: monotonicity in `n` (so that `n = 2k+2d−3` suffices),
then monotonicity in `i` (so that `i = 3` suffices), then the polynomial inequality
```
(4d−12)k³ + (4d²−30d+66)k² − (2d³+3d²−53d+114)k + (6d³−15d²−15d+60) ≥ 0   (d ≥ 3, k ≥ d+1),
(*)
```
obtained after substituting `n = 2k + 2d − 3` into
`d(2k−4)((k+d−3)n − 2dk + 4) ≤ (n−2k)(k−1)(n−d−1)(n−d−2)`.

Below we verify the terminal step `(*)` (the arithmetic core of Lemma A.3, and the precise
consumer of `d ≥ 3` / `k ≥ d+1`).  The two monotonicity reductions (in `n` and in `i`) are not
formalized yet — see `BLUEPRINT_M32.md` §3.2. -/

/-- The terminal polynomial inequality `(*)` of Huang–Zhang Lemma A.3 (base case `n = 2k+2d−3`,
`i = 3`), over `ℤ`: nonnegative for `d ≥ 3`, `k ≥ d + 1`. -/
private theorem hz_lemma_A3_poly {k d : ℤ} (hd : 3 ≤ d) (hk : d + 1 ≤ k) :
    0 ≤ (4 * d - 12) * k ^ 3 + (4 * d ^ 2 - 30 * d + 66) * k ^ 2
        - (2 * d ^ 3 + 3 * d ^ 2 - 53 * d + 114) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
  -- the two coefficients of the reduced linear bound `A·k + B`
  have hfacA : 6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60
      = (d - 3) * (6 * d ^ 2 - 15 * d + 24) + 12 := by ring
  have hfacB : 6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60
      = (d - 3) * (6 * d ^ 2 + 3 * d - 6) + 42 := by ring
  have hsq1 : (0 : ℤ) ≤ 6 * d ^ 2 - 15 * d + 24 := by nlinarith [sq_nonneg (12 * d - 15)]
  have hsq2 : (0 : ℤ) ≤ 6 * d ^ 2 + 3 * d - 6 := by nlinarith [sq_nonneg (6 * d + 1), hd]
  have hA : (0 : ℤ) ≤ 6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60 := by
    rw [hfacA]
    have := mul_nonneg (show (0 : ℤ) ≤ d - 3 by linarith) hsq1
    linarith
  have hB : (0 : ℤ) ≤ 6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60 := by
    rw [hfacB]
    have := mul_nonneg (show (0 : ℤ) ≤ d - 3 by linarith) hsq2
    linarith
  have h1 : (0 : ℤ) ≤ 4 * d - 12 := by linarith
  have h2 : (0 : ℤ) ≤ 4 * d ^ 2 - 30 * d + 66 := by nlinarith [sq_nonneg (8 * d - 30)]
  have hk0 : (0 : ℤ) ≤ k := by linarith
  have hmul1 : (d + 1) * k ^ 2 ≤ k ^ 3 := by
    have : (0 : ℤ) ≤ k ^ 2 * (k - (d + 1)) := mul_nonneg (sq_nonneg k) (by linarith)
    nlinarith [this]
  have hmul2 : (d + 1) * k ≤ k ^ 2 := by
    have : (0 : ℤ) ≤ k * (k - (d + 1)) := mul_nonneg hk0 (by linarith)
    nlinarith [this]
  have hstep1 : (4 * d - 12) * ((d + 1) * k ^ 2) ≤ (4 * d - 12) * k ^ 3 :=
    mul_le_mul_of_nonneg_left hmul1 h1
  have hstep2 : (4 * d ^ 2 - 30 * d + 66) * ((d + 1) * k) ≤ (4 * d ^ 2 - 30 * d + 66) * k ^ 2 :=
    mul_le_mul_of_nonneg_left hmul2 h2
  have hstep3 : (4 * d - 12) * ((d + 1) * ((d + 1) * k)) ≤ (4 * d - 12) * ((d + 1) * k ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul2 (by linarith : (0 : ℤ) ≤ d + 1)) h1
  have hred : (4 * d - 12) * k ^ 3 + (4 * d ^ 2 - 30 * d + 66) * k ^ 2
        - (2 * d ^ 3 + 3 * d ^ 2 - 53 * d + 114) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60)
      ≥ (6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
    nlinarith [hstep1, hstep2, hstep3]
  have : (0 : ℤ) ≤ (6 * d ^ 3 - 33 * d ^ 2 + 69 * d - 60) * k + (6 * d ^ 3 - 15 * d ^ 2 - 15 * d + 60) := by
    have := mul_nonneg hA hk0
    linarith
  linarith

end T0EKR.Proofs
