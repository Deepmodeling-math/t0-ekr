import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic

/-!
# T0EKR.Spec — Frozen Specification (DO NOT MODIFY IN PROOF PRs)

Target problem: **Huang–Zhang d-degree Erdős–Ko–Rado Theorem** (arXiv:2407.14091, Theorem 1.1).

> For integers `k > d ≥ 2` and `n ≥ 2k + 2d - 3`, and any `k`-uniform intersecting family `F`
> of subsets of `[n]`, there exists a `d`-subset `D ⊆ [n]` contained in at most
> `Nat.choose (n - d - 1) (k - d - 1)` subsets of `F`.

This file contains ONLY `sorry`-free definitions and proposition types.
PRs proving milestones must live in `T0EKR/Proofs/` and MUST NOT modify this file.
-/

namespace T0EKR

/-- A family `F` of subsets of `Fin n` is `k`-uniform if every `A ∈ F` has cardinality `k`. -/
def IsUniformFamily {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, A.card = k

/-- A family `F` of subsets of `Fin n` is intersecting if any two members share an element. -/
def IsIntersecting {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

/-- The degree of a subset `D ⊆ Fin n` in `F`: the number of `A ∈ F` such that `D ⊆ A`. -/
def subsetDegree {n : ℕ} (F : Finset (Finset (Fin n))) (D : Finset (Fin n)) : ℕ :=
  (F.filter (fun A => D ⊆ A)).card

/-- The collection of all `r`-element subsets of `Fin n`. -/
def uniformSubsets (n r : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard r

/-- The Kneser adjacency relation on `Finset (Fin n)`: two subsets are adjacent iff disjoint. -/
def IsDisjointPair {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  Disjoint A B

/--
**M1 Target Prop (Double Counting)**:
Summing `subsetDegree F D` over all `d`-subsets `D` of `Fin n` counts each `A ∈ F`
(of size `k`) exactly `Nat.choose k d` times.
-/
def M1_DoubleCountingProp : Prop :=
  ∀ (n k d : ℕ) (F : Finset (Finset (Fin n))),
    IsUniformFamily k F →
    ∑ D ∈ uniformSubsets n d, subsetDegree F D = F.card * Nat.choose k d

/--
**M1 Target Prop (Trivial Degree Upper Bound)**:
For any `k`-uniform family `F` and any `d`-subset `D`, `subsetDegree F D ≤ Nat.choose (n - d) (k - d)`.
-/
def M1_DegreeUpperBoundProp : Prop :=
  ∀ (n k d : ℕ) (F : Finset (Finset (Fin n))) (D : Finset (Fin n)),
    IsUniformFamily k F →
    D.card = d →
    subsetDegree F D ≤ Nat.choose (n - d) (k - d)

/--
**M2 Target Prop (Classic EKR / Kneser Independence Bound)**:
Any `k`-uniform intersecting family `F` on `Fin n` with `2 * k ≤ n` has size at most
`Nat.choose (n - 1) (k - 1)` (provable via the Hoffman–Lovász spectral bound on `KG(n, k)`).
-/
def M2_KneserIndependenceProp : Prop :=
  ∀ (n k : ℕ) (F : Finset (Finset (Fin n))),
    1 ≤ k →
    2 * k ≤ n →
    IsUniformFamily k F →
    IsIntersecting F →
    F.card ≤ Nat.choose (n - 1) (k - 1)

/--
**M3 Target Prop (No High Minimum `d`-Degree Contradiction)**:
Under `2 ≤ d`, `d < k`, and `2 * k + 2 * d - 3 ≤ n`, no `k`-uniform intersecting family `F`
can have `subsetDegree F D > Nat.choose (n - d - 1) (k - d - 1)` for every `d`-subset `D`.
-/
def M3_NoHighMinDDegreeProp : Prop :=
  ∀ (n k d : ℕ) (F : Finset (Finset (Fin n))),
    2 ≤ d →
    d < k →
    2 * k + 2 * d - 3 ≤ n →
    IsUniformFamily k F →
    IsIntersecting F →
    (∀ D ∈ uniformSubsets n d, Nat.choose (n - d - 1) (k - d - 1) < subsetDegree F D) →
    False

/--
**M4 Target Prop (Key Binomial Monotonicity / Ratio Bound)**:
Under `2 ≤ d`, `d < k`, and `2 * k + 2 * d - 3 ≤ n`, the star threshold
`Nat.choose (n - d - 1) (k - d - 1)` is strictly positive and bounded by `Nat.choose (n - d) (k - d)`.
-/
def M4_BinomialBoundsProp : Prop :=
  ∀ (n k d : ℕ),
    2 ≤ d →
    d < k →
    2 * k + 2 * d - 3 ≤ n →
    0 < Nat.choose (n - d - 1) (k - d - 1) ∧
    Nat.choose (n - d - 1) (k - d - 1) ≤ Nat.choose (n - d) (k - d)

/--
**M5 Main Theorem Statement (Huang–Zhang, arXiv:2407.14091, Theorem 1.1)**:
For integers `k > d ≥ 2` and `n ≥ 2k + 2d - 3`, every `k`-uniform intersecting family `F`
of subsets of `Fin n` admits a `d`-subset `D` of `Fin n` with
`subsetDegree F D ≤ Nat.choose (n - d - 1) (k - d - 1)`.
-/
def MainTheoremStatement : Prop :=
  ∀ (n k d : ℕ) (F : Finset (Finset (Fin n))),
    2 ≤ d →
    d < k →
    2 * k + 2 * d - 3 ≤ n →
    IsUniformFamily k F →
    IsIntersecting F →
    ∃ D : Finset (Fin n), D.card = d ∧ subsetDegree F D ≤ Nat.choose (n - d - 1) (k - d - 1)

end T0EKR
