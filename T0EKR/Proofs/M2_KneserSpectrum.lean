import T0EKR.Spec
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# T0EKR.Proofs.M2_KneserSpectrum — Verified Milestone M2 (0 `sorry`)

Proves `T0EKR.M2_KneserIndependenceProp`: every `k`-uniform intersecting family `F` of subsets
of `Fin n` with `1 ≤ k` and `2 * k ≤ n` satisfies `F.card ≤ Nat.choose (n - 1) (k - 1)`.

This is the classic Erdős–Ko–Rado bound (`KG(n, k)` independence number).  We obtain it from the
kernel-checked Mathlib theorem `Finset.erdos_ko_rado`, which proves exactly this statement by the
Kruskal–Katona / Lovász shadow argument (the discrete counterpart of the Hoffman–Lovász spectral
bound on `KG(n, k)`), after translating the spec predicates `IsUniformFamily` / `IsIntersecting`
into their `Set.Sized` / `Set.Intersecting` counterparts.
-/

namespace T0EKR.Proofs

/-- Verified proof of Milestone M2 (`M2_KneserIndependenceProp`) with zero `sorry`. -/
theorem m2_kneser_independence : M2_KneserIndependenceProp := by
  intro n k F _hk hn hUnif hInt
  -- The spec's uniformity predicate is Mathlib's `Set.Sized k` on the coerced family.
  have hSized : (F : Set (Finset (Fin n))).Sized k := hUnif
  -- The spec's intersecting predicate is Mathlib's `Set.Intersecting` on the coerced family.
  have hInter : (F : Set (Finset (Fin n))).Intersecting := by
    intro A hA B hB
    exact Finset.not_disjoint_iff_nonempty_inter.2 (hInt A hA B hB)
  -- `2 * k ≤ n` gives the hypothesis `k ≤ n / 2` required by Erdős–Ko–Rado.
  have hkn : k ≤ n / 2 := (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_comm]; exact hn)
  exact Finset.erdos_ko_rado hInter hSized hkn

/-- Alias of `m2_kneser_independence` (roadmap proof alias `T0EKR.Proofs.m2`). -/
theorem m2 : M2_KneserIndependenceProp := m2_kneser_independence

end T0EKR.Proofs
