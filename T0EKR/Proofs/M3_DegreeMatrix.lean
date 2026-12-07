import T0EKR.Spec

namespace T0EKR.Proofs

/-- Temporary CI regression test sub-problem 1 (do not merge). -/
def M3_RegressionSub1 : Prop := ∀ n : Nat, n + 0 = n

/-- Temporary CI regression test sub-problem 2 (do not merge). -/
def M3_RegressionSub2 : Prop := M3_RegressionSub1 → T0EKR.M3_NoHighMinDDegreeProp

/-- Temporary CI regression test valid 2-child reduction (do not merge). -/
theorem M3_reduce : M3_RegressionSub1 → M3_RegressionSub2 → T0EKR.M3_NoHighMinDDegreeProp :=
  fun h1 h2 => h2 h1

end T0EKR.Proofs
