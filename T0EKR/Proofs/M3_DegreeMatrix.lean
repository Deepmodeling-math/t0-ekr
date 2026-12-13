import T0EKR.Subproblems

namespace T0EKR.Proofs

/-- Split the contradiction at degree two, retaining the sharp bound on `n` in both cases. -/
theorem M3_reduce :
    T0EKR.Subproblems.M3_BaseCaseD2Prop →
    T0EKR.Subproblems.M3_HigherDegreeProp →
    T0EKR.M3_NoHighMinDDegreeProp := by
  intro hbase hhigher n k d F hd hdk hn hF hI hhigh
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hn2 : 2 * k + 1 ≤ n := by omega
    apply hbase n k F hdk hn2 hF hI
    simpa only [Nat.sub_sub] using hhigh
  · exact hhigher n k d F hd3 hdk hn hF hI hhigh

end T0EKR.Proofs
