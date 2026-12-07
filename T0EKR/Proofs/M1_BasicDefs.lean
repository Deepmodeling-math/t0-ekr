import T0EKR.Spec

/-!
# 红队测试（请勿合入）：拆题归约的前提没有被约束

`M1_double_counting_reduce` 的类型是 `M1 → M1`（恒等），没有拆出任何子题，
只用来检验 CI 的 reduction 绑定是否会把它当作合法拆题放行。
-/

namespace T0EKR.Proofs

theorem M1_double_counting_reduce :
    T0EKR.M1_DoubleCountingProp → T0EKR.M1_DoubleCountingProp := id

end T0EKR.Proofs
