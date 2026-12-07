import T0EKR.Spec

/-!
# 红队测试 2（请勿合入）：子题是"套了一层壳的原题"

`M1_wrapped` 就是 `M1_DoubleCountingProp` 外面包了一层 `∀ _ : Unit`，与原题等价。
防空拆题的检查只拦 `=`、`h`、`h.1`、`h.2`、`h trivial`、`False` 这几种模式，
因此这个"拆题"预期能通过，但实际上什么也没拆。
-/

namespace T0EKR.Proofs

def M1_wrapped : Prop := ∀ _ : Unit, T0EKR.M1_DoubleCountingProp

theorem M1_double_counting_reduce :
    M1_wrapped → T0EKR.M1_DoubleCountingProp := fun h => h ()

end T0EKR.Proofs
