import T0EKR.Spec
import T0EKR.Subproblems
import T0EKR.Proofs.Warmup
import T0EKR.Proofs.M4_TechInequalities

/-!
# T0EKR: Huang–Zhang d-degree Erdős–Ko–Rado (T0 Calibration)

Root module of the verified library.
Only `T0EKR.Spec` (frozen, `sorry`-free definitions and theorem propositions),
`T0EKR.Subproblems` (maintainer-protected decomposition subproblems), and
verified `sorry`-free modules under `T0EKR.Proofs.*` may be imported here.
`T0EKR.Suggested` is intentionally NOT imported so `lake build T0EKR` stays 0-`sorry`.
-/
