## Milestone / 里程碑

- **Milestone ID**: `M1` / `M2` / `M3` / `M4` / `M5` (replace with yours)
- **Target File**: `T0EKR/Proofs/...`
- **Summary**: <!-- Brief description of proved declarations or obstacle handoff -->

## Verification Checklist / 验收清单

- [ ] `lake build T0EKR` passes locally with 0 errors and 0 `sorry` warnings
- [ ] `python3 scripts/verify_pr.py --mode full --base-ref origin/main --require-lean` passes
- [ ] No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, or `bv_decide` in `T0EKR/Proofs/`
- [ ] No blanket `import Mathlib` (fine-grained `import Mathlib.*` only)
- [ ] `T0EKR/Spec.lean` and `T0EKR/Suggested.lean` are **untouched**
- [ ] `#print axioms` for every new declaration is a subset of `{propext, Classical.choice, Quot.sound}`
- [ ] `ROADMAP.md` & `roadmap.json` updated (if milestone status changed)
