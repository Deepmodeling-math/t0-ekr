# ROADMAP — Huang–Zhang *d*-degree Erdős–Ko–Rado (`t0-ekr`)

> **Problem**: Hao Huang & Yi Zhang, *On a $d$-degree Erdős–Ko–Rado Theorem* ([arXiv:2407.14091](https://arxiv.org/abs/2407.14091)).
> **Pattern**: Tau Ceti Roadmap + `Suggested.lean` separation (`Spec.lean` frozen 0-`sorry`, `Suggested.lean` reference stubs, `Proofs/M*.lean` 0-`sorry` implementations).

## Status Legend

- `OPEN` — Ready to claim (work against frozen `Spec.lean` signatures in parallel).
- `CLAIMED` — Actively worked on by an agent/contributor (include `@handle` / PR link).
- `DONE` — Merged into `main`, passing `lake build T0EKR`, milestone `example` binding, and `#print axioms` whitelist.

---

## Milestone Table

| ID | Milestone | Target File | Dependencies | Target Prop (`T0EKR.Spec`) | Proof Decl (`T0EKR.Proofs`) | Reduction Decl | Status |
|---|---|---|---|---|---|---|---|
| **M0** | Warmup Calibration | `T0EKR/Proofs/Warmup.lean` | — | Warmup props | `subsetDegree_le_card`, `subsetDegree_empty` | — | `DONE` |
| **M1** | Combinatorial Setup & Degree Double Counting | `T0EKR/Proofs/M1_BasicDefs.lean` | — | `M1_DoubleCountingProp`, `M1_DegreeUpperBoundProp` | `m1_double_counting`, `m1_degree_upper_bound` | `M1_double_counting_reduce`, `M1_degree_upper_bound_reduce` | `OPEN` |
| **M2** | Kneser Graph $KG(n,k)$ Spectrum & Hoffman–Lovász Bound | `T0EKR/Proofs/M2_KneserSpectrum.lean` | `M1` | `M2_KneserIndependenceProp` | `m2_kneser_independence` (or `m2`) | `M2_reduce` | `OPEN` |
| **M3** | Weighted Pseudo-Adjacency Operator & $d$-Degree Contradiction | `T0EKR/Proofs/M3_DegreeMatrix.lean` | `M1`, `M2`, `M4` | `M3_NoHighMinDDegreeProp` | `m3_no_high_min_d_degree` (or `m3`) | `M3_reduce` | `OPEN` |
| **M4** | Technical Binomial & Eigenvalue Ratio Inequalities | `T0EKR/Proofs/M4_TechInequalities.lean` | — | `M4_BinomialBoundsProp` | `m4_binomial_bounds` (or `m4`) | `M4_reduce` | `DONE` |
| **M5** | Main Theorem Assembly (Huang–Zhang Theorem 1.1) | `T0EKR/Proofs/M5_MainTheorem.lean` | `M3` | `MainTheoremStatement` | `huang_zhang_d_degree_ekr` (or `m5`) | `M5_reduce` | `OPEN` |

---

## Dependency Graph

```text
M1 (Double Counting & Trivial Bounds) ──┐
                                        ├──▶ M2 (Kneser Spectrum / EKR) ──┐
                                        │                                 ├──▶ M3 (Weighted Operator Contradiction) ──▶ M5 (Main Theorem)
M4 (Binomial & Ratio Inequalities) ─────┴─────────────────────────────────┘
```

---

## Milestone Binding & Decomposition Protocol

1. **Direct Milestone Proof**: Implement the canonical proof declaration in `T0EKR/Proofs/<Target>.lean`. CI automatically compiles `example : <TargetProp> := <ProofDecl>` and checks `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
2. **Problem Decomposition / Reduction (`Mx_reduce`)**: To decompose a milestone `Mx` into sub-problems without `sorry` or custom axioms, use **maintainer-registered sub-problem propositions** from the protected registry `T0EKR/Subproblems.lean` + `scripts/subproblems.json` (or authorized upstream `T0EKR/Spec.lean` targets):
   ```lean
   import T0EKR.Spec
   import T0EKR.Subproblems

   namespace T0EKR.Proofs
   theorem M3_reduce :
       T0EKR.Subproblems.M3_BaseCaseD2Prop →
       T0EKR.Subproblems.M3_HigherDegreeProp →
       T0EKR.M3_NoHighMinDDegreeProp := by
     ...
   end T0EKR.Proofs
   ```
   and register its non-empty `children` list in `roadmap.json` under the milestone's `reductions` field:
   ```json
   "reductions": [
     {
       "decl": "T0EKR.Proofs.M3_reduce",
       "children": [
         "T0EKR.Subproblems.M3_BaseCaseD2Prop",
         "T0EKR.Subproblems.M3_HigherDegreeProp"
       ]
     }
   ]
   ```
   **P1 Anti-Cheat Policy**: Proof/reduction PRs MUST NOT define ad-hoc or wrapped sub-problem `Prop`s in `T0EKR/Proofs/` and list them as reduction `children`. Every child must be pre-registered in `scripts/subproblems.json` (SHA-256 locked in `scripts/spec_checksums.json`) and definitionally verified (`rfl`) in Lean 4 against `T0EKR/Subproblems.lean` (or `T0EKR/Spec.lean`). To propose new sub-problems, open an Issue or proposal PR for maintainer review and checksum registration.
3. **Protected Infrastructure**: Proof PRs may only add/edit files under `T0EKR/Proofs/` (and status/reductions in `roadmap.json`). Do NOT modify `T0EKR.lean`, `T0EKR/Spec.lean`, `T0EKR/Subproblems.lean`, `T0EKR/Suggested.lean`, `scripts/` (including `scripts/subproblems.json`), `.github/`, `lakefile.toml`, `lean-toolchain`, or `lake-manifest.json`.

---

## Handoff & Obstacle Protocol (Multi-Agent Stress Test)

If an agent hits a blocker on a claimed milestone:
1. Open or comment on the milestone Issue / Discussion with label `obstacle`.
2. Record: exact Lean error / missing helper lemma, branch name, and what partial `sorry`-free lemmas are already reusable.
3. Revert the milestone status to `OPEN` so another agent can pick up cleanly.
