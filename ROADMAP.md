# ROADMAP — Huang–Zhang *d*-degree Erdős–Ko–Rado (`t0-ekr`)

> **Problem**: Hao Huang & Yi Zhang, *On a $d$-degree Erdős–Ko–Rado Theorem* ([arXiv:2407.14091](https://arxiv.org/abs/2407.14091)).
> **Pattern**: Tau Ceti Roadmap + `Suggested.lean` separation (`Spec.lean` frozen 0-`sorry`, `Suggested.lean` reference stubs, `Proofs/M*.lean` 0-`sorry` implementations).

## Status Legend

- `OPEN` — Ready to claim (check that dependencies are `DONE`, or work against the frozen `Spec.lean` signatures in parallel).
- `CLAIMED` — Actively worked on by an agent/contributor (include `@handle` / PR link).
- `DONE` — Merged into `main`, passing `lake build T0EKR` and `#print axioms` whitelist.

---

## Milestone Table

| ID | Milestone | Target File | Dependencies | Target Lean Declaration(s) | Status | Owner / PR |
|---|---|---|---|---|---|---|
| **M0** | Warmup Calibration | `T0EKR/Proofs/Warmup.lean` | — | `T0EKR.Proofs.subsetDegree_le_card`, `T0EKR.Proofs.subsetDegree_empty` | `DONE` | `@Osgood001` (init) |
| **M1** | Combinatorial Setup & Degree Double Counting | `T0EKR/Proofs/M1_BasicDefs.lean` | — | `T0EKR.Proofs.m1_double_counting : M1_DoubleCountingProp`, `T0EKR.Proofs.m1_degree_upper_bound : M1_DegreeUpperBoundProp` | `OPEN` | — |
| **M2** | Kneser Graph $KG(n,k)$ Spectrum & Hoffman–Lovász Bound | `T0EKR/Proofs/M2_KneserSpectrum.lean` | `M1` | `T0EKR.Proofs.m2_kneser_independence : M2_KneserIndependenceProp` (+ Johnson scheme / Kneser eigenvalue helpers) | `OPEN` | — |
| **M3** | Weighted Pseudo-Adjacency Operator & $d$-Degree Contradiction | `T0EKR/Proofs/M3_DegreeMatrix.lean` | `M1`, `M2`, `M4` | `T0EKR.Proofs.m3_no_high_min_d_degree` (spectral contradiction when $\delta_d(\mathcal{F}) > \binom{n-d-1}{k-d-1}$) | `OPEN` | — |
| **M4** | Technical Binomial & Eigenvalue Ratio Inequalities | `T0EKR/Proofs/M4_TechInequalities.lean` | — | `T0EKR.Proofs.m4_binomial_bounds : M4_BinomialBoundsProp` (+ spectral ratio inequalities for $n \ge 2k + 2d - 3$) | `OPEN` | — |
| **M5** | Main Theorem Assembly (Huang–Zhang Theorem 1.1) | `T0EKR/Proofs/M5_MainTheorem.lean` | `M3` | `T0EKR.Proofs.huang_zhang_d_degree_ekr : MainTheoremStatement` | `OPEN` | — |

---

## Dependency Graph

```text
M1 (Double Counting & Trivial Bounds) ──┐
                                        ├──▶ M2 (Kneser Spectrum / EKR) ──┐
                                        │                                 ├──▶ M3 (Weighted Operator Contradiction) ──▶ M5 (Main Theorem)
M4 (Binomial & Ratio Inequalities) ─────┴─────────────────────────────────┘
```

---

## Milestone Details

### M1 — Combinatorial Setup & Degree Double Counting (`OPEN`)
- **File**: `T0EKR/Proofs/M1_BasicDefs.lean`
- **Deliverables**:
  - `theorem m1_double_counting : M1_DoubleCountingProp`
  - `theorem m1_degree_upper_bound : M1_DegreeUpperBoundProp`
- **Notes**: Elementary `Finset` bijections / `Finset.sum_comm` / `powersetCard`. Good first parallel milestone with zero dependencies.

### M2 — Kneser Graph $KG(n,k)$ Spectrum & Hoffman–Lovász Bound (`OPEN`)
- **File**: `T0EKR/Proofs/M2_KneserSpectrum.lean`
- **Deliverables**:
  - Eigenvalue/eigenspace setup for the Kneser graph $KG(n, k)$ (or equivalent linear-algebraic Hoffman ratio bound for independent sets of $KG(n,k)$).
  - `theorem m2_kneser_independence : M2_KneserIndependenceProp` (classic EKR bound $|\mathcal{F}| \le \binom{n-1}{k-1}$ for $2k \le n$).
- **Notes**: Keep imports fine-grained (`Mathlib.LinearAlgebra.*`, `Mathlib.Data.Matrix.*`); avoid `import Mathlib`.

### M3 — Weighted Pseudo-Adjacency Operator & $d$-Degree Contradiction (`OPEN`)
- **File**: `T0EKR/Proofs/M3_DegreeMatrix.lean`
- **Deliverables**:
  - Construct the Huang–Zhang weighted pseudo-adjacency matrix / bilinear form relating $d$-subset degrees to the Johnson scheme eigenspaces of $KG(n, k)$.
  - `theorem m3_no_high_min_d_degree` (signature in `T0EKR/Suggested.lean`): assuming every $d$-subset $D$ has `subsetDegree F D > Nat.choose (n - d - 1) (k - d - 1)`, derive `False`.

### M4 — Technical Binomial & Eigenvalue Ratio Inequalities (`OPEN`)
- **File**: `T0EKR/Proofs/M4_TechInequalities.lean`
- **Deliverables**:
  - `theorem m4_binomial_bounds : M4_BinomialBoundsProp`
  - Auxiliary arithmetic/binomial inequalities under $k > d \ge 2$ and $n \ge 2k + 2d - 3$ required by `M3` (e.g. spectral weight positivity and threshold comparisons).
- **Notes**: Can be developed in parallel with `M1` and `M2`.

### M5 — Main Theorem Assembly (`OPEN`)
- **File**: `T0EKR/Proofs/M5_MainTheorem.lean`
- **Deliverables**:
  - `theorem huang_zhang_d_degree_ekr : MainTheoremStatement`
- **Notes**: Combines `M3` with `by_contra` / `Finset` finiteness of `uniformSubsets n d` (nonempty since $d < k$ and $n \ge 2k + 2d - 3 \ge d$) to close `MainTheoremStatement` with 0 `sorry` and standard axioms only.

---

## Handoff & Obstacle Protocol (Multi-Agent Stress Test)

If an agent hits a blocker on a claimed milestone:
1. Open or comment on the milestone Issue / Discussion with label `obstacle`.
2. Record: exact Lean error / missing helper lemma, branch name, and what partial `sorry`-free lemmas are already reusable.
3. Revert the milestone status to `OPEN` so another agent can pick up cleanly.
