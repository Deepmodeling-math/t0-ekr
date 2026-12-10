import T0EKR.Spec
import T0EKR.Subproblems

/-!
# T0EKR.Proofs.M3_Assembly — Decomposition / Assembly Layer for M3 and M5

This file contains **no new public declaration**: only anonymous `example`s. They are the
exact shapes that `roadmap.json` (and `scripts/subproblems.json`) expect for the future
reduction bindings `T0EKR.Proofs.M3_reduce` and `T0EKR.Proofs.M5_reduce`, so that the moment
the kernel proofs of the two registered M3 subproblems land, the reductions can be turned
into named declarations without any further statement-level work.

Registry facts used here (all read-only):

* `T0EKR.Subproblems.M3_BaseCaseD2Prop`  — id `M3.1`, target `T0EKR.M3_NoHighMinDDegreeProp`
* `T0EKR.Subproblems.M3_HigherDegreeProp` — id `M3.2`, target `T0EKR.M3_NoHighMinDDegreeProp`
* `T0EKR.M3_NoHighMinDDegreeProp`          — id `M5.up.M3`, target `T0EKR.MainTheoremStatement`

## What is assembled here

### (A) M3 — `T0EKR.Proofs.M3_reduce`  (two registered children)

```
example :
    T0EKR.Subproblems.M3_BaseCaseD2Prop →
    T0EKR.Subproblems.M3_HigherDegreeProp →
    T0EKR.M3_NoHighMinDDegreeProp
```

Naive case split on the target hypotheses `2 ≤ d`, `d < k`, `2*k + 2*d - 3 ≤ n`:

* `d = 2` branch → `M3_BaseCaseD2Prop`, needs `2 < k` (from `d < k`) and `2*k + 1 ≤ n`
  (from `2*k + 2*2 - 3 ≤ n`, i.e. `2*k + 1 ≤ n`); the degree hypothesis is restated from
  `Nat.choose (n - 2 - 1) (k - 2 - 1)` to `Nat.choose (n - 3) (k - 3)` (the two are equal,
  proved by `omega`).
* `3 ≤ d` branch → `M3_HigherDegreeProp`; here `3 ≤ d` follows from `2 ≤ d` and `d ≠ 2`
  (`omega`), and both extra hypotheses `d < k`, `2*k + 2*d - 3 ≤ n` are already target
  hypotheses, and the degree hypothesis matches verbatim.

No arithmetic gap: every extra hypothesis of both children is derived from the target
hypotheses only, with `omega`.

### (B) M5 — `T0EKR.Proofs.M5_reduce`  (one authorized upstream child `T0EKR.M3_NoHighMinDDegreeProp`)

```
example :
    T0EKR.M3_NoHighMinDDegreeProp →
    T0EKR.MainTheoremStatement
```

`MainTheoremStatement` is the **contrapositive-shaped existence statement** of
`M3_NoHighMinDDegreeProp`: assume no `d`-subset `D` with `subsetDegree F D ≤ Nat.choose (n-d-1) (k-d-1)`;
then every `D` of cardinality `d` has degree strictly above the threshold; converting
`D.card = d` into membership `D ∈ uniformSubsets n d` uses `Finset.mem_powersetCard`; apply
M3 to contradict. This is purely statement-level, uses only classical logic, and needs
neither M1, M2 nor the binomial-bound milestone M4.

### (C) End-to-end chain for the roadmap (children of M3 → Theorem 1.1)

```
example :
    T0EKR.Subproblems.M3_BaseCaseD2Prop →
    T0EKR.Subproblems.M3_HigherDegreeProp →
    T0EKR.MainTheoremStatement
```

## What is still missing before `roadmap.json` can be flipped to `DONE`

The reduction *glue* below is complete and kernel-checked. What is missing is only the
**content** of the two children — M3.1 and M3.2 are still `OPEN` in the registry:

1. `T0EKR.Subproblems.M3_BaseCaseD2Prop` (M3.1, base case `d = 2`, `k > 2`, `n ≥ 2k + 1`):
   no kernel proof yet. Per `docs/obstruction-map.json` (OBS-T0-01) this case is genuinely
   sharp at `(n,k,d) = (6,3,2)`, so any argument using only `n ≥ 2k` is refuted; the proof
   must actually use `n ≥ 2k + 1` (`n ≥ 2k + 2d - 3` with `d = 2`).
2. `T0EKR.Subproblems.M3_HigherDegreeProp` (M3.2, higher degree `3 ≤ d < k`): no kernel
   proof yet; this is the `key_bottleneck` of the blueprint (Johnson-scheme eigenspaces +
   weighted pseudo-adjacency operator + the eigenvalue-ratio lemma citing M4).

Because the M3 *binding* `T0EKR.Proofs.m3_no_high_min_d_degree` (and M5's
`T0EKR.Proofs.huang_zhang_d_degree_ekr`) is a **direct proof declaration**, marking the
milestone `DONE` requires an actual term of the target proposition, not just a registered
reduction. Concretely, once both children have named proofs (say `m3_base_case_d2` and
`m3_higher_degree` in `T0EKR/Proofs/`), the sanctioned route is:

* add `T0EKR/Proofs/M3_DegreeMatrix.lean` with the public declaration
  `T0EKR.Proofs.m3_no_high_min_d_degree : T0EKR.M3_NoHighMinDDegreeProp` obtained by
  applying exactly the anonymous `example` (A) above to those two proofs, and set
  `milestones[M3].status = "DONE"`; or, if maintainers prefer the reduction interface,
  name the term `T0EKR.Proofs.M3_reduce` and register
  `reductions: [{"decl": "T0EKR.Proofs.M3_reduce", "children":
  ["T0EKR.Subproblems.M3_BaseCaseD2Prop", "T0EKR.Subproblems.M3_HigherDegreeProp"]}]`
  in `roadmap.json` (both children are already checksum-registered in
  `scripts/subproblems.json`).
* for M5, name the term of `example` (B) as `T0EKR.Proofs.M5_reduce` and register
  `children: ["T0EKR.M3_NoHighMinDDegreeProp"]`
  (registry id `M5.up.M3`), or reuse it directly as the body of
  `T0EKR.Proofs.huang_zhang_d_degree_ekr`.

Note (interface discipline): the reduction names above must **not** be introduced as
public declarations until `T0EKR/Proofs/M3_DegreeMatrix.lean` /
`T0EKR/Proofs/M5_MainTheorem.lean` are ready, because the anti-cheat gate rejects any
`*_reduce` name that is not registered in `roadmap.json` with a non-empty `children` list.
-/

namespace T0EKR.Proofs

/-- **(A)** M3 decomposition assembly (shape of `T0EKR.Proofs.M3_reduce`):
`M3.1` (`d = 2` base case) + `M3.2` (`d ≥ 3` higher degree) ⟹ `M3_NoHighMinDDegreeProp`.
Every additional hypothesis of each child is derived from the target hypotheses by `omega`,
so there is no arithmetic gap. Kernel-checked; anonymous (introduces no public name). -/
example :
    T0EKR.Subproblems.M3_BaseCaseD2Prop →
    T0EKR.Subproblems.M3_HigherDegreeProp →
    T0EKR.M3_NoHighMinDDegreeProp := by
  intro hBase hHigher n k d F h2d hdk hn hUnif hInt hdeg
  by_cases hd : d = 2
  · -- base case `d = 2`: `2 < k` and `2*k + 1 ≤ n` follow from the target hypotheses
    subst hd
    refine hBase n k F (by omega) (by omega) hUnif hInt ?_
    intro D hD
    have h1 : n - 2 - 1 = n - 3 := by omega
    have h2 : k - 2 - 1 = k - 3 := by omega
    simpa only [h1, h2] using hdeg D hD
  · -- higher-degree case `3 ≤ d`: from `2 ≤ d` and `d ≠ 2`
    exact hHigher n k d F (by omega) hdk hn hUnif hInt hdeg

/-- **(B)** M5 assembly (shape of `T0EKR.Proofs.M5_reduce`): the single authorized upstream
child `T0EKR.M3_NoHighMinDDegreeProp` (registry id `M5.up.M3`) already yields
`T0EKR.MainTheoremStatement` by contraposition — `MainTheoremStatement` is exactly the
existence form whose negation is M3's hypothesis pattern. Only classical logic is used;
M1/M2/M4 are *not* needed at the statement level. Kernel-checked; anonymous. -/
example :
    T0EKR.M3_NoHighMinDDegreeProp →
    T0EKR.MainTheoremStatement := by
  intro hM3 n k d F h2d hdk hn hUnif hInt
  by_contra hno
  refine hM3 n k d F h2d hdk hn hUnif hInt ?_
  intro D hD
  have hmem : D ∈ (Finset.univ : Finset (Fin n)).powersetCard d := hD
  have hcard : D.card = d := (Finset.mem_powersetCard.mp hmem).2
  by_contra hle
  exact hno ⟨D, hcard, not_lt.mp hle⟩

/-- **(C)** End-to-end chain: the two registered M3 children alone assemble Theorem 1.1
(`T0EKR.MainTheoremStatement`). Kernel-checked; anonymous. -/
example :
    T0EKR.Subproblems.M3_BaseCaseD2Prop →
    T0EKR.Subproblems.M3_HigherDegreeProp →
    T0EKR.MainTheoremStatement := by
  intro hBase hHigher
  have hM3 : T0EKR.M3_NoHighMinDDegreeProp := by
    intro n k d F h2d hdk hn hUnif hInt hdeg
    by_cases hd : d = 2
    · subst hd
      refine hBase n k F (by omega) (by omega) hUnif hInt ?_
      intro D hD
      have h1 : n - 2 - 1 = n - 3 := by omega
      have h2 : k - 2 - 1 = k - 3 := by omega
      simpa only [h1, h2] using hdeg D hD
    · exact hHigher n k d F (by omega) hdk hn hUnif hInt hdeg
  intro n k d F h2d hdk hn hUnif hInt
  by_contra hno
  refine hM3 n k d F h2d hdk hn hUnif hInt ?_
  intro D hD
  have hmem : D ∈ (Finset.univ : Finset (Fin n)).powersetCard d := hD
  have hcard : D.card = d := (Finset.mem_powersetCard.mp hmem).2
  by_contra hle
  exact hno ⟨D, hcard, not_lt.mp hle⟩

end T0EKR.Proofs
