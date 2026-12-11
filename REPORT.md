# REPORT — T0EKR / M3.2 Johnson-scheme spectral engine (`feat/t0-m3-p`, worktree `w8/a1`)

Agent: Tickey (Lean 4 formalisation swarm, one leg). Base: `feat/t0-m3-f` @ `cf42532`, branch `feat/t0-m3-p`.
Env: `source /workspace/armwork/env.sh` (Lean v4.34.1, Mathlib rev `d13f23b…`), `LAKE_NO_CACHE=0`, **no**
`lake update` / `lake exe cache get` were run.

## 0. TL;DR

| # | Deliverable | File | Status |
|---|---|---|---|
| 1 | `(W_{i,k}ᵀ W_{i,k})_{S,T} = C(n−\|S∪T\|, k−\|S∪T\|)` as a **matrix-element identity** | `T0EKR/Proofs/M3_JohnsonScheme_Gram.lean` | **done** |
| 2 | `W_{i,k}ᵀ W_{i,k}` at the **operator level**: star-generator expansion, `F_i`-invariance, `V_i = F_i`, **Lemma A.1 verified at `j = 0`** | `T0EKR/Proofs/M3_JohnsonScheme_Operator.lean` | **partial** (§3 below) |
| 2b | **Godsil–Meagher (6.11) entrywise** — the binomial identity Lemma A.1's proof rests on | `T0EKR/Proofs/M3_JohnsonScheme_GM611.lean` | **done** |
| 3 | Check of Lemma A.1's constants against the paper | this file, §4 | **done (matches)** |

Commits (local only, **no `git push`** was performed; `-c user.name=Tickey -c user.email=tickey@dp.tech`):

```
7552e17  T0EKR M3.2: Godsil-Meagher (6.11) entrywise -- the binomial identity behind Lemma A.1
db1997b  T0EKR M3.2: W_{i,k}^T W_{i,k} as operator on the k-layer: star-generator expansion, F_i-invariance, Lemma A.1 at j=0
b141da2  T0EKR M3.2: matrix elements of W_{i,k}^T W_{i,k} = C(n-|S u T|, k-|S u T|)
```

Builds / checks (all re-run on the final tree):

* `lake build T0EKR.Proofs.M3_JohnsonScheme_Gram T0EKR.Proofs.M3_JohnsonScheme_Operator T0EKR.Proofs.M3_JohnsonScheme_GM611` ✔
* `python3 scripts/verify_pr.py --mode full --require-lean --base-ref origin/main` → **`[PASS] All full checks passed (6 proof file(s) scanned, 9 registered subproblem(s))`**
* Zero `sorry` / `admit` / `axiom` / `unsafe` / `native_decide` / `bv_decide` / `macro` / `elab` / `syntax` / blanket
  `import Mathlib` / `import T0EKR.Suggested`; all declarations `private` and inside `namespace T0EKR.Proofs`;
  no milestone binding declared; protected files untouched (`Spec.lean`, `Subproblems.lean`, `Suggested.lean`,
  `T0EKR.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `scripts/`, `.github/`, `roadmap.json`
  are unmodified — `git status` shows only the three new files).

## 1. Goal 1 — matrix elements of `W_{i,k}ᵀ W_{i,k}` (done)

`T0EKR/Proofs/M3_JohnsonScheme_Gram.lean` (150 lines). Convention: `W_{i,k}` has rows indexed by `k`-subsets,
columns by `i`-subsets, `(W_{i,k})_{A,S} = 1 ⟺ S ⊆ A` (paper Appendix A).

* `private def inclMatrix (n k i) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ` — `W_{i,k}` with the layer
  constraints (`S.card = i ∧ A.card = k ∧ S ⊆ A`) built into the entry.
* `inclMatrix_transpose_mul_apply` : `(Wᵀ * W) S T = #(starFamily n k S ∩ starFamily n k T)` (cast to `ℚ`) —
  the middle step, proved by `Matrix.mul_apply` + `Finset.sum_boole` + `Finset.filter_mem_eq_inter`.
* **`inclMatrix_transpose_mul_apply_choose`** (the goal):
  `({S,T}.card = i) → (S ∪ T).card ≤ k → ((W)ᵀ * W) S T = (C(n − |S∪T|, k − |S∪T|) : ℚ)`.
* `inclMatrix_transpose_mul_apply_choose_inter` — distance-regular form
  `C(n − (2i − |S∩T|), k − (2i − |S∩T|))` (the entry depends only on `|S ∩ T|`);
  `inclMatrix_transpose_mul_apply_self` — diagonal `C(n − i, k − i)`; `inclMatrix_gram_symm` — symmetry.
* Counting engine re-declared `private` in this module (`starFamily`, `mem_starFamily`, `mem_uniformSubsets`,
  `starFamily_eq_filter`, `card_starFamily`, `starFamily_inter_eq`, `card_starFamily_inter`) — deliberate
  duplication, because Lean `private` names are module-scoped and the repo's other copies (branch `feat/t0-m3-f`,
  and `w7/t0spec`) are not importable as private lemmas.

**Hypothesis note (honest caveat).** The `Nat`-stated identity needs `(S ∪ T).card ≤ k`; without it the honest
statement is `#(star S ∩ star T) = 0` while `Nat.choose (·) 0 = 1`, i.e. the truncated-subtraction form silently
degrades. The `0`-regime is captured separately in `GramFun`/`card_starFamily_inter_eq_GramFun` (Operator module).

## 2. Goal 2b — Godsil–Meagher (6.11), entrywise (done)

`T0EKR/Proofs/M3_JohnsonScheme_GM611.lean` (126 lines). Theorem A.1 of the paper is proved from
Godsil–Meagher (6.11) `W_{i,k}ᵀ W_{j,k} = Σ_{ℓ=0}^{j} C(n−i−j, n−k−ℓ) W_{ℓ,i}ᵀ W_{ℓ,j}`; entrywise, for
`|S| = i`, `|R| = j`, `|S ∩ R| = m`, this reads `C(n−(i+j−m), k−(i+j−m)) = Σ_ℓ C(n−i−j, n−k−ℓ)·C(m, ℓ)`
(because `(W_{ℓ,i}ᵀ W_{ℓ,j})_{S,R} = #{ℓ-subsets of S ∩ R} = C(m, ℓ)`). That is what is now kernel-verified:

```
private theorem choose_sub_eq_sum_choose_mul_choose (n k i j m : ℕ)
    (hn : 2 * k ≤ n) (hji : j ≤ i) (hik : i ≤ k) (hmj : m ≤ j) (hkm : i + j - m ≤ k) :
    Nat.choose (n - (i + j - m)) (k - (i + j - m))
      = ∑ ℓ ∈ Finset.range (j + 1),
          Nat.choose (n - i - j) (n - k - ℓ) * Nat.choose m ℓ
```

Proof structure (supporting lemmas, all `private`):

1. `sum_range_choose_mul_choose (A m X)` : `Σ_{ℓ ≤ X} C(A, X−ℓ)·C(m, ℓ) = C(A+m, X)` — Vandermonde
   (`Nat.add_choose_eq` + `Finset.Nat.sum_antidiagonal_eq_sum_range_succ`) reindexed by
   `Finset.sum_range_reflect`.
2. `sum_range_succ_truncate` / `sum_range_succ_of_choose_eq_zero` — the truncated sum `Σ_{ℓ ≤ j}` equals the
   full range `Σ_{ℓ ≤ X}` (`X := n−k`): terms with `ℓ > m` vanish (`Nat.choose_eq_zero_of_lt`), and `m ≤ j`,
   `m ≤ n−k` (from `m ≤ j ≤ i ≤ k`, `2k ≤ n`).
3. `Nat.choose_symm` converts `C(n−i−j+m, k−i−j+m)` into `C(n−i−j+m, n−k)`.

**Independent numeric evidence** (before writing the Lean proof): a Python double check over all
`2 ≤ n ≤ 19`, `k ≤ n/2`, `1 ≤ i ≤ k`, `0 ≤ j ≤ i`, `0 ≤ m ≤ j` (3894 cases) found **0 mismatches**;
4 concrete instances are also `example`s inside the module (e.g. `(n,k,i,j,m) = (12,6,2,2,2)`: `210 = 70+112+28`),
so a sign/typo error in the statement would break the build.

## 3. Goal 2 — operator layer: what is proved and what is not

`T0EKR/Proofs/M3_JohnsonScheme_Operator.lean` (300 lines).

**Proved:**

* `starGramOp n k i f` — `W_{i,k}ᵀ W_{i,k}` as an operator on functions of the `k`-th layer:
  `(WᵀW f)(A) = Σ_{S ⊆ A, |S| = i} Σ_{B ⊇ S, |B| = k} f B` (and `0` off the layer), with
  `starGramLM : (Finset (Fin n) → ℚ) →ₗ[ℚ] (Finset (Fin n) → ℚ)` (linearity proved).
* **`starGramOp_starFun`** — the operator form of Goal 1:
  `WᵀW u_T = Σ_{|S| = i} C(n − |S∪T|, k − |S∪T|) • u_S` (with the `0` regime), i.e. the operator is explicitly
  the star-basis combination whose coefficients are the Goal-1 matrix entries.
* `starSpan n k i = span{u_S : |S| = i}` (`= F_i`) and **`starSpan_le_comap`** — `WᵀW` maps `F_i` into itself
  (hence also `V_i = span{u_S : |S| ≤ i}`), plus `starGramOp_starFun_mem_starSpan`.
* **Lemma A.1 at `j = 0`, verified**: `starGramOp_starFun_empty` and the span-level statement
  `starGramLM_eq_smul_of_mem_starSpan_zero`:
  `v ∈ starSpan n k 0 → WᵀW v = (C(k−0, k−i)·C(n−i−0, k−i)) • v` (`E_0 = F_0 = ℚ·u_∅`), proved by counting
  `Σ_{|S|=i} u_S = C(k,i)·u_∅`. This is a genuine check of the blueprint's constant formula at the bottom
  eigenlayer.

* **`V_i = F_i` (added last, closing the sibling branch's §5 TODO):** `starFiltration n k i =
  span{u_S : |S| ≤ i}`, `starSpan n k i = span{u_S : |S| = i}` and
  `starFiltration_eq_starSpan : i ≤ k → starFiltration n k i = starSpan n k i`, via the shadow identity
  `sum_starFun_filter_subset_eq_smul : Σ_{S ⊇ T, |S| = i} u_S = C(k−|T|, i−|T|) • u_T`
  (proved by counting `i`-subsets of a `k`-set containing `T`,
  `Finset.card_filter_powersetCard_subset`, and solving for `u_T` since the binomial is positive in `ℚ`).
  This gives `F_i ⊇ F_{i-1}` and hence `E_j = F_j ⊓ F_{j-1}^⊥` is at least *definable* in the `F` language.

**NOT proved (precise gap).** The general Lemma A.1 statement `v ∈ E_j ⇒ WᵀW v = c_j • v` with
`c_j = C(k−j,k−i)·C(n−i−j,k−i)` for `0 ≤ j ≤ i` (and `0` for `j > i`) still needs two layers that do not exist
in the repo yet:

1. **The eigen-decomposition layer.** `E_j := F_j ⊓ (F_{j-1})^⊥` w.r.t. the layer inner product
   `⟨f,g⟩ = Σ_A f A · g A`: `F_j = span{u_S : |S| = j}` is defined here and `F_{j-1} ≤ F_j` now follows from
   `starFiltration_eq_starSpan` (§3), but the inner product, the orthogonal complement and the decomposition
   `V_j = ⊕_{ℓ≤j} E_ℓ` (or `E_j = F_j ⊓ ker(A − λ_j)`) are not built yet. The sibling branch
   `w7/t0spec/M3_JohnsonScheme_Spectral.lean` has `V`-form `A`-scalar results on `V_i/V_{i-1}` that should be
   liftable once the inner-product layer exists.
2. **The `E_j` step of the (6.11) argument**, i.e. the paper's `ℓ < j ⇒ W_{ℓ,j} u = 0`: for `v ∈ E_j` written as
   `v = W_{j,k}ᵀ u`, one must know `W_{ℓ,j} u = 0` for `ℓ < j`, which is the statement that `u ⊥ ` the row space
   of `W_{ℓ,j}` ("`F_ℓ` and the ℓ-disjointness matrix `W^{ℓ,j}` have the same row space"), a star-design /
   Bose–Meshulam fact that Mathlib lacks (`grep -ril "kneser|johnson" Mathlib` → nothing).

With 2b now done, the missing pieces are exactly (1) + (2) above; the binomial algebra and the matrix-element
identities that the argument consumes are all in place.

## 4. Goal 3 — constant check against the paper

Huang–Zhang, *A proof of the Erdős–Rado conjecture…* (arXiv:2407.14091v1), local copy
`w7/refs/huang-zhang-2407.14091v1.pdf`. **Appendix A, PDF page 9** (text lines 40–57 of that page):

> `Lemma A.1. Take any column vector v ∈ E_j ⊂ R^{C(n,k)}, then for j > i we have W_{i,k}ᵀ W_{i,k} v = 0, and
> for 0 ≤ j ≤ i,  W_{i,k}ᵀ W_{i,k} v = ⦃k−j⦄⦃n−i−j⦄ / (k−i)(k−i) · v`

i.e. the scalar is `C(k−j, k−i) · C(n−i−j, k−i)`.

**Conclusion:** blueprint `w7/BLUEPRINT_M32.md` §1 (`### Lemma A.1`, lines 86–89) and §3.1 item 3 **match the
paper exactly**, including the `0` regime for `j > i` and the hypothesis order `0 ≤ j ≤ i`. The paper's proof
uses Godsil–Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches*, (6.11) (p. 124) — now formalised
entrywise in `M3_JohnsonScheme_GM611.lean` — together with `F_j⁻¹`-orthogonality (`W_{j-1,k} v = 0`),
`v = W_{j,k}ᵀ u`, and `ℓ < j ⇒ W_{ℓ,j} u = 0`.

## 5. Blockers / next steps (in recommended order)

1. ~~**`V_i = F_i`**~~ — **done** in §3 (shadow identity + `starFiltration_eq_starSpan`).
2. **The orthogonality/Gram layer**: define `⟨f,g⟩ = Σ_{A ∈ uniformSubsets n k} f A * g A`, show `GramFun` is
   the star Gram matrix (`sum_starFun_filter_eq_GramFun` already gives the entries), and that
   `G_i = (⟨u_S,u_T⟩)_{|S|=|T|=i}` is invertible (its `|S∩T|`-structure + triangular inversion for `M_i G_i⁻¹`).
3. **`E_j` scalar from (6.11)**: with 1+2 and `M3_JohnsonScheme_GM611`, the paper's argument should formalise;
   the concrete missing input is `E_j = F_j ⊓ F_{j-1}^⊥ ⇒ (∀ |ℓ| < j, W_{ℓ,j} u = 0 for v = W_{j,k}ᵀ u)`.
4. Then Lemma 3.2 / 3.3 assembly (blueprint §3.1 items 3–4); Lemma A.2 and A.3 (Claim 2) are separate,
   `ℕ`-arithmetic-only jobs (A.3 has prior work on branch `feat/t0-m3-b`).

## 6. Notes on method / avoidable traps

* `ᵀ` on `Matrix` is **scoped** notation: `open scoped Matrix` is required in a fresh module (the five
  "expected token" errors at the start of Goal 1 were exactly this).
* `Finset.sum_subset` concludes `Σ ∈ s₁ = Σ ∈ s₂` from `h : s₁ ⊆ s₂`, i.e. it needs `.symm` when shrinking a
  sum; and its implicit `s₁ s₂ f` should be given explicitly (otherwise typeclass resolution gets stuck on
  `AddCommMonoid ?m`).
* In `Nat`, `x.choose y` truncates silently: any rewriting `C(n, n−k) = C(n,k)` or `C(n, k) = C(n, n−k)`
  must be guarded by the corresponding `≤` hypothesis (`Nat.choose_symm` is
  `choose n (n-k) = choose n k`, **not** the other way round).
* `rw [h]` does not see through an un-reduced beta-redex (`(fun S => f S.1) S`); `simp only [h]` does.
* Private names are module-scoped in Lean 4, so each new `T0EKR/Proofs/*.lean` module must re-declare the
  counting engine it needs (`starFamily`, `mem_starFamily`, …). No cross-module private reuse exists (and
  `verify_pr.py` forbids unregistered public declarations in `Proofs/`).
