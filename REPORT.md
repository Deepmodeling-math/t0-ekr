# M3 projection layer (`feat/t0-m3-r`) — report

Owner: Tickey (DSH swarm, one lane). Base commit `45412d9`, Lean `v4.34.1` / Mathlib `d13f23b`.
Work tree `/workspace/armwork/w8/proj`. **No push** was done (local commits only, as instructed).

## Status: DONE — file compiles, `verify_pr.py --mode full --require-lean` PASS

```
lake build T0EKR.Proofs.M3_Projection                        # ✔ , no warnings
python3 scripts/verify_pr.py --mode full --require-lean --base-ref origin/main
  [PASS] All `full` checks passed (4 proof file(s) scanned, 9 registered subproblem(s)).
```

Commits on `feat/t0-m3-r`:

| sha | content |
|---|---|
| `96654cb` | §1 engine + §2 eigenvalue layer that compile standalone (`lam`, `lam_ne`, `kneserEigenspace`, `kneserEigenspace_scalar`, `kneserEigenspace_zero_eq`, …) |
| `243d53a` | `kneserEigenspace_inf_filtration`, `filtration_eq_sup_eigenspace`, `filtration_le_iSup_range_eigenspace`, `iSup_range_eigenspace_eq` |
| `df0ea62` | §3 projection layer + deletion of `ZZScratch.lean` |
| `aeb6838` | `layerIP` bilinearity, `E i ⟂ V(i−1)` |
| (this commit) | `REPORT.md` |

`T0EKR/Proofs/ZZScratch.lean` (which had used `sorry`) is deleted in `df0ea62`. Only
`T0EKR/Proofs/M3_Projection.lean` (+ this report) was touched; no protected file was modified.

All declarations are `private` (no new public names); `#print axioms` on every new lemma of
interest gives exactly `[propext, Classical.choice, Quot.sound]`.

## What was actually the blocker (and how it was fixed)

The predecessor's file did not compile. Real errors from `lake build`:

1. `kneserEigenspace_inf_filtration`: `(deterministic) timeout at whnf, 4000000 heartbeats`
   (≈9 min per attempt). Cause: the descent was written as an induction on
   `m ↦ v ∈ starFiltration n k (i - 1 - m)` with a `i - 1 - (m+1) = i - 1 - m - 1` rewrite; the
   repeated unfolding of `starFiltration`/`kneserLM` at index terms of that shape blew up.
   **Fix**: strong induction phrased without the `i - 1 - m` family of indices
   (`∀ j, j ≤ i - 1 → v ∈ V j → v ∈ V 0`), then compare the two eigenvalues at `V 0`
   (`kneserEigenspace_zero_eq`). Compiles in well under 600k heartbeats.
2. `filtration_eq_sup_eigenspace`: `No goals to be solved` at `hrange.symm ▸ hw` (as reported) and
   a cascading `unknown constant kneserEigenspace_inf_filtration`. **Fix**: exactly the suggested
   route — no `range`/`mem_range` surgery at all. For `W := V(i−1)` build
   `T' : W →ₗ W := (T.comp W.subtype).codRestrict W (fun v => hstab v v.2)` with
   `T = A − λ i`; `T' a = T' b` gives `a - b ∈ E i` and `a - b ∈ W`, so `a = b` by
   `E i ⊓ W = ⊥` (`LinearMap.injective_iff_surjective` on the finite-dimensional `W` then gives
   surjectivity, and every `x ∈ V i` is corrected by an element of `W` into `E i`).
3. `filtration_le_iSup_range_eigenspace`: `induction i, hik using Nat.le_induction` mis-elaborated
   (`hik : i ≤ k` was matched against `?m ≤ i`). **Fix**: plain `induction i` with `i ≤ k` as the
   hypothesis of the motive, `Finset.range_add_one` / `Finset.iSup_insert`.

No weak/hypothesis-only fallback was needed: the full `V i = V(i−1) ⊔ E i` is proved.

## Main declarations (all `private`, in `T0EKR/Proofs/M3_Projection.lean`)

§2 layer decomposition (`2k < n`):

* `kneserEigenspace_inf_filtration (hi : 1 ≤ i) (hik : i ≤ k) : E i ⊓ V(i−1) = ⊥`
* `filtration_eq_sup_eigenspace (hi : 1 ≤ i) (hik : i ≤ k) : V i = V(i−1) ⊔ E i`
  (the card's `V i = V(i−1) ⊔ E i` form)
* `filtration_le_iSup_range_eigenspace : V i ≤ ⨆ j ∈ range (i+1), E j`,
  `iSup_range_eigenspace_eq : (⨆ j ∈ range (k+1), E j) = V k`

§3 projection layer (the part the predecessor had not started):

* `layerIP n k f g := ∑ B ∈ uniformSubsets n k, f B * g B` — the explicit inner product
  `⟨f,g⟩ = Σ_{|B|=k} f B * g B`, with `layerIP_comm`, `layerIP_add_left/right`,
  `layerIP_smul_left/right`, `layerIP_sum_left/right`.
* `layerIP_kneserLM_comm : ⟨A f, g⟩ = ⟨f, A g⟩` — **`A` is self-adjoint** (both sides are the
  double sum over disjoint pairs `(A,B)` of `k`-sets; only `Disjoint` symmetry + `Finset.sum_comm`).
* `layerIP_eigenspace_orthogonal : i ≠ j → E i ⟂ E j` — `λ i ⟨v,w⟩ = ⟨Av,w⟩ = ⟨v,Aw⟩ = λ j ⟨v,w⟩`
  and `λ i ≠ λ j` (`lam_ne`); `λ i ≠ 0` is *not* needed.
* `layerIP_eigenspace_orthogonal_filtration : E i ⟂ V(i−1)` (`1 ≤ i`), i.e. with the line above
  this is the blueprint's `E_i = V_i ∩ V_{i−1}^⊥` in span/orthogonality form.
* `exists_sum_eigenspace : h ∈ V k → ∃ hf, (∀ i ≤ k, hf i ∈ E i) ∧ h = Σ_{i ∈ range (k+1)} hf i`
  — **the decomposition `h = h₀ + ⋯ + h_k`**, by iterating `V i = V(i−1) ⊔ E i` with
  `Function.update`.
* `layerIP_sum_self_of_orthogonal : pairwise orthogonal ⟹ ‖Σ h_i‖² = Σ ‖h_i‖²`.
* `layerIP_indicator_self : ‖1_F‖² = #(F.filter (card = k))` for any family `F`.
* `projection_norm_decomposition (hn : 2k < n) (hF : ∀ B ∈ F, B.card = k)` — **final form**: there
  is `hf` with `hf i ∈ E i`, `1_F = Σ_{i ≤ k} hf i`, the `hf i` pairwise orthogonal, and
  ```
  Σ_{i ≤ k} ‖hf i‖² = ‖1_F‖² = |F| .
  ```
  (`‖x‖²` here is `layerIP n k x x`.)

## Scope / caveats (honest limits)

* `E i` is defined as `V i ⊓ ker (A − λ i)` and is *not* identified with `F_i ∩ F_{i−1}^⊥` by a
  dimension count (`dim E i = C(n,i) − C(n,i−1)`); what is proved is the equivalent-in-use
  decomposition `V i = V(i−1) ⊔ E i` plus `E i ⟂ V(i−1)` and `E i ⟂ E j`. For the `‖h_j‖²`
  accounting this is exactly what is needed.
* `V i = F i` (the graded identity of the sibling branch `feat/t0-m3-n`, commit `8359179`) is
  **not** re-proved here; this file only needs the `≤ i` filtration, so it does not depend on it.
  The graded identity is available in `M3_JohnsonScheme_Spectral.lean` on `feat/t0-m3-n`
  (`starFiltration_eq_starGraded`) if a later milestone wants `F i` literally.
* The Huang–Zhang Lemma A.1/A.2 numerics (`‖h_j‖² = C(n,j) − C(n,j−1)`-type closed forms) are out
  of scope of this card; the norm identity above is the projection-layer input for them.
* Nothing was pushed; no milestone binding was added; no public declaration was introduced.