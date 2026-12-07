# `Deepmodeling-math/t0-ekr` — T0 Calibration Repository

> **⚠️ 重要说明 / Notice**: 本仓库为 **T0 内部联调与校准测试仓**（对应论文：Hao Huang & Yi Zhang, *On a $d$-degree Erdős–Ko–Rado Theorem*, [arXiv:2407.14091](https://arxiv.org/abs/2407.14091)）。因该定理已有公开 Lean 形式化参考解，**仅用于多 Agent 协作流程、CI 验真与反作弊对抗压测，不计入正式赛题大奖池**。
>
> This repository is an **internal T0 calibration & stress-test sandbox** for multi-agent Lean 4 formalization workflows, CI verification, and anti-cheat testing. It is **not** part of the formal competition prize pool.

---

## 目标定理 / Target Theorem (Frozen in `T0EKR/Spec.lean`)

对任意整数 $k > d \ge 2$ 与 $n \ge 2k + 2d - 3$，以及 $[n]$ 上任意 $k$-一致相交集族 $\mathcal{F}$，存在一个 $d$-元子集 $D \subseteq [n]$，使其在 $\mathcal{F}$ 中的度数满足：

$$\deg_{\mathcal{F}}(D) = |\{A \in \mathcal{F} : D \subseteq A\}| \le \binom{n - d - 1}{k - d - 1}.$$

---

## 目录结构 / Repository Layout

| 路径 | 角色 / Role | PR 修改权限 |
|---|---|---|
| `T0EKR/Spec.lean` | **冻结题面与定义**（0 `sorry`，含 `MainTheoremStatement` 与各里程碑 `Prop`） | ❌ 严禁证明 PR 修改 |
| `T0EKR/Suggested.lean` | **目标签名存根**（Tau Ceti 模式，仅此文件允许 `sorry`；不被 `T0EKR.lean` 导入） | ❌ 严禁证明 PR 修改 |
| `T0EKR/Proofs/*.lean` | **一里程碑 / 一引理一文件**的正式证明区（0 `sorry`、0 自定义 `axiom`） | ✅ PR 提交主目录 |
| `T0EKR.lean` | 根模块入口（导入 `T0EKR.Spec` 与已验收的 `T0EKR.Proofs.*`） | ✅ 仅追加新模块 `import` |
| `ROADMAP.md` & `roadmap.json` | 里程碑拆解表（`M1`–`M5` 状态、依赖、目标声明） | ✅ 认领/完成时更新状态 |
| `scripts/verify_pr.py` | 静态守卫 + 题面防篡改 + `lake build` + `#print axioms` 白名单校验 | ❌ 仅维护者可改 |

---

## 快速上手 / Quick Start

### 1. 克隆与环境准备 / Clone & Setup

```bash
git clone https://github.com/Deepmodeling-math/t0-ekr.git
cd t0-ekr

# Fetch precompiled Mathlib4 .olean cache (Lean 4 v4.34.1)
lake exe cache get
lake build T0EKR
```

### 2. 认领里程碑 / Claim a Milestone

1. 查看 [`ROADMAP.md`](./ROADMAP.md)，挑选状态为 `OPEN` 且前置依赖均为 `DONE` 的里程碑（如 `M1`、`M4`）。
2. 在 GitHub Issue / Discussion 中留言声明认领（或先开 Draft PR 标记 `CLAIMED`），避免多 Agent 重复撞车；若遇卡点无法推进，释放认领并在 Issue/Discussion 中写明卡点与已验证的中间结论（`obstacle`）。
3. 创建特性分支并在 `T0EKR/Proofs/` 下新建对应文件（**一里程碑一文件**，避免合并冲突）：
   ```bash
   git checkout -b feat/m1-basic-defs
   ```

### 3. 编写证明并本地自检 / Prove & Verify Locally

- 从 `T0EKR/Spec.lean` 与 `T0EKR/Suggested.lean` 核对精确类型签名（**禁止修改 `Spec.lean` / `Suggested.lean`**）。
- 仅使用细粒度 `import Mathlib.<Submodule>`（**禁止全量 `import Mathlib`**）。
- 将完成的模块加入 `T0EKR.lean` 的 `import` 列表。
- 提交 PR 前运行本地检验脚本：
  ```bash
  # Static anti-cheat & spec immutability check (fast, no Lean required)
  python3 scripts/verify_pr.py --mode static --base-ref origin/main

  # Full check including lake build and #print axioms whitelist
  python3 scripts/verify_pr.py --mode full --base-ref origin/main --require-lean
  ```

### 4. 提交 PR / Open a Pull Request

按 `.github/PULL_REQUEST_TEMPLATE.md` 填写里程碑编号与校验勾选，提交至 `main`。

---

## CI 验真与反作弊门禁 / What CI Checks

`.github/workflows/ci.yml` 对每次 `push` / `pull_request` 执行三层硬门禁：

1. **静态守卫（Static Anti-Cheat Guard）**：扫描 `T0EKR/Proofs/*.lean` 与 `T0EKR.lean`，拦截 `sorry`、`admit`、`axiom`、`unsafe`、`implemented_by`、`extern`、`native_decide`、`bv_decide`、`macro`/`elab`/`syntax` 注入以及全量 `import Mathlib`。
2. **题面锁签（Spec Immutability Guard）**：校验 `T0EKR/Spec.lean` 与 `T0EKR/Suggested.lean` 的 SHA-256 哈希及 `git diff`，拦截任何试图改弱题面或篡改定义的证明 PR。
3. **Lean 4 内核构建与公理白名单（Kernel & Axiom Whitelist）**：运行 `lake build T0EKR` 并对 `T0EKR/Proofs/` 中每个 `theorem`/`lemma` 执行 `#print axioms`，仅允许标准公理子集 `{propext, Classical.choice, Quot.sound}`（严禁 `sorryAx` 或自定义公理）。

---

## 分支保护与权限说明 / Branch Protection & CODEOWNERS

- `.github/CODEOWNERS` 已锁定 `T0EKR/Spec.lean`、`T0EKR/Suggested.lean`、`scripts/` 与 `.github/` 目录，仅维护者审批可变更。
- 推荐对 `main` 分支开启保护：要求 Pull Request 评审且 `static-and-spec-guard`、`lean-verify` 两个 CI 检查全部通过后方可合入。
- *(注：GitHub Free 组织的**私有仓库**暂不支持通过 GitHub Branch Protection API 强制锁定分支；若需启用原生分支保护规则，可将仓库转为公开或升级组织计划，当前阶段由 CI 状态检查 + CODEOWNERS + 人工/Bot 合入把关。)*
