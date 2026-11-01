# Local Class Field Theory

A Lean 4 formalization of **local class field theory** via the cohomological
(Neukirch–Schmidt–Wingberg) route, built on top of the abstract class-formation machinery
proved sorry-free in [`CFT_clean`](https://github.com/mathlib-initiative/CFT_clean).

For `K` a nonarchimedean local field, `G = Gal(K̄/K)` acting on `K̄ˣ`, this repository constructs
the local invariant map `inv : Ĥ²(Gal(L/K), Lˣ) ≃ (1/[L:K])ℤ/ℤ`, assembles the local
`FormationModule`, and feeds it to CFT_clean's `rec` / `nakayamaTate*` to obtain the **local
reciprocity map** and **local Tate duality**.

It stays in **cohomology of number fields** throughout — it *references* but does not copy
[kbuzzard/ClassFieldTheory](https://github.com/kbuzzard/ClassFieldTheory), which takes the
Lubin–Tate route.

## Method

- **Blueprint-first.** The mathematical spine is laid out in `blueprint/` (leanblueprint) as a
  dependency graph of definitions and theorems; the Lean scaffold mirrors it one-to-one. Proofs are
  filled in blueprint-dependency order; a **sorry census** tracks the shrinking frontier.
- **Upstream-ready from day one.** Strict Mathlib naming conventions, no umbrella namespace, the
  Mathlib standard linter set on (`lakefile.toml`). The goal is code that could be PR'd into Mathlib
  by moving files.
- **Technical debt is tracked, not accrued.** [`TechDebt.md`](TechDebt.md) and the generated
  `dashboard/` record every quality compromise, the lessons learnt removing each, and — where a debt
  cannot be removed within budget — exactly where the difficulty lies. This mirrors the discipline
  developed in CFT_clean, applied here from the start.
- **Upstream audit.** [`UPSTREAM.md`](UPSTREAM.md) measures the tree against Mathlib's conventions.

## Building

This repository depends on CFT_clean, a **private** repository. On a machine with CFT_clean checked
out and built, `lakefile.toml` resolves it by local path for speed; the portable form (git over SSH,
needs repo access) is documented in `lakefile.toml`.

```
lake build
```

- Toolchain: `leanprover/lean4:v4.35.0`
- Mathlib: `b5d0cc06b31c729ed3eb5c7fc55d7b767f8be9c7`

## Status

Sorry-free. Every node of the blueprint DAG of the NSW route (`blueprint/src/content.tex`) is
formalized and marked `\leanok`, and the sorry census in
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md) is 0. The deliverables include the local reciprocity
map (dense image, kernel the universal norms, injective), finite local reciprocity
`Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`, the local existence theorem (every open subgroup of finite index
contains a norm group, in every characteristic, with the Artin–Schreier step done by counting),
`Br(K) ≃ ℚ/ℤ` and local Tate–Nakayama duality. Every declaration depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound` (the gate's axiom sweep checks this).
