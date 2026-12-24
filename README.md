# Local Class Field Theory

A Lean 4 formalization of **local class field theory** via the cohomological
(Neukirch–Schmidt–Wingberg) route, built on top of the abstract class-formation machinery
proved sorry-free in [`CFT_clean`](https://github.com/mathlib-initiative/CFT_clean).

For `K` a nonarchimedean local field, `G = Gal(K̄/K)` acting on `K̄ˣ`, this repository constructs
the local invariant map `inv : Ĥ²(Gal(L/K), Lˣ) ≃ (1/[L:K])ℤ/ℤ`, assembles the local
`FormationModule`, and feeds it to CFT_clean's `rec` / `nakayamaTate*` to obtain the **local
reciprocity map** and **local Tate duality**.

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

This repository depends on CFT_clean, a **private** repository, required over git (SSH, needs repo
access) and pinned by `lake-manifest.json` to an exact CFT_clean `main` commit; Mathlib and the other
transitive dependencies are taken from CFT_clean's manifest, so this repo always builds against
exactly the Mathlib CFT_clean was built against. `lake exe cache get` fetches the Mathlib oleans;
CFT_clean itself is compiled from source into `.lake/packages/cft` (a few minutes on a large box).

```
lake build
```

- Toolchain: `leanprover/lean4:v4.37.0-rc1`
- CFT_clean: `cf9c176ef394422a155aa9c4930c065e0feedce3` (`main`, 2026-12-03, its `v4.37.0-rc1` bump)
- Mathlib: `b87ed347d44f50490f192d846ee639f90941fbac` (master, the last `v4.37.0-rc1`-toolchain commit)

## Status

Local class field theory is sorry-free. Every node of the blueprint DAG of the NSW route
(`blueprint/src/content.tex`, chapters `chap:foundations` to `chap:deliverables`) is formalized and
marked `\leanok`. The deliverables include the local reciprocity
map (dense image, kernel the universal norms, injective), finite local reciprocity
`Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`, the local existence theorem (every open subgroup of finite index
contains a norm group, in every characteristic, with the Artin–Schreier step done by counting),
`Br(K) ≃ ℚ/ℤ` and local Tate–Nakayama duality. Every declaration of these chapters depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound` (the gate's axiom sweep checks this).

Local Tate duality for finite modules (NSW VII 7.2.6) and Tate's local Euler–Poincaré formula
(VII 7.3.1), the prerequisite track for global Poitou–Tate duality (chapter `chap:poitou-tate`;
modules `LocalClassFieldTheory/Cyclotomic/` and `LocalClassFieldTheory/TateDuality/`), are proved
over `Rep ℤ Gal(Kˢᵉᵖ/K)` with profinite Tate cohomology. So is their restatement, for every
nonarchimedean local field `K` (of characteristic `0` or `p`), in Mathlib's `continuousCohomology`
over `Field.absoluteGaloisGroup`, the setting of `ContinuousCohomology.tateShafarevich` (Stage 6 of
that chapter), up to local Tate duality at the modules whose continuous cohomology receives the
localisation maps defining `tateShafarevich`, the seam for global Poitou–Tate duality. The sorry
census in [`dashboard/SUMMARY.md`](dashboard/SUMMARY.md) is `0`; the gate only lets it fall.
