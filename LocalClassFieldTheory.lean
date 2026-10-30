/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

-- Imports must come right after `module`, before any command — including a `/-! -/` docstring.
-- The v4.35.0 module-system header grammar is `module >> prelude? >> import*`, so a docstring
-- placed before the imports makes the `public import` an "invalid 'import' command". The working
-- idiom (CFT.lean / Mathlib): `module`, then imports, then the docstring.
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations

/-!
# Local Class Field Theory

Root module for the local class field theory development.

This repository constructs the **local** class formation — for `G = Gal(K̄/K)` acting on `K̄ˣ`,
with `K` a nonarchimedean local field — via the cohomological (Neukirch–Schmidt–Wingberg) route,
and feeds it to the *abstract* class-formation machinery proved sorry-free in `CFT_clean`
(`rec`, `recMul`, `nakayamaTate*`) to obtain the local reciprocity map and local Tate duality.

The abstract core is reused read-only from CFT_clean; nothing here redefines it. Content modules
are added under `LocalClassFieldTheory/` by the development swarm, blueprint-first.

This root module currently re-exports the CFT_clean class-formations aggregator, proving the
dependency wiring compiles against the pinned toolchain. Spine modules will be added to this
aggregator as they land.
-/
