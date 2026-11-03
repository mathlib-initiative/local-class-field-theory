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
public import LocalClassFieldTheory.Foundations.Basic
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap
public import LocalClassFieldTheory.FieldTheory.Galois.Infinite
public import LocalClassFieldTheory.Foundations.Layers
public import LocalClassFieldTheory.Unramified.Basic
public import LocalClassFieldTheory.Unramified.MaximalUnramified
public import LocalClassFieldTheory.GroupCohomology.Filtration
public import LocalClassFieldTheory.GroupCohomology.Galois
public import LocalClassFieldTheory.GroupCohomology.OrderBound
public import LocalClassFieldTheory.UnitsCohomology.Basic
public import LocalClassFieldTheory.InvariantMap.Unramified
public import LocalClassFieldTheory.InvariantMap.Order
public import LocalClassFieldTheory.InvariantMap.Basic
public import LocalClassFieldTheory.Hilbert90
public import LocalClassFieldTheory.Compatibility
public import LocalClassFieldTheory.FormationModule
public import LocalClassFieldTheory.Existence.NormSubgroup
public import LocalClassFieldTheory.Existence.Kummer
public import LocalClassFieldTheory.Existence.ArtinSchreier
public import LocalClassFieldTheory.Existence.ArtinSchreierCounting
public import LocalClassFieldTheory.Existence.ArtinSchreierSymbol
public import LocalClassFieldTheory.Reciprocity

/-!
# Local Class Field Theory

Root module for the local class field theory development.

This repository constructs the **local** class formation — for `G = Gal(K̄/K)` acting on `K̄ˣ`,
with `K` a nonarchimedean local field — via the cohomological (Neukirch–Schmidt–Wingberg) route,
and feeds it to the *abstract* class-formation machinery proved sorry-free in `CFT_clean`
(`rec`, `recMul`, `nakayamaTate*`) to obtain the local reciprocity map and local Tate duality.

The abstract core is reused read-only from CFT_clean; nothing here redefines it. Content modules
are added under `LocalClassFieldTheory/` by the development swarm, blueprint-first.

This root module re-exports the CFT_clean class-formations aggregator and every spine module,
so that the gate's honesty sweep sees the whole development. The spine follows the blueprint
(`blueprint/src/content.tex`) chapter by chapter:

* 0 Foundations: `Foundations.Basic` (local fields, finite extensions, `e`, `f`, unramified),
  `Foundations.GaloisUnitsMap` (change-of-layer maps), `FieldTheory.Galois.Infinite` (open
  normal subgroups of `Gal(Kˢᵉᵖ/K)` and their fixed fields), `Foundations.Layers` (`(Kˢᵉᵖ)ˣ`
  and the layer bridge to CFT_clean);
* 1 Unramified layer: `Unramified.Basic`, `Unramified.MaximalUnramified`;
* 2 Units cohomologically trivial: `UnitsCohomology.Basic` (with the generalities in
  `GroupCohomology.Filtration`, `GroupCohomology.Galois`);
* 3 Unramified invariant map: `InvariantMap.Unramified` (with `GroupCohomology.OrderBound`);
* 4 General invariant map: `InvariantMap.Order`, `InvariantMap.Basic`;
* 5 Hilbert 90: `Hilbert90`;
* 6 Compatibility squares: `Compatibility`;
* 7 The local formation module: `FormationModule`;
* 8 Deliverables: `Reciprocity` (with the reduction, Kummer and Artin–Schreier steps of the
  local existence theorem in `Existence.NormSubgroup`, `Existence.Kummer`,
  `Existence.ArtinSchreier`, `Existence.ArtinSchreierCounting`, `Existence.ArtinSchreierSymbol`).
-/
