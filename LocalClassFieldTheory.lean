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
public import LocalClassFieldTheory.Foundations.AdicCompletion
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap
public import LocalClassFieldTheory.FieldTheory.Galois.Infinite
public import LocalClassFieldTheory.Foundations.Layers
public import LocalClassFieldTheory.Unramified.Basic
public import LocalClassFieldTheory.Unramified.MaximalUnramified
public import LocalClassFieldTheory.Unramified.Kummer
public import LocalClassFieldTheory.Ramification.WildInertia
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
public import LocalClassFieldTheory.Cyclotomic.RootsOfUnityRep
public import LocalClassFieldTheory.Cyclotomic.H2Cyclotomic
public import LocalClassFieldTheory.Cyclotomic.CyclotomicCharacter
public import LocalClassFieldTheory.TateDuality.CartierDual
public import LocalClassFieldTheory.TateDuality.Finiteness
public import LocalClassFieldTheory.TateDuality.NegativeDegrees
public import LocalClassFieldTheory.TateDuality.CorestrictionRestriction
public import LocalClassFieldTheory.TateDuality.AbsoluteGaloisGroup
public import LocalClassFieldTheory.TateDuality.GroupTransport
public import LocalClassFieldTheory.TateDuality.ArtinSchreier
public import LocalClassFieldTheory.TateDuality.CohomologicalDimension
public import LocalClassFieldTheory.TateDuality.DegreeZero
public import LocalClassFieldTheory.TateDuality.Pairing
public import LocalClassFieldTheory.Topology.Algebra.PontryaginDual
public import LocalClassFieldTheory.TateDuality.TateSequence
public import LocalClassFieldTheory.TateDuality.DualityPairing
public import LocalClassFieldTheory.TateDuality.DoubleDual
public import LocalClassFieldTheory.TateDuality.Effacement
public import LocalClassFieldTheory.TateDuality.Perfectness
public import LocalClassFieldTheory.TateDuality.CharP
public import LocalClassFieldTheory.TateDuality.Shapiro
public import LocalClassFieldTheory.TateDuality.TameBounds
public import LocalClassFieldTheory.TateDuality.EulerPoincare
public import LocalClassFieldTheory.TateDuality.EulerPoincareWild
public import LocalClassFieldTheory.TateDuality.EulerPoincareCoprime
public import LocalClassFieldTheory.TateDuality.CoinducedTranslations
public import LocalClassFieldTheory.UnitsCohomology.PowerQuotient
public import LocalClassFieldTheory.RepresentationTheory.IdempotentImage
public import LocalClassFieldTheory.TateDuality.GaloisGroupBridge
public import LocalClassFieldTheory.TateDuality.ContCohomologyBridge
public import LocalClassFieldTheory.TateDuality.AbsoluteGaloisGroupDuality
public import LocalClassFieldTheory.TateDuality.UnramifiedAnnihilation

/-!
# Local class field theory

This is the root module of the development. It imports the class-formation machinery of
`CFT_clean` (`CFT.NumberTheory.ClassFieldTheory.ClassFormations`) and every module listed below.

For `K` a nonarchimedean local field and `G_K = Gal(Kˢᵉᵖ/K)` acting on `(Kˢᵉᵖ)ˣ`, the
development constructs the local class formation by the cohomological route of
Neukirch–Schmidt–Wingberg, and feeds it to the abstract class-formation machinery of `CFT_clean`
(`ClassFieldTheory.rec`, `ClassFieldTheory.recMul`, `ClassFieldTheory.nakayamaTateProfinite`) to
obtain the local reciprocity map and local Tate–Nakayama duality.

The modules, in the order of the argument:

* foundations: `Foundations.Basic` (local fields, finite extensions, `e`, `f`, unramified),
  `Foundations.AdicCompletion` (completions of Dedekind domains with finite quotients are local
  fields), `Foundations.GaloisUnitsMap` (change-of-layer maps), `FieldTheory.Galois.Infinite` (open
  normal subgroups of `Gal(Kˢᵉᵖ/K)` and their fixed fields), `Foundations.Layers` (`(Kˢᵉᵖ)ˣ`
  and the layer bridge to CFT_clean);
* the unramified layer: `Unramified.Basic`, `Unramified.MaximalUnramified`, `Unramified.Kummer`
  (unramified Kummer extensions);
* ramification: `Ramification.WildInertia` (the wild inertia group, a normal `p`-subgroup with
  quotient an extension of a cyclic group by a group of order prime to `p`);
* units are cohomologically trivial: `UnitsCohomology.Basic` (with the generalities in
  `GroupCohomology.Filtration`, `GroupCohomology.Galois`);
* the unramified invariant map: `InvariantMap.Unramified` (with `GroupCohomology.OrderBound`);
* the general invariant map: `InvariantMap.Order`, `InvariantMap.Basic`;
* Hilbert 90: `Hilbert90`;
* compatibility squares: `Compatibility`;
* the local formation module: `FormationModule`;
* local reciprocity, the Brauer group and Tate–Nakayama duality: `Reciprocity` (with the
  reduction, Kummer and Artin–Schreier steps of the local existence theorem in
  `Existence.NormSubgroup`, `Existence.Kummer`, `Existence.ArtinSchreier`,
  `Existence.ArtinSchreierCounting`, `Existence.ArtinSchreierSymbol`);
* local Tate duality for finite modules, the Poitou–Tate prerequisite (in progress; its open
  frontier is the sorry census of `dashboard/SUMMARY.md`): `Cyclotomic.RootsOfUnityRep` (`μ_n`
  and the Kummer sequence), `Cyclotomic.H2Cyclotomic` (`Ĥ²(G_K, μ_n) ≃+ (1/n)ℤ/ℤ`),
  `Cyclotomic.CyclotomicCharacter`, `TateDuality.CartierDual`, `TateDuality.Finiteness`,
  `TateDuality.NegativeDegrees` (the negative-degree Tate cohomology of `G_K`),
  `TateDuality.CorestrictionRestriction` (corestriction after restriction is the index),
  `TateDuality.AbsoluteGaloisGroup` (closed subgroups of `G_K` are absolute Galois groups),
  `TateDuality.GroupTransport` (Tate cohomology under isomorphisms of profinite groups),
  `TateDuality.ArtinSchreier` (`cd_p ≤ 1` in characteristic `p`),
  `TateDuality.CohomologicalDimension`, `TateDuality.DegreeZero`, `TateDuality.Pairing` (the
  local Tate pairing), `Topology.Algebra.PontryaginDual` (characters into the circle group
  extend), `TateDuality.TateSequence` (the Tate sequence of a profinite group at the seam, and its
  characters), `TateDuality.DualityPairing` (Tate–Nakayama duality is the adjoint of the duality
  pairing, which is natural and compatible with the connecting maps), `TateDuality.DoubleDual`
  (characters of finite abelian groups into `ℚ/ℤ`, and the double Cartier dual `A ≅ A''`),
  `TateDuality.Effacement` (a class of positive degree of a finite module dies in a finite induced
  module), `TateDuality.Perfectness` (local Tate duality: the pairing is perfect),
  `TateDuality.CharP` (the order hypothesis of local Tate duality is necessary: in characteristic
  `p` the Cartier dual of a `p`-primary module vanishes), `TateDuality.Shapiro` (Shapiro's lemma
  for an open subgroup of a profinite group), `TateDuality.TameBounds` (uniform bounds on the
  cohomology of modules of order prime to `p`), `TateDuality.EulerPoincare` (the local
  Euler–Poincaré characteristic, multiplicativity and the tame case),
  `RepresentationTheory.IdempotentImage` (orders of images of idempotents of `ℤ[G]` modulo `p`,
  and Maschke's theorem as an equivariant projection), `UnitsCohomology.PowerQuotient` (the
  Galois module `Lˣ / Lˣⁿ` up to idempotents), `TateDuality.CoinducedTranslations` (the
  translations of a coinduced module, and its endomorphisms for coefficients of prime order),
  `TateDuality.EulerPoincareCoprime` (the coprime case: `G_K` acting through a finite quotient of
  order prime to `p`) and `TateDuality.EulerPoincareWild` (the wild case, reduced to the coprime
  case, and the local Euler–Poincaré formula);
* the bridge to Mathlib's `continuousCohomology` over `Field.absoluteGaloisGroup`, where
  `ContinuousCohomology.tateShafarevich` lives (in progress; Stage 6 of `chap:poitou-tate`):
  `TateDuality.GaloisGroupBridge` (`Aut(K̄/K) ≃ₜ* Gal(Kˢᵉᵖ/K)` by restriction),
  `TateDuality.ContCohomologyBridge` (profinite Tate cohomology is continuous cohomology, and
  continuous cohomology along an isomorphism of topological groups) and
  `TateDuality.AbsoluteGaloisGroupDuality` (local Tate duality and the local Euler–Poincaré
  formula restated in continuous cohomology over the absolute Galois group) and
  `TateDuality.UnramifiedAnnihilation` (the inertia subgroup, and the annihilation of unramified
  classes under local Tate duality).

## Main definitions

This module declares nothing. The main definitions of the development are:

* `LocalField.formationModule` (in `FormationModule`): the local formation module `(Kˢᵉᵖ)ˣ`.
* `LocalField.localReciprocityMap` (in `Reciprocity`): the local reciprocity map
  `rec_K : Kˣ → G_Kᵃᵇ`.
* `LocalField.normResidueMulEquiv` (in `Reciprocity`): finite local reciprocity,
  `Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`.
* `LocalField.brauerAddEquiv` (in `Reciprocity`): the invariant map `Br(K) ≃+ ℚ/ℤ`.
* `LocalField.tateNakayamaDuality` (in `Reciprocity`): local Tate–Nakayama duality.
* `LocalField.localTateDuality` (in `TateDuality.Perfectness`): local Tate duality for finite
  modules, `Ĥⁱ(G_K, A') ≅ Ĥ²⁻ⁱ(G_K, A)^∨`.

## Main statements

* `LocalField.exists_range_units_map_norm_le` (in `Reciprocity`): the local existence theorem,
  every open subgroup of finite index of `Kˣ` contains the norm group of a finite Galois
  extension.
* `LocalField.localTatePairing_perfect` (in `TateDuality.Perfectness`): the local Tate pairing of
  a finite module of order prime to the characteristic is perfect (Neukirch–Schmidt–Wingberg VII
  7.2.6).
* `LocalField.localEulerPoincare` (in `TateDuality.EulerPoincareWild`): Tate's local
  Euler–Poincaré formula `χ(G_K, A) = ‖#A‖_K` for a finite discrete module of order nonzero in
  `K` (Neukirch–Schmidt–Wingberg VII 7.3.1).

## Implementation notes

The abstract class-formation machinery is `CFT_clean`'s; nothing here redefines it.

The modules follow the chapters of the blueprint (`blueprint/src/content.tex`), from
`chap:foundations` to `chap:deliverables`, and then `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*
* J.-P. Serre, *Local Fields*, Chapters XII–XIII

## Tags

local class field theory, class formation, local reciprocity, Brauer group,
Tate–Nakayama duality
-/
