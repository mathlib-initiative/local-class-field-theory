/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Basic
public import LocalClassFieldTheory.Foundations.Layers
public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

/-!
# Finiteness of the Galois cohomology of a finite module

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and `A` a
finite discrete `G_K`-module of order prime to the characteristic of `K`, every profinite Tate
cohomology group `Ĥⁱ(G_K, A)` (`ContinuousCohomology.tateProfinite A i`, `i ∈ ℤ`) is finite.

The order hypothesis is necessary: for `K` of characteristic `p > 0`, Artin–Schreier theory gives
`H¹(G_K, ℤ/pℤ) ≅ K / ℘(K)` with `℘(x) = xᵖ - x`, which is infinite. It is automatic when `K` has
characteristic zero.

## Main statements

* `LocalField.finite_tateProfinite_of_finite`: `Ĥⁱ(G_K, A)` is finite for every `i ∈ ℤ`, when `A`
  is finite and discrete with `#A` nonzero in `K`.

## Implementation notes

The degrees split as follows (task `pt-22-finite-cohomology`). In degrees `i < 0` the group
vanishes: it is the limit of the finite layers `Ĥⁱ(G_K/V, A^V)` along deflation, whose transition
maps factor through the coefficient norm `N_{U/V} = [U : V]` once `U` acts trivially on `A`, hence
are eventually zero. In degree `0` it is `A^{G_K}` (`LocalField.tateProfiniteZeroIso`), and in
degrees `i ≥ 3` it vanishes (`LocalField.isZero_tateProfinite_of_three_le`). In degrees `1` and `2`
finiteness is arithmetic, not formal (the inflation colimit of the finite layers `Hⁱ(G_K/V, A^V)`
does not stabilise for a formal reason): after dévissage to `A` killed by a prime `ℓ ≠ char K`,
restriction to an open subgroup `H` of index prime to `ℓ` is injective (corestriction after
restriction is multiplication by the index), over `H` the module `A` is an iterated extension of
copies of `μ_ℓ`, and Kummer theory computes the cohomology of `μ_ℓ` over the fixed field `K'` of `H`
(`K'ˣ / K'ˣ^ℓ` in degree one, `Br(K')[ℓ]` in degree two), which is finite.

The statement is over `Rep ℤ Gal(SeparableClosure K/K)` and CFT_clean's profinite Tate
cohomology `ContinuousCohomology.tateProfinite`, the stack of `SeparableClosure.unitsRep` and
`LocalField.brauerAddEquiv`. The local-field hypothesis is essential too: `H¹(G_ℚ, ℤ/2ℤ)` is
infinite.

This file formalises the Stage 2 node `thm:finite-cohomology-finite` of blueprint chapter
`chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §1 and §2
* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.2

## Tags

Galois cohomology, local field, finite module, finiteness
-/

@[expose] public section

open CategoryTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **Finiteness of the cohomology of a finite module**: for `K` a nonarchimedean local field, `A`
a finite discrete `G_K`-module whose order `#A` is nonzero in `K` (prime to the characteristic of
`K`; automatic in characteristic zero) and every `i ∈ ℤ`, the profinite Tate cohomology group
`Ĥⁱ(G_K, A) = tateProfinite A i` is finite.

In degrees `i < 0` it vanishes (the deflation transition maps eventually factor through
multiplication by an index divisible by `#A`), in degree `0` it is `A^{G_K}`, and in degrees
`i ≥ 3` it vanishes (`cd(G_K) ≤ 2`). In degrees `1` and `2` it is the arithmetic finiteness of the
local field `K` (Kummer theory, after reduction to `A` killed by a prime `ℓ` and restriction to an
open subgroup of index prime to `ℓ`). Without the order hypothesis the statement fails:
`H¹(G_K, ℤ/pℤ)` is infinite when `K` has characteristic `p > 0`. -/
-- blueprint: thm:finite-cohomology-finite
-- SCAFFOLD (pt-01): statement only; the proof is task `pt-22-finite-cohomology`.
theorem finite_tateProfinite_of_finite (A : Rep ℤ G_K) [Finite A] [NeZero (Nat.card A : K)]
    (hA : ContinuousCohomology.IsDiscrete A) (i : ℤ) :
    Finite (ContinuousCohomology.tateProfinite A i) := by
  sorry

end LocalField
