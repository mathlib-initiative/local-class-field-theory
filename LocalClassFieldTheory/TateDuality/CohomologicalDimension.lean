/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Cyclotomic.H2Cyclotomic

/-!
# The cohomological dimension of a local field is at most two

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and `A` a
finite discrete `G_K`-module, the profinite Tate cohomology `Ĥⁱ(G_K, A)` vanishes for `i ≥ 3`:
`cd(G_K) ≤ 2`.

## Main statements

* `LocalField.isZero_tateProfinite_of_three_le`: `Ĥⁱ(G_K, A) = 0` for `A` finite and discrete and
  `i ≥ 3`.

## Implementation notes

The proof (task `pt-23-cd-two`) reduces by dévissage along short exact sequences of finite modules
(the long exact sequence of `ContinuousCohomology.tateProfinite`) to `A` killed by a prime `ℓ`.
For `ℓ` nonzero in `K` it dimension-shifts from the degree-two anchor
`LocalField.h2CohMuIso : Ĥ²(G_K, μ_n) ≃+ (1/n)ℤ/ℤ` along the Kummer sequence
`0 → μ_n → C_K →ⁿ C_K → 0` (`SeparableClosure.kummerSequence`), using the divisibility of
`Br(K) = Ĥ²(G_K, C_K) ≃+ ℚ/ℤ` (`LocalField.brauerAddEquiv`). For `ℓ = char K > 0` the
`ℓ`-cohomological dimension is at most one (Artin–Schreier).

The statement is over `Rep ℤ Gal(SeparableClosure K/K)` and CFT_clean's profinite Tate
cohomology `ContinuousCohomology.tateProfinite`, the stack of `SeparableClosure.unitsRep` and
`LocalField.brauerAddEquiv`.

This file formalises the Stage 2 node `thm:cd-two` of blueprint chapter `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §1
* J.-P. Serre, *Galois Cohomology*, Chapter II, §2.2 and §5.3

## Tags

cohomological dimension, Galois cohomology, local field, Kummer sequence
-/

@[expose] public section

open CategoryTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **The cohomological dimension of a local field is at most two**: for `K` a nonarchimedean
local field, `A` a finite discrete `G_K`-module and `i ≥ 3`, the profinite Tate cohomology group
`Ĥⁱ(G_K, A) = tateProfinite A i` is zero.

Dévissage reduces to `A` killed by a prime `ℓ`. For `ℓ` nonzero in `K` the vanishing in degrees
`≥ 3` comes by dimension shifting from the top degree two, along the Kummer sequence
`0 → μ_n → C_K →ⁿ C_K → 0` and the degree-two anchor `Ĥ²(G_K, μ_n) ≃+ (1/n)ℤ/ℤ`
(`LocalField.h2CohMuIso`); for `ℓ = char K > 0` the `ℓ`-cohomological dimension of `G_K` is at
most one. -/
-- blueprint: thm:cd-two
-- SCAFFOLD (pt-01): statement only; the proof is task `pt-23-cd-two`.
theorem isZero_tateProfinite_of_three_le (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) {i : ℤ} (hi : 3 ≤ i) :
    Limits.IsZero (ContinuousCohomology.tateProfinite A i) := by
  sorry

end LocalField
