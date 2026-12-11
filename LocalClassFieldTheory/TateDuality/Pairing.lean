/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Reciprocity
public import LocalClassFieldTheory.TateDuality.CartierDual
public import LocalClassFieldTheory.TateDuality.DegreeZero
public import LocalClassFieldTheory.TateDuality.Finiteness
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing

/-!
# The local Tate pairing of a finite Galois module

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)`, a finite
`G_K`-module `A` with Cartier dual `A' = Hom(A, C_K)` (`LocalField.cartierDual`) and `i ∈ ℤ`, the
**local Tate pairing** is the cup product followed by the local invariant:
`Ĥⁱ(G_K, A') × Ĥ²⁻ⁱ(G_K, A) → Ĥ²(G_K, C_K) = Br(K) ≃ ℚ/ℤ`.

The cup product is CFT_clean's profinite cup for the evaluation pairing `A' ⊗ A → C_K`
(`TateCohomology.dualityPairing` for `i ≤ 0`, `TateCohomology.dualityPairing₁` for `i = 1`,
`TateCohomology.dualityPairing₂` for `i ≥ 2`, at the formation module `C = C_K`), and the
invariant is `LocalField.brauerAddEquiv : Br(K) ≃+ ℚ/ℤ`. This file assembles the pairing; its
perfectness (Neukirch–Schmidt–Wingberg VII 7.2.6, for `#A` prime to the characteristic of `K`) is
a later stage of the development.

## Main definitions

* `LocalField.localTatePairing`: the pairing `Ĥⁱ(G_K, A') →+ Ĥ²⁻ⁱ(G_K, A) →+ ℚ/ℤ`.

## Implementation notes

The pairing is bi-additive, in the curried form `→+ →+` of CFT_clean's
`TateCohomology.dualityPairing`, whose statements are over
`TateCohomology.homRep A C`; `LocalField.cartierDual K A` is reducibly
`TateCohomology.homRep A (SeparableClosure.unitsRep K)`. For `A` finite and discrete with `#A`
prime to the characteristic of `K` both groups are finite
(`LocalField.finite_tateProfinite_of_finite`), and in degree `0` the Tate group is the ordinary
`H⁰` (`LocalField.tateProfiniteZeroIso`).

The local-field instance arguments are binders of `LocalField.localTatePairing` itself rather than
section variables: a definition takes only the section variables that its type or body mentions,
and the invariant `LocalField.brauerAddEquiv` needs them.

This file formalises the Stage 3 node `def:local-tate-pairing` of blueprint chapter
`chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §2
* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.2

## Tags

local Tate duality, cup product, Cartier dual, Brauer group, local field
-/

@[expose] public section

open CategoryTheory

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **The local Tate pairing** of a finite `G_K`-module `A`, in degree `i ∈ ℤ`: the bi-additive map
`Ĥⁱ(G_K, A') × Ĥ²⁻ⁱ(G_K, A) → ℚ/ℤ`, `(x, y) ↦ inv_K(x ∪ y)`, where `A' = cartierDual K A` is the
Cartier dual, `x ∪ y ∈ Ĥ²(G_K, C_K) = Br(K)` is the profinite cup product for the evaluation
pairing `A' ⊗ A → C_K`, and `inv_K = LocalField.brauerAddEquiv` is the local invariant.

It is assembled from CFT_clean's duality pairings at the formation module `C = C_K`
(`TateCohomology.dualityPairing`, `TateCohomology.dualityPairing₁`,
`TateCohomology.dualityPairing₂`, according as `i ≤ 0`, `i = 1`, `i ≥ 2`), with the invariant map
`LocalField.brauerAddEquiv` on `Br(K)`. -/
-- blueprint: def:local-tate-pairing
-- SCAFFOLD (pt-01): signature only; the construction is task `pt-31-local-tate-pairing`.
noncomputable def localTatePairing [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : Rep ℤ G_K) [Finite A] (i : ℤ) :
    ↥(ContinuousCohomology.tateProfinite (cartierDual K A) i) →+
      ↥(ContinuousCohomology.tateProfinite A (2 - i)) →+ ClassFieldTheory.QModZ := by
  sorry

end LocalField
