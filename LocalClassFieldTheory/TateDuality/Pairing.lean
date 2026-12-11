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

The pairing is CFT_clean's duality pairing at the local formation module `C = C_K`
(`LocalField.formationModule`): `TateCohomology.dualityPairing` for `i ≤ 0`,
`TateCohomology.dualityPairing₁` for `i = 1` and `TateCohomology.dualityPairing₂` for `i ≥ 2`.
Each is the profinite cup product for the evaluation pairing `A' ⊗ A → C_K`, followed by
CFT_clean's whole-group invariant map `TateCohomology.invG` of the formation module. That this
invariant map is the local invariant `inv_K = LocalField.brauerAddEquiv : Br(K) ≃+ ℚ/ℤ` is the
one open statement of this file (`LocalField.invG_eq_brauerAddEquiv`). The perfectness of the
pairing (Neukirch–Schmidt–Wingberg VII 7.2.6, for `#A` prime to the characteristic of `K`) is a
later stage of the development.

## Main definitions

* `LocalField.localTatePairing`: the pairing `Ĥⁱ(G_K, A') →+ Ĥ²⁻ⁱ(G_K, A) →+ ℚ/ℤ`.

## Main statements

* `LocalField.invG_eq_brauerAddEquiv`: CFT_clean's invariant map `TateCohomology.invG` at the
  local formation module agrees with `LocalField.brauerAddEquiv`.
* `LocalField.localTatePairing_of_nonpos`, `LocalField.localTatePairing_of_eq_one`,
  `LocalField.localTatePairing_of_two_le`: the pairing in the degree ranges `i ≤ 0`, `i = 1` and
  `i ≥ 2`.

## Implementation notes

The pairing is bi-additive, in the curried form `→+ →+` of CFT_clean's
`TateCohomology.dualityPairing`, whose statements are over `TateCohomology.homRep A C`;
`LocalField.cartierDual K A` is reducibly `TateCohomology.homRep A (SeparableClosure.unitsRep K)`.
It is defined by cases on `i`, as CFT_clean's `ClassFieldTheory.nakayamaTateProfinite` is. For
`i = 1`, `TateCohomology.dualityPairing₁` pairs the degree-`1` groups, so `x` and `y` are moved to
degree `1` by `eqToHom` along `i = 1` and `2 - i = 1`. The definition does not rely on `2 - 1`
reducing to `1` by unfolding `Int.sub`.

For `A` finite and discrete with `#A` prime to the characteristic of `K` both groups are finite
(`LocalField.finite_tateProfinite_of_finite`), and in degree `0` the Tate group is the ordinary
`H⁰` (`LocalField.tateProfiniteZeroIso`).

The local-field instance arguments are binders of `LocalField.localTatePairing` itself rather than
section variables, so that its signature does not depend on what its body mentions: a definition
takes only the section variables that its type or body mentions. The theorems of this file take
them as section variables, which their statements need (through `LocalField.formationModule` or
`LocalField.brauerAddEquiv`).

This file formalises the Stage 3 node `def:local-tate-pairing` of blueprint chapter
`chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §2
* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.2

## Tags

local Tate duality, cup product, Cartier dual, Brauer group, local field
-/

@[expose] public section

open CategoryTheory SeparableClosure

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **The local Tate pairing** of a finite `G_K`-module `A`, in degree `i ∈ ℤ`: the bi-additive map
`Ĥⁱ(G_K, A') × Ĥ²⁻ⁱ(G_K, A) → ℚ/ℤ`, `(x, y) ↦ inv_K(x ∪ y)`, where `A' = cartierDual K A` is the
Cartier dual, `x ∪ y ∈ Ĥ²(G_K, C_K) = Br(K)` is the profinite cup product for the evaluation
pairing `A' ⊗ A → C_K`, and `inv_K : Br(K) ≃+ ℚ/ℤ` is the local invariant.

It is CFT_clean's duality pairing at the local formation module `C = C_K`
(`LocalField.formationModule`), according as `i ≤ 0`, `i = 1` or `i ≥ 2`:
`TateCohomology.dualityPairing`, `TateCohomology.dualityPairing₁` (with `x` and `y` read in degree
`1`) or `TateCohomology.dualityPairing₂` (`LocalField.localTatePairing_of_nonpos`,
`LocalField.localTatePairing_of_eq_one`, `LocalField.localTatePairing_of_two_le`). These pairings
apply CFT_clean's invariant map `TateCohomology.invG` of the formation module to the cup product.
That this map is the local invariant `inv_K = LocalField.brauerAddEquiv` is
`LocalField.invG_eq_brauerAddEquiv`. -/
-- blueprint: def:local-tate-pairing
noncomputable def localTatePairing [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : Rep ℤ G_K) [Finite A] (i : ℤ) :
    ↥(ContinuousCohomology.tateProfinite (cartierDual K A) i) →+
      ↥(ContinuousCohomology.tateProfinite A (2 - i)) →+ ClassFieldTheory.QModZ :=
  if hi : i ≤ 0 then
    TateCohomology.dualityPairing A (unitsRep K) (formationModule K) (isDiscrete_unitsRep K) i hi
  else if h1 : i = 1 then
    ((TateCohomology.dualityPairing₁ A (unitsRep K) (formationModule K)
          (isDiscrete_unitsRep K)).comp
        (eqToHom (congrArg (ContinuousCohomology.tateProfinite (cartierDual K A))
          h1)).hom.toAddMonoidHom).compl₂
      (eqToHom (congrArg (ContinuousCohomology.tateProfinite A)
        (show 2 - i = 1 by omega))).hom.toAddMonoidHom
  else
    TateCohomology.dualityPairing₂ A (unitsRep K) (formationModule K) (isDiscrete_unitsRep K) i
      (by omega)

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **CFT_clean's invariant map at the local formation module is the local invariant**: the
whole-group invariant map `TateCohomology.invG` of the formation module
`LocalField.formationModule K` agrees on `Br(K) = Ĥ²(G_K, C_K)` with
`LocalField.brauerAddEquiv : Br(K) ≃+ ℚ/ℤ`. Hence the local Tate pairing
`LocalField.localTatePairing`, which is built from CFT_clean's pairings and so applies
`TateCohomology.invG` to the cup product, is `(x, y) ↦ inv_K(x ∪ y)`.

Both maps are induced on the colimit `Br(K) = colim_U H²(G_K/U, C_K^U)` by layer invariant maps,
and every class of `Br(K)` comes from a layer. On the image of the layer `U`, the map
`TateCohomology.invG` is the formation module's `inv_{G_K/U}`
(`TateCohomology.invG_tateProfiniteι`): the invariant of the top layer (`LocalField.layerInv` at
`U = ⊤`), read through CFT_clean's reindexing `ClassFieldTheory.wholeGroupLayerIso`. On the same
image `LocalField.brauerAddEquiv` is `inv_{F_U/K}`, read through
`SeparableClosure.quotientCohH2UnitsIso` (`LocalField.brauerAddEquiv_apply_layer`). Comparing
the two needs both bridges and the identification of the fixed field of `G_K` with `K`. -/
-- blueprint: def:local-tate-pairing
-- SCAFFOLD (pt-01): statement only; the proof is task `pt-31-local-tate-pairing`.
theorem invG_eq_brauerAddEquiv (x : ↥(ContinuousCohomology.tateProfinite (unitsRep K) 2)) :
    TateCohomology.invG (unitsRep K) (formationModule K) (isDiscrete_unitsRep K) x =
      brauerAddEquiv K x := by
  sorry

/-- In degrees `i ≤ 0` the local Tate pairing is CFT_clean's `TateCohomology.dualityPairing` at
the local formation module. -/
theorem localTatePairing_of_nonpos (A : Rep ℤ G_K) [Finite A] {i : ℤ} (hi : i ≤ 0) :
    localTatePairing K A i =
      TateCohomology.dualityPairing A (unitsRep K) (formationModule K) (isDiscrete_unitsRep K) i
        hi := by
  rw [localTatePairing, dite_eq_left hi]

/-- In degree `i = 1` the local Tate pairing is CFT_clean's `TateCohomology.dualityPairing₁` at the
local formation module, with `x ∈ Ĥⁱ(G_K, A')` and `y ∈ Ĥ²⁻ⁱ(G_K, A)` read in degree `1` through
`eqToHom`. -/
theorem localTatePairing_of_eq_one (A : Rep ℤ G_K) [Finite A] {i : ℤ} (hi : i = 1)
    (x : ↥(ContinuousCohomology.tateProfinite (cartierDual K A) i))
    (y : ↥(ContinuousCohomology.tateProfinite A (2 - i))) :
    localTatePairing K A i x y =
      TateCohomology.dualityPairing₁ A (unitsRep K) (formationModule K) (isDiscrete_unitsRep K)
        ((eqToHom (congrArg (ContinuousCohomology.tateProfinite (cartierDual K A)) hi)).hom x)
        ((eqToHom (congrArg (ContinuousCohomology.tateProfinite A)
          (show 2 - i = 1 by omega))).hom y) := by
  rw [localTatePairing, dite_eq_right (by omega), dite_eq_left hi, AddMonoidHom.compl₂_apply,
    AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe]

/-- In degrees `i ≥ 2` the local Tate pairing is CFT_clean's `TateCohomology.dualityPairing₂` at
the local formation module. -/
theorem localTatePairing_of_two_le (A : Rep ℤ G_K) [Finite A] {i : ℤ} (hi : 2 ≤ i) :
    localTatePairing K A i =
      TateCohomology.dualityPairing₂ A (unitsRep K) (formationModule K) (isDiscrete_unitsRep K) i
        hi := by
  rw [localTatePairing, dite_eq_right (by omega), dite_eq_right (by omega)]

end LocalField
