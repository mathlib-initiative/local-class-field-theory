/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Reciprocity
public import LocalClassFieldTheory.TateDuality.CartierDual
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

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
CFT_clean's whole-group invariant map `TateCohomology.invG` of the formation module. This invariant
map is the local invariant `inv_K = LocalField.brauerAddEquiv : Br(K) ≃+ ℚ/ℤ`
(`LocalField.invG_eq_brauerAddEquiv`), so the pairing is `(x, y) ↦ inv_K(x ∪ y)`. The perfectness
of the pairing (Neukirch–Schmidt–Wingberg VII 7.2.6, for `#A` prime to the characteristic of `K`)
is a later stage of the development.

## Main definitions

* `LocalField.localTatePairing`: the pairing `Ĥⁱ(G_K, A') →+ Ĥ²⁻ⁱ(G_K, A) →+ ℚ/ℤ`.

## Main statements

* `LocalField.invG_eq_brauerAddEquiv`: CFT_clean's invariant map `TateCohomology.invG` at the
  local formation module agrees with `LocalField.brauerAddEquiv`.
* `LocalField.coe_invLayer_formationModule_apply`: on each layer `H²(G_K/V, C_K^V)` of
  `Br(K)`, CFT_clean's layer invariant `ClassFieldTheory.invLayer` of the local formation module
  is the layer invariant `LocalField.brauerLayerInv` of `LocalField.brauerAddEquiv`.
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
(`LocalField.finite_tateProfinite_of_finite`, in `TateDuality.Finiteness`), and in degree `0` the
Tate group is the ordinary `H⁰` (`LocalField.tateProfiniteZeroIso`, in `TateDuality.DegreeZero`).
Nothing here uses either, so this file imports neither module.

`LocalField.invG_eq_brauerAddEquiv` is checked on the layers of the colimit
`Br(K) = colim_V H²(G_K/V, C_K^V)`. On the layer `V`, CFT_clean's `ClassFieldTheory.invLayer`
reads the formation module's invariant of the top layer `⊤/V` through its reindexing
`ClassFieldTheory.wholeGroupLayerIso`. That invariant is `inv_{F_V/F}` over the fixed field
`F = F_⊤` of `G_K` (`LocalField.layerInv`), a field of degree `1` over `K` with the local-field
structure extended from `K`, while `LocalField.brauerAddEquiv` is `inv_{F_V/K}` on the same layer.
The two are compared through the restriction along `F/K`
(`SeparableClosure.layerCohH2UnitsIso_wholeGroupLayerIso_inv`, `LocalField.inv_res`), so no
identification of `F` with `K` is needed.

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

namespace SeparableClosure

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **The top-layer bridge is the colimit-system bridge followed by restriction.** For an open
normal `V ⊴ G_K`, the layer bridge `SeparableClosure.layerCohH2UnitsIso` of the top layer `⊤/V`,
read on `H²(G_K/V, C_K^V)` through the inverse of CFT_clean's reindexing
`ClassFieldTheory.wholeGroupLayerIso`, is the colimit-system bridge
`SeparableClosure.quotientCohH2UnitsIso` followed by the restriction
`H²(Gal(F_V/K), F_Vˣ) → H²(Gal(F_V/F), F_Vˣ)` along `K ⊆ F`, where `F = F_⊤` is the fixed field
of `G_K` (a field of degree `1` over `K`, but not `K` itself).

All four maps are induced by compatible pairs (the two bridges are inverses of such maps), so it
suffices that the two composite pairs agree. On groups, `⊤/V → G_K/V → Gal(F_V/K)` and
`⊤/V → Gal(F_V/F) → Gal(F_V/K)` both send the class of `σ` to `σ|_{F_V}`
(`SeparableClosure.layerMulEquiv_mk_apply`); both coefficient maps are the inclusion
`F_Vˣ ⊆ C_K^V`. -/
-- blueprint: def:local-tate-pairing
theorem layerCohH2UnitsIso_wholeGroupLayerIso_inv (V : OpenNormalSubgroup G_K)
    (x : groupCohomology (Rep.quotientToInvariants (unitsRep K) (V : Subgroup G_K)) 2) :
    letI := fixedFieldAlgebra K
      (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
    haveI : IsScalarTower K (IntermediateField.fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (IntermediateField.fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := isGalois_fixedField K V
    (layerCohH2UnitsIso K ⊤ V.toOpenSubgroup le_top).hom.hom
        ((ClassFieldTheory.wholeGroupLayerIso (unitsRep K) V.toOpenSubgroup).inv.hom x) =
      (groupCohomology.galoisUnitsMap K
        (IntermediateField.fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (IntermediateField.fixedField (V : Subgroup G_K))
        (IntermediateField.fixedField (V : Subgroup G_K)) 2).hom
        ((quotientCohH2UnitsIso K V).hom.hom x) := by
  let := fixedFieldAlgebra K
    (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (IntermediateField.fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (IntermediateField.fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := isGalois_fixedField K V
  rw [layerCohH2UnitsIso, quotientCohH2UnitsIso]
  refine ModuleCat.hom_apply_eq_of_inv_comp_eq _ _ ?_ x
  rw [Iso.symm_inv, Iso.symm_inv, asIso_hom, asIso_hom, groupCohomology.galoisUnitsMap]
  refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans
    (groupCohomology.map_congr ?_ ?_ 2)).trans (groupCohomology.map_comp _ _ _ _ 2)
  · refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun σ => AlgEquiv.ext fun y =>
      Subtype.ext ?_)
    have h1 := AlgEquiv.restrictNormal_commutes σ.val
      (IntermediateField.fixedField (V : Subgroup G_K)) y
    have h2 := layerMulEquiv_mk_apply K ⊤ V.toOpenSubgroup le_top σ y
    have h3 := AlgEquiv.restrictNormal_commutes
      (AlgEquiv.restrictScalars K (layerMulEquiv K ⊤ V.toOpenSubgroup le_top (QuotientGroup.mk σ)))
      (IntermediateField.fixedField (V : Subgroup G_K)) y
    exact h1.trans (h2.symm.trans (congrArg Subtype.val h3).symm)
  · ext y
    rfl

end SeparableClosure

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

/-- **CFT_clean's layer invariant of the local formation module is the Brauer layer invariant.**
For an open normal `V ⊴ G_K` and `x ∈ H²(G_K/V, C_K^V)`, the invariant
`ClassFieldTheory.invLayer` of the local formation module, which CFT_clean reads off the top layer
`⊤/V` through its reindexing `ClassFieldTheory.wholeGroupLayerIso`, is, in `ℚ/ℤ`, the layer
invariant `LocalField.brauerLayerInv` of `Br(K)`: `inv_{F_V/K}(x)`, with `x` read in
`H²(Gal(F_V/K), F_Vˣ)` through `SeparableClosure.quotientCohH2UnitsIso`.

The formation module's invariant of the top layer is `inv_{F_V/F}` (`LocalField.layerInv`),
where `F = F_⊤` is the fixed field of `G_K`, read through the layer bridge of `⊤/V`. Read through
`ClassFieldTheory.wholeGroupLayerIso`, that bridge is the colimit-system bridge followed by the
restriction from `Gal(F_V/K)` to `Gal(F_V/F)`
(`SeparableClosure.layerCohH2UnitsIso_wholeGroupLayerIso_inv`), and since `[F : K] = 1` the
restriction does not change the invariant (`LocalField.inv_res`). -/
-- blueprint: def:local-tate-pairing
theorem coe_invLayer_formationModule_apply (V : OpenNormalSubgroup G_K)
    (x : groupCohomology (Rep.quotientToInvariants (unitsRep K) (V : Subgroup G_K)) 2) :
    (ClassFieldTheory.invLayer (unitsRep K) (formationModule K) V.toOpenSubgroup x :
        ClassFieldTheory.QModZ) = brauerLayerInv K V x := by
  have hcast {m n : ℕ} (h : m = n) (z : ClassFieldTheory.cyclicTarget m) :
      ((h ▸ z : ClassFieldTheory.cyclicTarget n) : ClassFieldTheory.QModZ) = z := by
    subst h
    rfl
  -- the fixed field `F` of `G_K`, with the local-field structure of `LocalField.layerInv`
  let := fixedFieldAlgebra K
    (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have := finiteDimensional_fixedField K ⊤
  let := valuativeRelOfFinite K (IntermediateField.fixedField ((⊤ : OpenSubgroup G_K) :
    Subgroup G_K))
  let := ValuativeRel.topologicalSpace (IntermediateField.fixedField ((⊤ : OpenSubgroup G_K) :
    Subgroup G_K))
  have : IsNonarchimedeanLocalField (IntermediateField.fixedField ((⊤ : OpenSubgroup G_K) :
      Subgroup G_K)) := isNonarchimedeanLocalField_of_finite K _
  have := valuativeExtension_valuativeRelOfFinite K
    (IntermediateField.fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
  have := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).1
  have := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).2
  have := finiteDimensional_fixedField K V.toOpenSubgroup
  have := isGalois_fixedField K V
  have : IsScalarTower K (IntermediateField.fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (IntermediateField.fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  -- `[F : K] = 1`
  have hF : Module.finrank K
      (IntermediateField.fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K)) = 1 := by
    rw [OpenSubgroup.toSubgroup_top, InfiniteGalois.fixedField_bot,
      IntermediateField.finrank_bot]
  rw [ClassFieldTheory.invLayer_apply, hcast, formationModule, coe_layerInv_apply,
    brauerLayerInv_apply, LinearEquiv.coe_toAddEquiv, ← LinearEquiv.coe_toAddEquiv_symm,
    LinearEquiv.coe_addEquiv_apply, Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, Iso.symm_hom,
    layerCohH2UnitsIso_wholeGroupLayerIso_inv, inv_res K _ _, hF, one_smul]

/-- **CFT_clean's invariant map at the local formation module is the local invariant**: the
whole-group invariant map `TateCohomology.invG` of the formation module
`LocalField.formationModule K` agrees on `Br(K) = Ĥ²(G_K, C_K)` with
`LocalField.brauerAddEquiv : Br(K) ≃+ ℚ/ℤ`. Hence the local Tate pairing
`LocalField.localTatePairing`, which is built from CFT_clean's pairings and so applies
`TateCohomology.invG` to the cup product, is `(x, y) ↦ inv_K(x ∪ y)`.

Every class of `Br(K) = colim_V H²(G_K/V, C_K^V)` comes from a layer `V`
(`TateCohomology.tateProfiniteι_jointly_surjective`). On the image of the layer `V`, the map
`TateCohomology.invG` is the formation module's invariant `inv_{G_K/V}`
(`TateCohomology.invG_tateProfiniteι`). That is the layer invariant `LocalField.brauerLayerInv K V`
(`LocalField.coe_invLayer_formationModule_apply`), which is also the value of
`LocalField.brauerAddEquiv` on that image (`LocalField.brauerAddEquiv_apply_layer`). -/
-- blueprint: def:local-tate-pairing
theorem invG_eq_brauerAddEquiv (x : ↥(ContinuousCohomology.tateProfinite (unitsRep K) 2)) :
    TateCohomology.invG (unitsRep K) (formationModule K) (isDiscrete_unitsRep K) x =
      brauerAddEquiv K x := by
  obtain ⟨V, y, rfl⟩ := TateCohomology.tateProfiniteι_jointly_surjective (unitsRep K) 2
    (by norm_num) x
  rw [TateCohomology.invG_tateProfiniteι, coe_invLayer_formationModule_apply, brauerLayerInv_apply]
  exact (brauerAddEquiv_apply_layer K V y).symm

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
