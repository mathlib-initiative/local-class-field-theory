/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
public import Mathlib.FieldTheory.Galois.Profinite
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap

/-!
# The module `(Kˢᵉᵖ)ˣ` and the layer bridge

Blueprint chapter `chap:foundations`, sections "The absolute Galois group and the module
`(Kˢᵉᵖ)ˣ`" and "The layer bridge".

For a field `K` let `G_K = Gal(Kˢᵉᵖ/K)` (with `Kˢᵉᵖ = SeparableClosure K` and the Krull topology)
and `C_K = (Kˢᵉᵖ)ˣ`, written additively, as a `ℤ`-linear representation of `G_K`. For open
subgroups `V ≤ U` of `G_K` with fixed fields `F_U ⊆ F_V`, CFT_clean's layer groups
`Ĥⁿ(U/V, C_K^V)` (`ClassFieldTheory.layerCohH2`/`layerCohH1`) are identified with the Galois
cohomology `Hⁿ(Gal(F_V/F_U), F_Vˣ)` of the finite subextension.

The fixed fields are intermediate fields of `Kˢᵉᵖ / K`; for `V ≤ U` the algebra structure
`F_U → F_V` is the inclusion (`SeparableClosure.fixedFieldAlgebra`).

## Main declarations

* `SeparableClosure.unitsRep`: the `G_K`-module `C_K` (`def:units-rep`).
* `SeparableClosure.layerMulEquiv`: `U/V ≃* Gal(F_V/F_U)` (`def:layer-galois-equiv`).
* `SeparableClosure.layerCohH2UnitsIso`, `layerCohH1UnitsIso`: the layer bridge
  (`thm:layer-coeff-iso`).
-/

@[expose] public section

open CategoryTheory IntermediateField ClassFieldTheory Module

namespace SeparableClosure

variable (K : Type) [Field K]

/-- `G_K = Gal(Kˢᵉᵖ/K)`. -/
local notation "G_K" => Gal(SeparableClosure K/K)

/-- `C_K = (Kˢᵉᵖ)ˣ`, written additively, as a `ℤ`-linear representation of
`G_K = Gal(Kˢᵉᵖ/K)` (`Rep.ofMulDistribMulAction`, via Mathlib's `Rep.ofAlgebraAutOnUnits`). -/
-- blueprint: def:units-rep
noncomputable abbrev unitsRep : Rep ℤ G_K :=
  Rep.ofAlgebraAutOnUnits K (SeparableClosure K)

/-- `C_K` is a discrete `G_K`-module: the stabiliser of every element is open. -/
-- blueprint: thm:units-rep-discrete
theorem isDiscrete_unitsRep : ContinuousCohomology.IsDiscrete (unitsRep K) :=
  sorry

/-- `C_K^{G_K} = Kˣ`: the `G_K`-invariants of `C_K` are additively equivalent to `Kˣ` via the
inclusion `K ⊆ Kˢᵉᵖ`. -/
-- blueprint: thm:units-invariants
noncomputable def unitsRepInvariantsEquiv : classInv (unitsRep K) ≃+ Additive Kˣ :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Additive.ofMul (Units.map (algebraMap K (SeparableClosure K) : K →*
          SeparableClosure K) x.toMul), fun σ => by
            apply Additive.toMul.injective
            apply Units.ext
            exact σ.commutes _⟩
       map_zero' := Subtype.ext (by simp; rfl)
       map_add' := fun x y => Subtype.ext (by simp [toMul_add]; rfl) } :
      Additive Kˣ →+ classInv (unitsRep K))
    sorry).symm

/-- For a closed subgroup `U ≤ G_K` with fixed field `F_U`, the `U`-invariants of `C_K|_U` are
additively equivalent to `F_Uˣ` via `F_U ⊆ Kˢᵉᵖ`. -/
-- blueprint: thm:units-invariants
noncomputable def unitsRepInvariantsEquivFixedField (U : Subgroup G_K)
    (hU : IsClosed (U : Set G_K)) :
    classInv (Rep.res U.subtype (unitsRep K)) ≃+ Additive (fixedField U)ˣ :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Additive.ofMul (Units.map ((fixedField U).val : fixedField U →*
          SeparableClosure K) x.toMul), fun σ => by
            apply Additive.toMul.injective
            apply Units.ext
            exact (mem_fixedField_iff U _).1 (x.toMul : fixedField U).2 σ σ.2⟩
       map_zero' := Subtype.ext (by simp; rfl)
       map_add' := fun x y => Subtype.ext (by simp [toMul_add]; rfl) } :
      Additive (fixedField U)ˣ →+ classInv (Rep.res U.subtype (unitsRep K)))
    sorry).symm

/-- For an open subgroup `U ≤ G_K`, the fixed field `F_U` is a finite extension of `K`. -/
-- blueprint: thm:open-subgroup-fixed-field
theorem finiteDimensional_fixedField (U : OpenSubgroup G_K) :
    FiniteDimensional K (fixedField (U : Subgroup G_K)) :=
  sorry

/-- The algebra structure `F_U → F_V` of fixed fields, for subgroups `V ≤ U` of `G_K`, given by
the inclusion of intermediate fields. -/
-- blueprint: thm:open-subgroup-fixed-field
noncomputable abbrev fixedFieldAlgebra {U V : Subgroup G_K} (h : V ≤ U) :
    Algebra (fixedField U) (fixedField V) :=
  (IntermediateField.inclusion (fixedField_antitone h)).toRingHom.toAlgebra

/-- For open `V ≤ U` with `V` normal in `U`, `F_V / F_U` is a finite Galois extension. -/
-- blueprint: thm:open-subgroup-fixed-field
theorem isGalois_fixedField_of_normal (U V : OpenSubgroup G_K)
    (hVU : V ≤ U) [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    FiniteDimensional (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) ∧
      IsGalois (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) :=
  sorry

/-- For open `V ≤ U` with `V` normal in `U`, restriction `σ ↦ σ|_{F_V}` induces a group
isomorphism `U/V ≃* Gal(F_V/F_U)`. -/
-- blueprint: def:layer-galois-equiv
noncomputable def layerMulEquiv (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    (↥(U : Subgroup G_K) ⧸ (V : Subgroup G_K).subgroupOf (U : Subgroup G_K)) ≃*
      Gal(fixedField (V : Subgroup G_K)/fixedField (U : Subgroup G_K)) :=
  sorry

/-- The layer index is the degree of the corresponding finite subextension:
`[U : V] = [F_V : F_U]`. -/
-- blueprint: thm:layer-index
theorem layerIndex_eq_finrank (U V : OpenSubgroup G_K) (hVU : V ≤ U) :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    layerIndex U V = finrank (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) :=
  sorry

/-- The layer index of open subgroups `V ≤ U` of `G_K` is nonzero. -/
-- blueprint: thm:layer-index
theorem layerIndex_ne_zero (U V : OpenSubgroup G_K) (hVU : V ≤ U) :
    layerIndex U V ≠ 0 :=
  sorry

/-- **Layer bridge, degree two**: for open `V ≤ U` with `V` normal in `U`,
`Ĥ²(U/V, C_K^V) ≅ H²(Gal(F_V/F_U), F_Vˣ)`, induced by the compatible pair
(`U/V ≃* Gal(F_V/F_U)`, `C_K^V = F_Vˣ`). -/
-- blueprint: thm:layer-coeff-iso
noncomputable def layerCohH2UnitsIso (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    layerCohH2 (unitsRep K) U V hVU ≅
      groupCohomology (Rep.ofAlgebraAutOnUnits (fixedField (U : Subgroup G_K))
        (fixedField (V : Subgroup G_K))) 2 :=
  sorry

/-- **Layer bridge, degree one**: for open `V ≤ U` with `V` normal in `U`,
`Ĥ¹(U/V, C_K^V) ≅ H¹(Gal(F_V/F_U), F_Vˣ)`. -/
-- blueprint: thm:layer-coeff-iso
noncomputable def layerCohH1UnitsIso (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    layerCohH1 (unitsRep K) U V hVU ≅
      groupCohomology (Rep.ofAlgebraAutOnUnits (fixedField (U : Subgroup G_K))
        (fixedField (V : Subgroup G_K))) 1 :=
  sorry

/-- The layer bridge carries CFT_clean's inflation `layerInf` to the Galois-cohomology inflation
`map_{F_V/F_U → F_W/F_U}`, for open `W ≤ V ≤ U` normal in `U`. -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem layerCohH2UnitsIso_inf (U V W : OpenSubgroup G_K)
    (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    [((W : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    (x : layerCohH2 (unitsRep K) U V hVU) :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
    haveI : IsScalarTower (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := (isGalois_fixedField_of_normal K U V hVU).2
    (layerCohH2UnitsIso K U W (hWV.trans hVU)).hom.hom
        ((layerInf (unitsRep K) U V W hWV hVU).hom x) =
      (groupCohomology.galoisUnitsMap (fixedField (U : Subgroup G_K))
        (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) 2).hom
        ((layerCohH2UnitsIso K U V hVU).hom.hom x) :=
  sorry

/-- The layer bridge carries CFT_clean's restriction `layerRes` to the Galois-cohomology
restriction `map_{F_W/F_U → F_W/F_V}`, for open `W ≤ V ≤ U` with `V, W` normal in `U` and `W`
normal in `V`. -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem layerCohH2UnitsIso_res (U V W : OpenSubgroup G_K)
    (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    [((W : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    [((W : Subgroup G_K).subgroupOf (V : Subgroup G_K)).Normal]
    (x : layerCohH2 (unitsRep K) U W (hWV.trans hVU)) :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
    haveI : IsScalarTower (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := (isGalois_fixedField_of_normal K U W (hWV.trans hVU)).2
    (layerCohH2UnitsIso K V W hWV).hom.hom ((layerRes (unitsRep K) U V W hWV hVU).hom x) =
      (groupCohomology.galoisUnitsMap (fixedField (U : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (W : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) 2).hom
        ((layerCohH2UnitsIso K U W (hWV.trans hVU)).hom.hom x) :=
  sorry

end SeparableClosure
