/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.InvariantMap.Basic

/-!
# Compatibility squares

Blueprint chapter `chap:compat`.

The local invariant map is compatible with inflation (`inv_{L'/K} ∘ infl = inv_{L/K}`) and with
restriction (`inv_{L/K'} ∘ res = [K' : K] · inv_{L/K}`). Transported along the layer bridge, these
give the layer invariant maps `LocalField.layerInv` on CFT_clean's layers together with the exact
inflation and restriction squares of `ClassFieldTheory.FormationModule`.
-/

@[expose] public section

open CategoryTheory ValuativeRel Module ClassFieldTheory IntermediateField

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Invariants and inflation.** For `K ⊆ L ⊆ L'` with `L / K`, `L' / K` finite Galois and
`x ∈ H²(Gal(L/K), Lˣ)`, `inv_{L'/K}(infl x) = inv_{L/K}(x)` in `ℚ/ℤ` (i.e.
`inv_{L'/K} ∘ infl = incl ∘ inv_{L/K}` with `incl : (1/[L:K])ℤ/ℤ ↪ (1/[L':K])ℤ/ℤ`). -/
-- blueprint: thm:inv-inf
theorem inv_inf (L L' : Type) [Field L] [Field L'] [Algebra K L] [Algebra K L'] [Algebra L L']
    [IsScalarTower K L L'] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L']
    [IsGalois K L'] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    (inv K L' ((groupCohomology.galoisUnitsMap K K L L' 2).hom x) : QModZ) = inv K L x := by
  let := valuativeRelOfFinite K (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
  let := ValuativeRel.topologicalSpace (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
  have := isNonarchimedeanLocalField_of_finite K
    (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
  have := valuativeExtension_valuativeRelOfFinite K
    (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
  have hKn : IsUnramified K (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L)) :=
    isUnramified_unramifiedOfDegree_of_isAlgClosed K _ finrank_pos.ne'
  -- `x` and some `y₀ ∈ H²(Gal(Kₙ/K), Kₙˣ)` have the same inflation to `LKₙ`, `n = [L : K]`
  obtain ⟨y₀, hy₀⟩ : (groupCohomology.galoisUnitsMap K K L (unramifiedCompositum K L) 2).hom x ∈
      LinearMap.range (groupCohomology.galoisUnitsMap K K
        (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
        (unramifiedCompositum K L) 2).hom := by
    rw [range_galoisUnitsMap_unramifiedCompositum]
    exact ⟨x, rfl⟩
  rw [inv_eq_invUnramified_of_inf_eq (N := unramifiedCompositum K L) hKn x y₀ hy₀.symm]
  -- a common finite Galois extension `E ⊇ L', LKₙ` of `K`, compatibly over `L`
  have : FiniteDimensional L (unramifiedCompositum K L) :=
    Module.Finite.of_restrictScalars_finite K L _
  let ι : unramifiedCompositum K L →ₐ[L] AlgebraicClosure L' := IsAlgClosed.lift
  let f : L' →ₐ[K] AlgebraicClosure L' := IsScalarTower.toAlgHom K L' (AlgebraicClosure L')
  let g : unramifiedCompositum K L →ₐ[K] AlgebraicClosure L' := ι.restrictScalars K
  let E : IntermediateField K (AlgebraicClosure L') := f.fieldRange ⊔ g.fieldRange
  have : IsGalois K E := IntermediateField.isGalois_sup_fieldRange f g
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_sup_fieldRange f g
  let fE : L' →ₐ[K] E := f.codRestrict E.toSubalgebra fun z =>
    le_sup_left (a := f.fieldRange) ⟨z, rfl⟩
  let gE : unramifiedCompositum K L →ₐ[K] E := g.codRestrict E.toSubalgebra fun z =>
    le_sup_right (b := g.fieldRange) ⟨z, rfl⟩
  let : Algebra L' E := fE.toAlgebra
  let : Algebra (unramifiedCompositum K L) E := gE.toAlgebra
  let : Algebra L E := ((algebraMap L' E).comp (algebraMap L L')).toAlgebra
  let : Algebra (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L)) E :=
    ((algebraMap (unramifiedCompositum K L) E).comp
      (algebraMap (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
        (unramifiedCompositum K L))).toAlgebra
  have : IsScalarTower K L' E := IsScalarTower.of_algebraMap_eq fun z => (fE.commutes z).symm
  have : IsScalarTower K (unramifiedCompositum K L) E :=
    IsScalarTower.of_algebraMap_eq fun z => (gE.commutes z).symm
  have : IsScalarTower L L' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
      (unramifiedCompositum K L) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq K L' E, IsScalarTower.algebraMap_eq K L L']
    rfl
  have : IsScalarTower K (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L)) E :=
    IsScalarTower.of_algebraMap_eq' <| by
      rw [IsScalarTower.algebraMap_eq K (unramifiedCompositum K L) E,
        IsScalarTower.algebraMap_eq K (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
          (unramifiedCompositum K L)]
      rfl
  have : IsScalarTower L (unramifiedCompositum K L) E :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext <|
      (IsScalarTower.algebraMap_apply L L' (AlgebraicClosure L') a).symm.trans (ι.commutes a).symm
  -- in `E`: `infl_{L' → E}(infl_{L → L'} x) = infl_{L → E} x = infl_{Kₙ → E} y₀`
  have h₁ := groupCohomology.galoisUnitsMap_comp K K
    (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L)) (unramifiedCompositum K L) K E 2
  have h₂ := groupCohomology.galoisUnitsMap_comp K K L (unramifiedCompositum K L) K E 2
  have h₃ := groupCohomology.galoisUnitsMap_comp K K L L' K E 2
  refine inv_eq_invUnramified_of_inf_eq (N := E) hKn _ y₀ ?_
  rw [← h₁, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, h₃, ← h₂, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, hy₀]

/-- **Invariants and restriction.** For `K ⊆ K' ⊆ L` with `L / K` finite Galois and
`x ∈ H²(Gal(L/K), Lˣ)`, `inv_{L/K'}(res x) = [K' : K] · inv_{L/K}(x)` in `ℚ/ℤ`. -/
-- blueprint: thm:inv-res
theorem inv_res (K' : Type) [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] [Algebra K K'] [ValuativeExtension K K']
    [FiniteDimensional K K'] (L : Type) [Field L] [Algebra K L] [Algebra K' L]
    [IsScalarTower K K' L] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L]
    [IsGalois K' L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    (inv K' L ((groupCohomology.galoisUnitsMap K K' L L 2).hom x) : QModZ) =
      finrank K K' • (inv K L x : QModZ) :=
  sorry

/-- The **layer invariant map** `inv_{U/V} : Ĥ²(U/V, C_K^V) ≃+ (1/[U:V])ℤ/ℤ` for open
`V ⊴ U ≤ G_K`: the transport of `inv_{F_V/F_U}` along the layer bridge
`SeparableClosure.layerCohH2UnitsIso` and `[U : V] = [F_V : F_U]`
(`SeparableClosure.layerIndex_eq_finrank`). The finite extension `F_U / K` carries its unique
local-field structure (`LocalField.valuativeRelOfFinite`,
`LocalField.isNonarchimedeanLocalField_of_finite`). -/
-- blueprint: def:layer-inv
noncomputable def layerInv (U V : OpenSubgroup Gal(SeparableClosure K/K)) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal] :
    layerCohH2 (SeparableClosure.unitsRep K) U V hVU ≃+ cyclicTarget (layerIndex U V) :=
  letI := SeparableClosure.fixedFieldAlgebra K
    (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
  haveI := SeparableClosure.finiteDimensional_fixedField K U
  letI := valuativeRelOfFinite K (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
  letI := ValuativeRel.topologicalSpace (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
  haveI : IsNonarchimedeanLocalField (fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
    isNonarchimedeanLocalField_of_finite K _
  haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
  haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).2
  (SeparableClosure.layerCohH2UnitsIso K U V hVU).toLinearEquiv.toAddEquiv.trans
    ((inv (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        (fixedField (V : Subgroup Gal(SeparableClosure K/K)))).trans
      (AddEquiv.addSubgroupCongr
        (congrArg cyclicTarget (SeparableClosure.layerIndex_eq_finrank K U V hVU).symm)))

/-- **Inflation square on the layers**: `inv_{U/W} ∘ layerInf = cyclicIncl ∘ inv_{U/V}` for open
`W ≤ V ≤ U` normal in `U` (the exact shape of `ClassFieldTheory.FormationModule.inf_square`). -/
-- blueprint: thm:layer-inv-inf
theorem layerInv_inf (U V W : OpenSubgroup Gal(SeparableClosure K/K)) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    [((W : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    (x : layerCohH2 (SeparableClosure.unitsRep K) U V hVU) :
    layerInv K U W (hWV.trans hVU) ((layerInf (SeparableClosure.unitsRep K) U V W hWV hVU).hom x) =
      cyclicIncl (layerIndex_dvd_inf hWV hVU)
        (SeparableClosure.layerIndex_ne_zero K U W (hWV.trans hVU)) (layerInv K U V hVU x) :=
  sorry

/-- **Restriction square on the layers**: `inv_{V/W} ∘ layerRes = (·[U:V]) ∘ inv_{U/W}` for open
`W ≤ V ≤ U` with `V, W` normal in `U` and `W` normal in `V` (the exact shape of
`ClassFieldTheory.FormationModule.res_square`). -/
-- blueprint: thm:layer-inv-res
theorem layerInv_res (U V W : OpenSubgroup Gal(SeparableClosure K/K)) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    [((W : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    [((W : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (V : Subgroup Gal(SeparableClosure K/K))).Normal]
    (x : layerCohH2 (SeparableClosure.unitsRep K) U W (hWV.trans hVU)) :
    layerInv K V W hWV ((layerRes (SeparableClosure.unitsRep K) U V W hWV hVU).hom x) =
      cyclicMul (layerIndex U V) (layerIndex V W)
        (SeparableClosure.layerIndex_ne_zero K U V hVU)
        (SeparableClosure.layerIndex_ne_zero K V W hWV)
        (layerIndex_mul hWV hVU ▸ layerInv K U W (hWV.trans hVU) x) :=
  sorry

end LocalField
