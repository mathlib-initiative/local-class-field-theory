/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.InvariantMap.Basic

/-!
# Compatibility squares

The local invariant map is compatible with inflation (`inv_{L'/K} ∘ infl = inv_{L/K}`) and with
restriction (`inv_{L/K'} ∘ res = [K' : K] · inv_{L/K}`). Transported along the layer bridge, these
give the layer invariant maps `LocalField.layerInv` on CFT_clean's layers together with the exact
inflation and restriction squares of `ClassFieldTheory.FormationModule`.

## Main definitions

* `LocalField.layerInv`: the layer invariant map `inv_{U/V} : Ĥ²(U/V, C_K^V) ≃+ (1/[U:V])ℤ/ℤ`
  for open `V ⊴ U ≤ G_K`.

## Main statements

* `LocalField.inv_inf`: `inv_{L'/K}(infl x) = inv_{L/K}(x)` in `ℚ/ℤ` for `K ⊆ L ⊆ L'` with
  `L / K` and `L' / K` finite Galois.
* `LocalField.inv_res`: `inv_{L/K'}(res x) = [K' : K] · inv_{L/K}(x)` in `ℚ/ℤ` for
  `K ⊆ K' ⊆ L` with `L / K` finite Galois.
* `LocalField.layerInv_inf`, `LocalField.layerInv_res`: the inflation and restriction squares on
  the layers, in the exact shape of `ClassFieldTheory.FormationModule.inf_square` and
  `ClassFieldTheory.FormationModule.res_square`.

## Implementation notes

`LocalField.layerInv` is `inv_{F_V/F_U}` transported along the layer bridge
`SeparableClosure.layerCohH2UnitsIso` and `[U : V] = [F_V : F_U]`
(`SeparableClosure.layerIndex_eq_finrank`); the finite extension `F_U / K` carries its unique
local-field structure.

This file formalises blueprint chapter `chap:compat`.

## Tags

local field, invariant map, inflation, restriction, formation module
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
  obtain ⟨y₀, hy₀⟩ := (range_galoisUnitsMap_unramifiedCompositum K L).ge ⟨x, rfl⟩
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

variable {K} in
/-- `inv_res` from a splitting datum: if `x ∈ H²(Gal(L/K), Lˣ)` and `y ∈ H²(Gal(M/K), Mˣ)`
(`M / K` unramified) have the same inflation to a finite Galois `N ⊇ L, M`, then
`inv_{L/K'}(res x) = [K' : K] · inv_{L/K}(x)`: over `K'`, `res x` and the image of `y` in the
unramified compositum `K'M ⊆ N` have the same inflation to `N`. -/
-- blueprint: thm:inv-res
theorem inv_res_of_inf_eq (K' : Type) [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] [Algebra K K'] [ValuativeExtension K K']
    [FiniteDimensional K K'] {L : Type} [Field L] [Algebra K L] [Algebra K' L]
    [IsScalarTower K K' L] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L]
    [IsGalois K' L] {M : Type} [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M]
    [IsGalois K M] {N : Type} [Field N] [Algebra K N] [Algebra L N] [Algebra M N]
    [IsScalarTower K L N] [IsScalarTower K M N] [FiniteDimensional K N] [IsGalois K N]
    (hM : IsUnramified K M) (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2)
    (y : groupCohomology (Rep.ofAlgebraAutOnUnits K M) 2)
    (hxy : (groupCohomology.galoisUnitsMap K K L N 2).hom x =
      (groupCohomology.galoisUnitsMap K K M N 2).hom y) :
    (inv K' L ((groupCohomology.galoisUnitsMap K K' L L 2).hom x) : QModZ) =
      finrank K K' • (inv K L x : QModZ) := by
  -- `N` as an extension of `K'` (through `L`)
  let : Algebra K' N := ((algebraMap L N).comp (algebraMap K' L)).toAlgebra
  have : IsScalarTower K' L N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K K' N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply K L N, IsScalarTower.algebraMap_apply K K' L]
    rfl
  have : FiniteDimensional K' N := Module.Finite.of_restrictScalars_finite K K' N
  have : IsGalois K' N := IsGalois.tower_top_of_isGalois K K' N
  -- the compositum `C = K'M ⊆ N`, with the local-field structure extended from `K'`
  let f₁ := IsScalarTower.toAlgHom K K' N
  let f₂ := IsScalarTower.toAlgHom K M N
  let C : IntermediateField K N := f₁.fieldRange ⊔ f₂.fieldRange
  let g₁ : K' →ₐ[K] C := f₁.codRestrict C.toSubalgebra fun z =>
    le_sup_left (a := f₁.fieldRange) ⟨z, rfl⟩
  let g₂ : M →ₐ[K] C := f₂.codRestrict C.toSubalgebra fun z =>
    le_sup_right (b := f₂.fieldRange) ⟨z, rfl⟩
  let : Algebra K' C := g₁.toAlgebra
  let : Algebra M C := g₂.toAlgebra
  have : IsScalarTower K K' C := IsScalarTower.of_algebraMap_eq fun z => (g₁.commutes z).symm
  have : IsScalarTower K M C := IsScalarTower.of_algebraMap_eq fun z => (g₂.commutes z).symm
  have : IsScalarTower K' C N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower M C N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K' C := FiniteDimensional.right K K' C
  let := valuativeRelOfFinite K' C
  let := ValuativeRel.topologicalSpace C
  have := isNonarchimedeanLocalField_of_finite K' C
  have := valuativeExtension_valuativeRelOfFinite K' C
  -- `C / K'` is unramified (base change of `M / K`)
  have hsup : (IsScalarTower.toAlgHom K K' C).fieldRange ⊔
      (IsScalarTower.toAlgHom K M C).fieldRange = ⊤ :=
    IntermediateField.sup_fieldRange_eq_top C _ _ rfl
  have hC : IsUnramified K' C := IsUnramified.sup M C hM hsup
  have := hC.isGalois
  -- over `K'`: `res x` and `map_{M/K → C/K'} y` have the same inflation to `N`
  have h : (groupCohomology.galoisUnitsMap K' K' L N 2).hom
      ((groupCohomology.galoisUnitsMap K K' L L 2).hom x) =
      (groupCohomology.galoisUnitsMap K' K' C N 2).hom
        ((groupCohomology.galoisUnitsMap K K' M C 2).hom y) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, groupCohomology.galoisUnitsMap_comp,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, groupCohomology.galoisUnitsMap_comp,
      ← groupCohomology.galoisUnitsMap_comp K K L N K' N,
      ← groupCohomology.galoisUnitsMap_comp K K M N K' N, ModuleCat.hom_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, hxy]
  rw [inv_eq_invUnramified_of_inf_eq hC _ _ h,
    invUnramified_galoisUnitsMap (K := K) (L := K') M C hM hC y,
    inv_eq_invUnramified_of_inf_eq hM x y hxy]

/-- **Invariants and restriction.** For `K ⊆ K' ⊆ L` with `L / K` finite Galois and
`x ∈ H²(Gal(L/K), Lˣ)`, `inv_{L/K'}(res x) = [K' : K] · inv_{L/K}(x)` in `ℚ/ℤ`. -/
-- blueprint: thm:inv-res
theorem inv_res (K' : Type) [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] [Algebra K K'] [ValuativeExtension K K']
    [FiniteDimensional K K'] (L : Type) [Field L] [Algebra K L] [Algebra K' L]
    [IsScalarTower K K' L] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L]
    [IsGalois K' L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    (inv K' L ((groupCohomology.galoisUnitsMap K K' L L 2).hom x) : QModZ) =
      finrank K K' • (inv K L x : QModZ) := by
  -- split `x` by `Kₙ` (`n = [L : K]`) inside `N = LKₙ`, as in the construction of `inv_{L/K}`
  let := valuativeRelOfFinite K (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
  let := ValuativeRel.topologicalSpace (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
  have := isNonarchimedeanLocalField_of_finite K
    (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
  have := valuativeExtension_valuativeRelOfFinite K
    (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
  obtain ⟨y, hy⟩ : (groupCohomology.galoisUnitsMap K K L (unramifiedCompositum K L) 2).hom x ∈
      LinearMap.range (groupCohomology.galoisUnitsMap K K
        (unramifiedOfDegree K (AlgebraicClosure L) (finrank K L))
        (unramifiedCompositum K L) 2).hom := by
    rw [range_galoisUnitsMap_unramifiedCompositum]
    exact ⟨x, rfl⟩
  exact inv_res_of_inf_eq K' (N := unramifiedCompositum K L)
    (isUnramified_unramifiedOfDegree_of_isAlgClosed K _ finrank_pos.ne') x y hy.symm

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

/-- The layer invariant map, as a value in `ℚ/ℤ`, is `inv_{F_V/F_U}` of the image of `x` under
the layer bridge `SeparableClosure.layerCohH2UnitsIso`. -/
-- blueprint: def:layer-inv
theorem coe_layerInv_apply (U V : OpenSubgroup Gal(SeparableClosure K/K)) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    (x : layerCohH2 (SeparableClosure.unitsRep K) U V hVU) :
    letI := SeparableClosure.fixedFieldAlgebra K
      (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
    haveI := SeparableClosure.finiteDimensional_fixedField K U
    letI := valuativeRelOfFinite K (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
    letI := ValuativeRel.topologicalSpace (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
    haveI : IsNonarchimedeanLocalField (fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
      isNonarchimedeanLocalField_of_finite K _
    haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
    haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).2
    (layerInv K U V hVU x : QModZ) =
      inv (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
        ((SeparableClosure.layerCohH2UnitsIso K U V hVU).hom.hom x) :=
  rfl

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
        (SeparableClosure.layerIndex_ne_zero K U W (hWV.trans hVU)) (layerInv K U V hVU x) := by
  let := SeparableClosure.fixedFieldAlgebra K
    (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
  let := SeparableClosure.fixedFieldAlgebra K
    (show (W : Subgroup Gal(SeparableClosure K/K)) ≤ U from hWV.trans hVU)
  let := SeparableClosure.fixedFieldAlgebra K
    (show (W : Subgroup Gal(SeparableClosure K/K)) ≤ V from hWV)
  have : IsScalarTower (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (W : Subgroup Gal(SeparableClosure K/K))) := .of_algebraMap_eq fun _ => rfl
  have := SeparableClosure.finiteDimensional_fixedField K U
  let := valuativeRelOfFinite K (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
  let := ValuativeRel.topologicalSpace (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
  have : IsNonarchimedeanLocalField (fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
    isNonarchimedeanLocalField_of_finite K _
  have := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).2
  have := (SeparableClosure.isGalois_fixedField_of_normal K U W (hWV.trans hVU)).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K U W (hWV.trans hVU)).2
  apply Subtype.ext
  rw [cyclicIncl, AddSubgroup.coe_inclusion, coe_layerInv_apply, coe_layerInv_apply,
    SeparableClosure.layerCohH2UnitsIso_inf K U V W hWV hVU x]
  exact inv_inf _ _ _ _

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
        (layerIndex_mul hWV hVU ▸ layerInv K U W (hWV.trans hVU) x) := by
  let := SeparableClosure.fixedFieldAlgebra K
    (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
  let := SeparableClosure.fixedFieldAlgebra K
    (show (W : Subgroup Gal(SeparableClosure K/K)) ≤ U from hWV.trans hVU)
  let := SeparableClosure.fixedFieldAlgebra K
    (show (W : Subgroup Gal(SeparableClosure K/K)) ≤ V from hWV)
  have : IsScalarTower (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (W : Subgroup Gal(SeparableClosure K/K))) := .of_algebraMap_eq fun _ => rfl
  have := SeparableClosure.finiteDimensional_fixedField K U
  have := SeparableClosure.finiteDimensional_fixedField K V
  have := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K V W hWV).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K V W hWV).2
  have := (SeparableClosure.isGalois_fixedField_of_normal K U W (hWV.trans hVU)).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K U W (hWV.trans hVU)).2
  let := valuativeRelOfFinite K (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
  let := ValuativeRel.topologicalSpace (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
  have : IsNonarchimedeanLocalField (fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
    isNonarchimedeanLocalField_of_finite K _
  have := valuativeExtension_valuativeRelOfFinite K
    (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
  -- `F_V` carries the relation extended from `K`, which also extends that of `F_U`
  have hRV := valuativeRel_eq_valuativeRelOfFinite K
    (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
    (valuativeRelOfFinite (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (V : Subgroup Gal(SeparableClosure K/K))))
    (letI := valuativeRelOfFinite (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
     haveI := valuativeExtension_valuativeRelOfFinite
      (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
     ValuativeExtension.trans K (fixedField (U : Subgroup Gal(SeparableClosure K/K))) _)
  let := valuativeRelOfFinite K (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
  let := ValuativeRel.topologicalSpace (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
  have : IsNonarchimedeanLocalField (fixedField (V : Subgroup Gal(SeparableClosure K/K))) :=
    isNonarchimedeanLocalField_of_finite K _
  have : ValuativeExtension (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (V : Subgroup Gal(SeparableClosure K/K))) := by
    have h := valuativeExtension_valuativeRelOfFinite
      (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
    rwa [hRV] at h
  apply Subtype.ext
  rw [coe_cyclicMul, coe_cyclicTarget_cast, coe_layerInv_apply K V W hWV,
    coe_layerInv_apply K U W (hWV.trans hVU),
    SeparableClosure.layerCohH2UnitsIso_res K U V W hWV hVU x]
  exact (inv_res _ _ _ _).trans
    (congrArg (· • _) (SeparableClosure.layerIndex_eq_finrank K U V hVU).symm)

end LocalField
