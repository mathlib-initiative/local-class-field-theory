/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.FieldTheory.Normal.Basic

/-!
# Change-of-layer maps in Galois cohomology of units

Blueprint `def:galois-units-map`, `thm:galois-units-map-comp`.

Let `K ⊆ L` and `K ⊆ M ⊆ N` be fields with `M / K` normal and `M ⊆ N` compatibly over `K`
(scalar towers `K → L → N` and `K → M → N`). Restriction `Gal(N/L) → Gal(M/K)`,
`σ ↦ σ|_M`, together with the inclusion `Mˣ ↪ Nˣ` is a compatible pair, and induces
`Hⁿ(Gal(M/K), Mˣ) → Hⁿ(Gal(N/L), Nˣ)`. Inflation is the case `L = K`, restriction the case
`M = N`.
-/

@[expose] public section

open CategoryTheory

namespace groupCohomology

variable (K L M N : Type) [Field K] [Field L] [Field M] [Field N]
  [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N]
  [IsScalarTower K L N] [IsScalarTower K M N] [Normal K M]

/-- The restriction homomorphism `Gal(N/L) → Gal(M/K)`, `σ ↦ σ|_M`. -/
-- blueprint: def:galois-units-map
noncomputable abbrev galoisRestrictHom : Gal(N/L) →* Gal(M/K) :=
  (AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K)

/-- The change-of-layer map `Hⁿ(Gal(M/K), Mˣ) → Hⁿ(Gal(N/L), Nˣ)` induced by restriction
`Gal(N/L) → Gal(M/K)` and the inclusion `Mˣ ↪ Nˣ`. -/
-- blueprint: def:galois-units-map
noncomputable def galoisUnitsMap (n : ℕ) :
    groupCohomology (Rep.ofAlgebraAutOnUnits K M) n ⟶
      groupCohomology (Rep.ofAlgebraAutOnUnits L N) n :=
  groupCohomology.map (galoisRestrictHom K L M N)
    (Rep.ofHom
      { toLinearMap := (Units.map (algebraMap M N : M →* N)).toAdditive.toIntLinearMap
        isIntertwining' := fun σ => by
          ext x
          exact AlgEquiv.restrictNormal_commutes _ _ _ }) n

variable (L' N' : Type) [Field L'] [Field N'] [Algebra K L'] [Algebra L L'] [Algebra K N']
  [Algebra L N'] [Algebra L' N'] [Algebra M N'] [Algebra N N']
  [IsScalarTower K L L'] [IsScalarTower K L' N'] [IsScalarTower K M N'] [IsScalarTower L L' N']
  [IsScalarTower L N N'] [IsScalarTower M N N'] [Normal L N]

omit [IsScalarTower K L L'] in
/-- Functoriality of the change-of-layer maps:
`map_{N/L → N'/L'} ∘ map_{M/K → N/L} = map_{M/K → N'/L'}`. In particular inflation commutes with
restriction. -/
-- blueprint: thm:galois-units-map-comp
theorem galoisUnitsMap_comp (n : ℕ) :
    galoisUnitsMap K L M N n ≫ galoisUnitsMap L L' N N' n = galoisUnitsMap K L' M N' n := by
  refine (map_comp _ _ _ _ n).symm.trans (map_congr ?_ ?_ n)
  · ext σ x
    change (((σ.restrictScalars L).restrictNormal N).restrictScalars K).restrictNormal M x =
      (σ.restrictScalars K).restrictNormal M x
    apply (algebraMap M N').injective
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply,
      IsScalarTower.algebraMap_apply M N N', AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictScalars_apply, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictScalars_apply, ← IsScalarTower.algebraMap_apply M N N']
  · refine LinearMap.ext fun x => ?_
    change Additive.ofMul (Units.map (algebraMap N N' : N →* N')
        (Units.map (algebraMap M N : M →* N) (Additive.toMul x))) =
      Additive.ofMul (Units.map (algebraMap M N' : M →* N') (Additive.toMul x))
    exact congrArg Additive.ofMul (Units.ext (IsScalarTower.algebraMap_apply M N N' _).symm)

end groupCohomology
