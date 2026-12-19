/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact

/-!
# Profinite Tate cohomology is invariant under isomorphisms of profinite groups

For an isomorphism `φ : G₁ ≃ₜ* G₂` of profinite groups and a discrete `G₂`-module `B`, the
positive-degree profinite Tate cohomology of `B` vanishes as soon as that of its pullback
`Rep.res φ B` along `φ` does. In positive degrees CFT_clean identifies `Ĥⁿ(G, B)` with the
cohomology of the complex of continuous inhomogeneous cochains
(`ContinuousCohomology.tateProfiniteContCohomologyIso`), and pulling cochains back along `φ` and
then along `φ⁻¹` (`ContinuousCohomology.contCochainsMap`) is the identity, so `Ĥⁿ(G₂, B)` is a
retract of `Ĥⁿ(G₁, Rep.res φ B)`.

## Main definitions

* `ContinuousCohomology.resSymmResHom φ B`: the identity of `B`, as a morphism of `G₂`-modules from
  the pullback of `B` along `φ` and back along `φ⁻¹`.

## Main statements

* `ContinuousCohomology.isDiscrete_res_continuousMulEquiv`: the pullback of a discrete module along
  `φ` is discrete.
* `ContinuousCohomology.isZero_tateProfinite_of_isZero_res_continuousMulEquiv`: for `n ≥ 1`, if
  `Ĥⁿ(G₁, Rep.res φ B) = 0` then `Ĥⁿ(G₂, B) = 0`.

## Implementation notes

CFT_clean's group transport of continuous cohomology
(`ContinuousCohomology.continuousCohomologyTransport`) is stated over Mathlib's topological
representations; here the transport is made directly on the continuous cochain complexes of
discrete modules (`ContinuousCohomology.contCochainComplex`), which is the model
`ContinuousCohomology.tateProfiniteContCohomologyIso` lands in.

This file formalises the node `thm:tate-profinite-transport` of blueprint chapter
`chap:poitou-tate`, an input of `thm:cd-two-open`.

## Tags

profinite group, Tate cohomology, continuous cochains, change of group
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ContinuousCohomology

section Transport

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂]

/-- The pullback of a discrete `G₂`-module along a continuous isomorphism `φ : G₁ ≃ₜ* G₂` is
discrete: the stabiliser of an element is the preimage under `φ` of its stabiliser in `G₂`. -/
-- blueprint: thm:tate-profinite-transport
theorem isDiscrete_res_continuousMulEquiv (φ : G₁ ≃ₜ* G₂) {B : Rep k G₂} (hB : IsDiscrete B) :
    IsDiscrete (Rep.res φ.toMulEquiv.toMonoidHom B) := fun b =>
  (hB b).preimage (map_continuous φ)

/-- The identity of a `G₂`-module `B`, as a morphism from the pullback of `B` along `φ` and back
along `φ⁻¹` (on which `g` acts as `φ (φ⁻¹ g) = g`). -/
-- blueprint: thm:tate-profinite-transport
noncomputable def resSymmResHom (φ : G₁ ≃ₜ* G₂) (B : Rep k G₂) :
    Rep.res φ.symm.toMulEquiv.toMonoidHom (Rep.res φ.toMulEquiv.toMonoidHom B) ⟶ B :=
  Rep.ofHom ⟨LinearMap.id, fun g => by
    ext v
    simp⟩

/-- `ContinuousCohomology.resSymmResHom` is the identity on elements. -/
-- blueprint: thm:tate-profinite-transport
theorem resSymmResHom_hom_apply (φ : G₁ ≃ₜ* G₂) (B : Rep k G₂) (v : B) :
    (resSymmResHom φ B).hom v = v :=
  rfl

variable [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [TotallyDisconnectedSpace G₁] [IsTopologicalGroup G₂] [CompactSpace G₂]
  [TotallyDisconnectedSpace G₂]

omit [TopologicalSpace k] [DiscreteTopology k] [TotallyDisconnectedSpace G₁]
  [TotallyDisconnectedSpace G₂] in
/-- **Profinite Tate cohomology is invariant under isomorphisms of profinite groups**: for
`φ : G₁ ≃ₜ* G₂`, a discrete `G₂`-module `B` and `n ≥ 1`, if `Ĥⁿ(G₁, Rep.res φ B) = 0` then
`Ĥⁿ(G₂, B) = 0`. In positive degrees `Ĥⁿ` is the cohomology of the continuous cochains
(`ContinuousCohomology.tateProfiniteContCohomologyIso`); pulling a cochain back along `φ` and
then along `φ⁻¹` (`ContinuousCohomology.contCochainsMap`) gives it back, so `Ĥⁿ(G₂, B)` is a
retract of `Ĥⁿ(G₁, Rep.res φ B)`. -/
-- blueprint: thm:tate-profinite-transport
theorem isZero_tateProfinite_of_isZero_res_continuousMulEquiv (φ : G₁ ≃ₜ* G₂) (B : Rep k G₂)
    (hB : IsDiscrete B) {n : ℤ} (hn : 1 ≤ n)
    (h : IsZero (tateProfinite (Rep.res φ.toMulEquiv.toMonoidHom B) n)) :
    IsZero (tateProfinite B n) := by
  have hφ : Continuous φ.toMulEquiv.toMonoidHom := map_continuous φ
  have hφ' : Continuous φ.symm.toMulEquiv.toMonoidHom := map_continuous φ.symm
  have hαβ : contCochainsMap φ.toMulEquiv.toMonoidHom hφ
      (𝟙 (Rep.res φ.toMulEquiv.toMonoidHom B)) ≫
      contCochainsMap φ.symm.toMulEquiv.toMonoidHom hφ' (resSymmResHom φ B) = 𝟙 _ := by
    ext m x : 3
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp, ModuleCat.hom_id,
      LinearMap.comp_apply, LinearMap.id_apply]
    refine Subtype.ext (funext fun g => ?_)
    rw [contCochainsMap_f_hom_apply, contCochainsMap_f_hom_apply, resSymmResHom_hom_apply,
      Rep.hom_id, Representation.IntertwiningMap.id_apply]
    simp only [ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulEquiv.coe_toMulEquiv, ContinuousMulEquiv.apply_symm_apply]
  have hY : IsZero (contCohomology (Rep.res φ.toMulEquiv.toMonoidHom B) n.toNat) :=
    h.of_iso (tateProfiniteContCohomologyIso _ (isDiscrete_res_continuousMulEquiv φ hB) n hn).symm
  refine IsZero.of_iso ?_ (tateProfiniteContCohomologyIso B hB n hn)
  rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id, ← hαβ,
    HomologicalComplex.homologyMap_comp, hY.eq_of_tgt (HomologicalComplex.homologyMap _ _) 0,
    zero_comp]

end Transport

end ContinuousCohomology
