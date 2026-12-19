/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Closed subgroups of `G_K` are absolute Galois groups

For a field `K` with separable closure `Kˢᵉᵖ`, `G_K = Gal(Kˢᵉᵖ/K)`, and an intermediate field
`E` of `Kˢᵉᵖ / K`, the field `Kˢᵉᵖ` is a separable closure of `E`, so the absolute Galois group
`Gal(Eˢᵉᵖ/E)` is isomorphic to `Gal(Kˢᵉᵖ/E)`, which is the fixing subgroup of `E` in `G_K`. For a
closed subgroup `H ≤ G_K` with fixed field `K' = F_H`, the fixing subgroup of `F_H` is `H` (infinite
Galois correspondence), so `Gal(K'ˢᵉᵖ/K') ≅ H`; this is a homeomorphism for the Krull topologies,
being a continuous bijection from a compact group onto a Hausdorff group.

This is how statements about the absolute Galois group of a local field reach the open subgroups
of `G_K`: the fixed field of an open subgroup is a finite extension of `K`.

## Main definitions

* `SeparableClosure.IntermediateType E`: an intermediate field `E` of `Kˢᵉᵖ / K`, as a type;
  `SeparableClosure.IntermediateType.equiv E : E ≃ IntermediateType E` converts elements, and
  `SeparableClosure.IntermediateType.algEquiv E : E ≃ₐ[K] IntermediateType E` is the same map as
  an equivalence of `K`-algebras.
* `SeparableClosure.IntermediateType.absGalMulEquiv E`: `Gal(Eˢᵉᵖ/E) ≃* E.fixingSubgroup`.
* `SeparableClosure.absGalContinuousMulEquiv H hH`: for `H ≤ G_K` closed,
  `Gal(F_Hˢᵉᵖ/F_H) ≃ₜ* H`.

## Main statements

* `AlgEquiv.continuous_of_isOpen_setOf_apply_eq`: a group homomorphism into a Galois group is
  continuous for the Krull topology as soon as the preimage of the stabiliser of every element is
  open.
* `SeparableClosure.IntermediateType.continuous_absGalMulEquiv`: `Gal(Eˢᵉᵖ/E) ≃* E.fixingSubgroup`
  is continuous.

## Implementation notes

The separable closure is taken of the type synonym `SeparableClosure.IntermediateType E` rather
than of the coercion `↥E` of the intermediate field. Over `↥E`, instance synthesis for
`SeparableClosure ↥E` does not terminate within the default budget: `Algebra ↥E (SeparableClosure
↥E)` times out searching `Algebra (SeparableClosure K) (AlgebraicClosure ↥E)` through the algebra
instances of intermediate fields. The synonym carries only the instances declared below (field,
`K`-algebra, `Kˢᵉᵖ` as an algebra over it, the scalar tower, finite dimensionality and
`IsSepClosure`), all transported from `↥E` with `inferInstanceAs`, and its separable closure then
elaborates at once. Elements pass between `↥E` and the synonym through the explicit equivalences
`SeparableClosure.IntermediateType.equiv` and `SeparableClosure.IntermediateType.algEquiv`, so
that only the synonym's own declarations unfold it.

This file formalises the node `thm:open-subgroup-absolute-galois` of blueprint chapter
`chap:poitou-tate`, an input of `thm:cd-two-open`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §1 and
  Chapter IV, §1

## Tags

absolute Galois group, Krull topology, infinite Galois theory, separable closure
-/

@[expose] public section

open IntermediateField

/-- **A criterion for continuity into a Galois group**: a group homomorphism `f` from a
topological group into `Gal(L/F)` with the Krull topology is continuous as soon as, for every
`x ∈ L`, the elements `γ` with `f γ x = x` form an open set. The fixing subgroup of a finite
dimensional `E ≤ L` is that of finitely many generators of `E`, so its preimage is a finite
intersection of open sets containing `1`; continuity at `1` suffices for a homomorphism. -/
-- blueprint: thm:open-subgroup-absolute-galois
theorem AlgEquiv.continuous_of_isOpen_setOf_apply_eq {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {F L : Type*} [Field F] [Field L] [Algebra F L] (f : Γ →* Gal(L/F))
    (hf : ∀ x : L, IsOpen {γ : Γ | f γ x = x}) : Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff F L s).1 hs
  obtain ⟨t, ht⟩ : E.FG := essFiniteType_iff.1 inferInstance
  refine Filter.mem_map.2
    (Filter.mem_of_superset ((t.finite_toSet.isOpen_biInter fun x _ => hf x).mem_nhds ?_) ?_)
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq, map_one, AlgEquiv.one_apply]
    exact fun _ _ => trivial
  · intro γ hγ
    refine hEs ((mem_fixingSubgroup_iff E (f γ)).2 fun x hx => ?_)
    rw [← ht] at hx
    have key := (forall_mem_adjoin_smul_eq_self_iff F (S := (t : Set L)) (f γ)).2 fun y hy => by
      rw [AlgEquiv.smul_def]
      exact Set.mem_iInter₂.1 hγ y hy
    rw [← AlgEquiv.smul_def]
    exact key x hx

namespace SeparableClosure

variable {K : Type} [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- An intermediate field `E` of `Kˢᵉᵖ / K`, as a type in its own right: a synonym of `↥E`
carrying only the field, `K`-algebra and `Kˢᵉᵖ`-structure instances below, so that its separable
closure elaborates quickly (see the implementation notes of this file). -/
-- blueprint: thm:open-subgroup-absolute-galois
def IntermediateType (E : IntermediateField K (SeparableClosure K)) : Type := E

namespace IntermediateType

variable (E : IntermediateField K (SeparableClosure K))

noncomputable instance : Field (IntermediateType E) := inferInstanceAs (Field E)

noncomputable instance : Algebra K (IntermediateType E) := inferInstanceAs (Algebra K E)

noncomputable instance : Algebra (IntermediateType E) (SeparableClosure K) :=
  inferInstanceAs (Algebra E (SeparableClosure K))

instance : IsScalarTower K (IntermediateType E) (SeparableClosure K) :=
  inferInstanceAs (IsScalarTower K E (SeparableClosure K))

instance [FiniteDimensional K E] : FiniteDimensional K (IntermediateType E) :=
  inferInstanceAs (FiniteDimensional K E)

/-- `Kˢᵉᵖ` is a separable closure of `E`: it is separably closed, and separable over `K`, hence
over `E`. -/
instance : IsSepClosure (IntermediateType E) (SeparableClosure K) :=
  ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K (IntermediateType E)
    (SeparableClosure K)⟩

/-- The identity map from `E` to the synonym `IntermediateType E`, as an equivalence. -/
-- blueprint: thm:open-subgroup-absolute-galois
def equiv : E ≃ IntermediateType E :=
  Equiv.refl E

/-- The degree of `IntermediateType E` over `K` is that of `E`. -/
-- blueprint: thm:open-subgroup-absolute-galois
theorem finrank_eq : Module.finrank K (IntermediateType E) = Module.finrank K E :=
  rfl

/-- The algebra map `IntermediateType E → Kˢᵉᵖ` is the inclusion of `E`. -/
-- blueprint: thm:open-subgroup-absolute-galois
theorem algebraMap_apply (x : IntermediateType E) :
    algebraMap (IntermediateType E) (SeparableClosure K) x =
      ((equiv E).symm x : SeparableClosure K) :=
  rfl

/-- The identity map from `E` to the synonym `IntermediateType E`, as an equivalence of
`K`-algebras. Structures on `↥E` reach the synonym along it (`AlgEquiv.autCongr` for the Galois
groups, `Units.mapEquiv` for the unit groups), not through the definition of the synonym. -/
-- blueprint: thm:open-subgroup-absolute-galois
noncomputable def algEquiv : E ≃ₐ[K] IntermediateType E :=
  AlgEquiv.refl

/-- The algebra map `IntermediateType E → Kˢᵉᵖ` on the image of `x ∈ E` under
`IntermediateType.algEquiv` is the inclusion of `E`. -/
-- blueprint: thm:open-subgroup-absolute-galois
theorem algebraMap_algEquiv_apply (x : E) :
    algebraMap (IntermediateType E) (SeparableClosure K) (algEquiv E x) = x :=
  rfl

/-- The `E`-automorphisms of `Kˢᵉᵖ` are the elements of `G_K` fixing `E`
(`IntermediateField.fixingSubgroupEquiv`, for the synonym `IntermediateType E`). -/
-- blueprint: thm:open-subgroup-absolute-galois
noncomputable def galMulEquivFixingSubgroup :
    Gal(SeparableClosure K/IntermediateType E) ≃* E.fixingSubgroup where
  toFun σ := ⟨σ.restrictScalars K, (mem_fixingSubgroup_iff E _).2 fun x hx => by
    have h := σ.commutes (equiv E ⟨x, hx⟩)
    rw [algebraMap_apply, Equiv.symm_apply_apply] at h
    rw [AlgEquiv.restrictScalars_apply]
    exact h⟩
  invFun τ := AlgEquiv.ofCommutes (τ : G_K).toRingEquiv fun y => by
    rw [AlgEquiv.coe_toRingEquiv, algebraMap_apply]
    exact (mem_fixingSubgroup_iff E _).1 τ.property _ ((equiv E).symm y).property
  left_inv σ := by
    ext x
    rfl
  right_inv τ := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

/-- On elements of `Kˢᵉᵖ`, `IntermediateType.galMulEquivFixingSubgroup` is the identity. -/
-- blueprint: thm:open-subgroup-absolute-galois
theorem coe_galMulEquivFixingSubgroup_apply (σ : Gal(SeparableClosure K/IntermediateType E))
    (x : SeparableClosure K) :
    ((galMulEquivFixingSubgroup E σ : E.fixingSubgroup) : G_K) x = σ x :=
  rfl

/-- **The absolute Galois group of `E` is the fixing subgroup of `E` in `G_K`**: transport along
an isomorphism `Eˢᵉᵖ ≃ Kˢᵉᵖ` of separable closures of `E` (`IsSepClosure.equiv`), followed by
`IntermediateType.galMulEquivFixingSubgroup`. -/
-- blueprint: thm:open-subgroup-absolute-galois
noncomputable def absGalMulEquiv :
    Gal(SeparableClosure (IntermediateType E)/IntermediateType E) ≃* E.fixingSubgroup :=
  (AlgEquiv.autCongr (IsSepClosure.equiv (IntermediateType E)
    (SeparableClosure (IntermediateType E)) (SeparableClosure K))).trans
      (galMulEquivFixingSubgroup E)

/-- On elements of `Kˢᵉᵖ`, the image of `τ` under `IntermediateType.absGalMulEquiv` is `τ`
conjugated by the isomorphism of separable closures. -/
-- blueprint: thm:open-subgroup-absolute-galois
theorem coe_absGalMulEquiv_apply
    (τ : Gal(SeparableClosure (IntermediateType E)/IntermediateType E)) (x : SeparableClosure K) :
    ((absGalMulEquiv E τ : E.fixingSubgroup) : G_K) x =
      IsSepClosure.equiv (IntermediateType E) (SeparableClosure (IntermediateType E))
        (SeparableClosure K) (τ ((IsSepClosure.equiv (IntermediateType E)
          (SeparableClosure (IntermediateType E)) (SeparableClosure K)).symm x)) :=
  rfl

/-- `IntermediateType.absGalMulEquiv` is continuous for the Krull topologies: the elements `τ`
whose image fixes `x ∈ Kˢᵉᵖ` form the stabiliser of the corresponding element of `Eˢᵉᵖ`, which is
open (`AlgEquiv.continuous_of_isOpen_setOf_apply_eq`). -/
-- blueprint: thm:open-subgroup-absolute-galois
theorem continuous_absGalMulEquiv : Continuous (absGalMulEquiv E) := by
  set e := IsSepClosure.equiv (IntermediateType E) (SeparableClosure (IntermediateType E))
    (SeparableClosure K)
  refine Continuous.subtype_mk (AlgEquiv.continuous_of_isOpen_setOf_apply_eq
    (E.fixingSubgroup.subtype.comp (absGalMulEquiv E).toMonoidHom) fun x => ?_)
    fun τ => (absGalMulEquiv E τ).property
  have hset : {τ | (E.fixingSubgroup.subtype.comp (absGalMulEquiv E).toMonoidHom) τ x = x} =
      (MulAction.stabilizer Gal(SeparableClosure (IntermediateType E)/IntermediateType E)
        (e.symm x) : Set _) := by
    ext τ
    rw [Set.mem_ofPred_eq, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
      coe_absGalMulEquiv_apply, SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def,
      ← e.eq_symm_apply]
  rw [hset]
  exact stabilizer_isOpen_of_isIntegral _

end IntermediateType

/-- **The absolute Galois group of the fixed field of a closed subgroup**: for `H ≤ G_K` closed
with fixed field `K' = F_H`, the absolute Galois group `Gal(K'ˢᵉᵖ/K')` is isomorphic to `H` as a
topological group. `Kˢᵉᵖ` is a separable closure of `K'`, the fixing subgroup of `F_H` is `H`
(`InfiniteGalois.fixingSubgroup_fixedField`), and a continuous bijection from a compact group onto a
Hausdorff group is a homeomorphism. -/
-- blueprint: thm:open-subgroup-absolute-galois
noncomputable def absGalContinuousMulEquiv (H : Subgroup G_K) (hH : IsClosed (H : Set G_K)) :
    Gal(SeparableClosure (IntermediateType (fixedField H))/IntermediateType (fixedField H)) ≃ₜ*
      H :=
  let ψ := (IntermediateType.absGalMulEquiv (fixedField H)).trans
    (MulEquiv.subgroupCongr (InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩))
  have hψ : Continuous ψ := Continuous.subtype_mk
    (continuous_subtypeVal.comp (IntermediateType.continuous_absGalMulEquiv (fixedField H))) _
  { ψ with
    continuous_toFun := hψ
    continuous_invFun := hψ.continuous_symm_of_equiv_compact_to_t2 (f := ψ.toEquiv) }

/-- On elements of `Kˢᵉᵖ`, the image of `τ` under `SeparableClosure.absGalContinuousMulEquiv` is
`τ` conjugated by the isomorphism of separable closures `F_Hˢᵉᵖ ≃ Kˢᵉᵖ`. -/
-- blueprint: thm:open-subgroup-absolute-galois
theorem coe_absGalContinuousMulEquiv_apply (H : Subgroup G_K) (hH : IsClosed (H : Set G_K))
    (τ : Gal(SeparableClosure (IntermediateType (fixedField H))/IntermediateType (fixedField H)))
    (x : SeparableClosure K) :
    ((absGalContinuousMulEquiv H hH τ : H) : G_K) x =
      IsSepClosure.equiv (IntermediateType (fixedField H))
        (SeparableClosure (IntermediateType (fixedField H))) (SeparableClosure K)
          (τ ((IsSepClosure.equiv (IntermediateType (fixedField H))
            (SeparableClosure (IntermediateType (fixedField H))) (SeparableClosure K)).symm x)) :=
  rfl

end SeparableClosure
