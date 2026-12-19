/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import LocalClassFieldTheory.FieldTheory.Galois.Infinite
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap

/-!
# The module `(Kˢᵉᵖ)ˣ` and the layer bridge

For a field `K` let `G_K = Gal(Kˢᵉᵖ/K)` (with `Kˢᵉᵖ = SeparableClosure K` and the Krull topology)
and `C_K = (Kˢᵉᵖ)ˣ`, written additively, as a `ℤ`-linear representation of `G_K`. For open
subgroups `V ≤ U` of `G_K` with fixed fields `F_U ⊆ F_V`, CFT_clean's layer groups
`Ĥⁿ(U/V, C_K^V)` (`ClassFieldTheory.layerCohH2`, `ClassFieldTheory.layerCohH1`) are identified
with the Galois cohomology `Hⁿ(Gal(F_V/F_U), F_Vˣ)` of the finite subextension.

## Main definitions

* `SeparableClosure.unitsRep`: the `G_K`-module `C_K = (Kˢᵉᵖ)ˣ`.
* `SeparableClosure.unitsRepInvariantsEquiv`: `C_K^{G_K} ≃+ Kˣ`.
* `SeparableClosure.layerMulEquiv`: `U/V ≃* Gal(F_V/F_U)`, induced by restriction, for open
  `V ≤ U` with `V` normal in `U`.
* `SeparableClosure.layerCohH2UnitsIso`, `SeparableClosure.layerCohH1UnitsIso`: the layer bridge
  `Ĥⁿ(U/V, C_K^V) ≅ Hⁿ(Gal(F_V/F_U), F_Vˣ)` in degrees two and one.
* `SeparableClosure.quotientCohH2UnitsIso`: the layer bridge
  `H²(G_K/U, C_K^U) ≅ H²(Gal(F_U/K), F_Uˣ)` for the finite layer system whose colimit is `Br(K)`.

## Main statements

* `SeparableClosure.isDiscrete_unitsRep`: `C_K` is a discrete `G_K`-module.
* `SeparableClosure.finiteDimensional_fixedField`, `SeparableClosure.isGalois_fixedField`: for
  `U ≤ G_K` open, `F_U / K` is finite, and Galois if `U` is normal.
* `SeparableClosure.layerIndex_eq_finrank`: `[U : V] = [F_V : F_U]`.
* `SeparableClosure.layerCohH2UnitsIso_inf`, `SeparableClosure.layerCohH2UnitsIso_res`: the
  layer bridge carries inflation and restriction on the layers (`ClassFieldTheory.layerInf`,
  `ClassFieldTheory.layerRes`) to the change-of-layer maps of Galois cohomology.

## Notation

* `G_K`: the absolute Galois group `Gal(SeparableClosure K/K)` (local notation).

## Implementation notes

The fixed fields are intermediate fields of `Kˢᵉᵖ / K`; for `V ≤ U` the algebra structure
`F_U → F_V` is the inclusion (`SeparableClosure.fixedFieldAlgebra`).

This file formalises blueprint chapter `chap:foundations`, sections "The absolute Galois group and
the module `(Kˢᵉᵖ)ˣ`" and "The layer bridge".

## Tags

absolute Galois group, separable closure, Galois cohomology, layer bridge, inflation,
restriction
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
theorem isDiscrete_unitsRep : ContinuousCohomology.IsDiscrete (unitsRep K) := by
  intro a
  -- the stabiliser of `a` contains (equals) the stabiliser of the field element `(a : Kˢᵉᵖ)`,
  -- which is open in the Krull topology since `Kˢᵉᵖ / K` is algebraic
  convert stabilizer_isOpen_of_isIntegral (K := K) ((Additive.toMul a : (SeparableClosure K)ˣ) :
    SeparableClosure K) using 1
  ext σ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg (fun y : Additive (SeparableClosure K)ˣ => ((Additive.toMul y : _) :
      SeparableClosure K)) h
  · exact Additive.toMul.injective (Units.ext h)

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
       map_zero' := Subtype.ext <| Additive.toMul.injective <| Units.ext (map_one _)
       map_add' := fun _ _ =>
        Subtype.ext <| Additive.toMul.injective <| Units.ext (map_mul _ _ _) } :
      Additive Kˣ →+ classInv (unitsRep K))
    ⟨fun x y h => by
      have h' := congrArg (fun z : classInv (unitsRep K) =>
        ((Additive.toMul (show Additive (SeparableClosure K)ˣ from z.val) : (SeparableClosure K)ˣ) :
          SeparableClosure K)) h
      exact Additive.toMul.injective (Units.ext ((algebraMap K (SeparableClosure K)).injective h')),
    fun y => by
      -- `Kˢᵉᵖ / K` is Galois, so a `G_K`-fixed element lies in `K`
      obtain ⟨y, hy⟩ := y
      let v : (SeparableClosure K)ˣ := Additive.toMul y
      have hfix : ∀ σ : G_K, σ (v : SeparableClosure K) = v := fun σ =>
        congrArg (fun z : Additive (SeparableClosure K)ˣ => ((Additive.toMul z : _) :
          SeparableClosure K)) (hy σ)
      have hfix' : ∀ σ : G_K, σ ((v⁻¹ : (SeparableClosure K)ˣ) : SeparableClosure K) =
          ((v⁻¹ : (SeparableClosure K)ˣ) : SeparableClosure K) := fun σ => by
        rw [Units.val_inv_eq_inv_val, map_inv₀, hfix σ]
      obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
      obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix'
      have hab : a * b = 1 := (algebraMap K (SeparableClosure K)).injective (by
        rw [map_mul, ha, hb, Units.mul_inv, map_one])
      exact ⟨Additive.ofMul ⟨a, b, hab, (mul_comm b a).trans hab⟩,
        Subtype.ext <| Additive.toMul.injective <| Units.ext ha⟩⟩).symm

/-- A unit of `Kˢᵉᵖ` fixed by a subgroup `H ≤ G_K` is (the image of) a unit of `F_H`. -/
-- blueprint: thm:units-invariants
theorem exists_units_fixedField_eq (H : Subgroup G_K) (v : (SeparableClosure K)ˣ)
    (hv : ∀ σ ∈ H, σ (v : SeparableClosure K) = v) :
    ∃ w : (fixedField H)ˣ, ((w : fixedField H) : SeparableClosure K) = v :=
  ⟨⟨⟨_, (mem_fixedField_iff _ _).2 hv⟩,
    ⟨((v⁻¹ : (SeparableClosure K)ˣ) : SeparableClosure K), (mem_fixedField_iff _ _).2
      fun σ hσ => by rw [Units.val_inv_eq_inv_val, map_inv₀, hv σ hσ]⟩,
    Subtype.ext (Units.mul_inv v), Subtype.ext (Units.inv_mul v)⟩, rfl⟩

/-- For a subgroup `U ≤ G_K` with fixed field `F_U`, the `U`-invariants of `C_K|_U` are
additively equivalent to `F_Uˣ` via `F_U ⊆ Kˢᵉᵖ`. -/
-- blueprint: thm:units-invariants
noncomputable def unitsRepInvariantsEquivFixedField (U : Subgroup G_K) :
    classInv (Rep.res U.subtype (unitsRep K)) ≃+ Additive (fixedField U)ˣ :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Additive.ofMul (Units.map ((fixedField U).val : fixedField U →*
          SeparableClosure K) x.toMul), fun σ => by
            apply Additive.toMul.injective
            apply Units.ext
            exact (mem_fixedField_iff U _).1 (x.toMul : fixedField U).property σ σ.property⟩
       map_zero' := Subtype.ext <| Additive.toMul.injective <| Units.ext (map_one _)
       map_add' := fun _ _ =>
        Subtype.ext <| Additive.toMul.injective <| Units.ext (map_mul _ _ _) } :
      Additive (fixedField U)ˣ →+ classInv (Rep.res U.subtype (unitsRep K)))
    ⟨fun x y h => by
      have h' := congrArg (fun z : classInv (Rep.res U.subtype (unitsRep K)) =>
        ((Additive.toMul (show Additive (SeparableClosure K)ˣ from z.val) : (SeparableClosure K)ˣ) :
          SeparableClosure K)) h
      exact Additive.toMul.injective (Units.ext (Subtype.ext h')),
    fun y => by
      -- a `U`-fixed element of `Kˢᵉᵖ` lies in `F_U` by definition of the fixed field
      obtain ⟨y, hy⟩ := y
      exact (exists_units_fixedField_eq K U (Additive.toMul y) fun σ hσ =>
        congrArg (fun z : Additive (SeparableClosure K)ˣ => ((Additive.toMul z : _) :
          SeparableClosure K)) (hy ⟨σ, hσ⟩)).elim fun w hw =>
        ⟨Additive.ofMul w, Subtype.ext <| Additive.toMul.injective <| Units.ext hw⟩⟩).symm

/-- `SeparableClosure.unitsRepInvariantsEquivFixedField` sends a `U`-invariant unit of `Kˢᵉᵖ` to
the same element, as a unit of `F_U`. -/
-- blueprint: thm:units-invariants
theorem coe_unitsRepInvariantsEquivFixedField_apply (U : Subgroup G_K)
    (x : classInv (Rep.res U.subtype (unitsRep K))) :
    (((Additive.toMul (unitsRepInvariantsEquivFixedField K U x) : (fixedField U)ˣ) :
      fixedField U) : SeparableClosure K) =
      ((Additive.toMul (show Additive (SeparableClosure K)ˣ from x.val) : (SeparableClosure K)ˣ) :
        SeparableClosure K) :=
  congrArg (fun z : classInv (Rep.res U.subtype (unitsRep K)) =>
    ((Additive.toMul (show Additive (SeparableClosure K)ˣ from z.val) : (SeparableClosure K)ˣ) :
      SeparableClosure K)) ((unitsRepInvariantsEquivFixedField K U).symm_apply_apply x)

/-- For an open subgroup `U ≤ G_K`, the fixed field `F_U` is a finite extension of `K`. -/
-- blueprint: thm:open-subgroup-fixed-field
theorem finiteDimensional_fixedField (U : OpenSubgroup G_K) :
    FiniteDimensional K (fixedField (U : Subgroup G_K)) := by
  refine (InfiniteGalois.isOpen_iff_finite _).1 ?_
  rw [InfiniteGalois.fixingSubgroup_fixedField ⟨(U : Subgroup G_K), U.isClosed⟩]
  exact U.isOpen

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
      IsGalois (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) := by
  let := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  have := finiteDimensional_fixedField K V
  refine ⟨FiniteDimensional.right K _ _, ?_⟩
  have hU : (fixedField (U : Subgroup G_K)).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨(U : Subgroup G_K), U.isClosed⟩
  have hV : (fixedField (V : Subgroup G_K)).fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨(V : Subgroup G_K), V.isClosed⟩
  -- `F_V`, viewed as an intermediate field of `Kˢᵉᵖ / F_U`
  let L := extendScalars (fixedField_antitone (show (V : Subgroup G_K) ≤ U from hVU))
  have : IsGalois (fixedField (U : Subgroup G_K)) L := by
    refine (InfiniteGalois.normal_iff_isGalois L).1 ⟨fun σ hσ τ => ?_⟩
    -- `σ` and `τ` come from `K`-automorphisms fixing `F_U` (`fixingSubgroupEquiv`), and so does
    -- their conjugate
    obtain ⟨σ, rfl⟩ := (fixingSubgroupEquiv (fixedField (U : Subgroup G_K))).surjective σ
    obtain ⟨τ, rfl⟩ := (fixingSubgroupEquiv (fixedField (U : Subgroup G_K))).surjective τ
    rw [← map_inv, ← map_mul, ← map_mul]
    rw [IntermediateField.mem_fixingSubgroup_iff, coe_fixingSubgroupEquiv_apply] at hσ ⊢
    -- `σ ∈ V` (it fixes `F_V`) and `τ ∈ U`, so `τστ⁻¹ ∈ V` as `V ⊴ U`: it fixes `F_V`
    have hσV : σ.val ∈ (V : Subgroup G_K) := by
      rw [← hV]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 hσ
    have hconj := Subgroup.Normal.conj_mem ⟨σ.val, hVU hσV⟩
      (Subgroup.mem_subgroupOf.2 hσV) ⟨τ.val, hU.le τ.property⟩
    rw [Subgroup.mem_subgroupOf] at hconj
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hconj ⊢
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (((le_fixedField_iff_le_fixingSubgroup _
        _).1 le_rfl) hconj)
  exact IsGalois.of_algEquiv
    { toFun := fun x => ⟨x.val, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      -- v4.37.0-rc1: `AlgEquiv` dropped `commutes'`; the base-scalar compatibility is now
      -- carried by `map_smul'`. The maps are identity subtype coercions, so still `rfl`.
      map_smul' := fun _ _ => rfl :
        L ≃ₐ[fixedField (U : Subgroup G_K)] fixedField (V : Subgroup G_K) }

/-- For open `V ≤ U` with `V` normal in `U`, restriction `σ ↦ σ|_{F_V}` induces a group
isomorphism `U/V ≃* Gal(F_V/F_U)`: the map is `U → Gal(Kˢᵉᵖ/F_U) → Gal(F_V/F_U)` (Mathlib's
`IntermediateField.fixingSubgroupEquiv` followed by `AlgEquiv.restrictNormalHom`), which kills
`V` and so descends to `U/V`; it is bijective by the infinite Galois correspondence. -/
-- blueprint: def:layer-galois-equiv
noncomputable def layerMulEquiv (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    (↥(U : Subgroup G_K) ⧸ (V : Subgroup G_K).subgroupOf (U : Subgroup G_K)) ≃*
      Gal(fixedField (V : Subgroup G_K)/fixedField (U : Subgroup G_K)) :=
  letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  haveI : IsScalarTower (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
      (SeparableClosure K) := .of_algebraMap_eq fun _ => rfl
  haveI : Normal (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) :=
    (isGalois_fixedField_of_normal K U V hVU).2.to_normal
  MulEquiv.ofBijective
    (QuotientGroup.lift ((V : Subgroup G_K).subgroupOf (U : Subgroup G_K))
      ((AlgEquiv.restrictNormalHom (fixedField (V : Subgroup G_K))).comp
        ((fixingSubgroupEquiv (fixedField (U : Subgroup G_K))).toMonoidHom.comp
          (Subgroup.inclusion ((le_fixedField_iff_le_fixingSubgroup _ _).1 le_rfl))))
      fun σ hσ => by
        rw [MonoidHom.mem_ker]
        refine AlgEquiv.ext fun x => Subtype.ext ?_
        exact (AlgEquiv.restrictNormal_commutes _ _ x).trans
          ((mem_fixedField_iff _ _).1 x.property σ (Subgroup.mem_subgroupOf.1 hσ)))
    ⟨(injective_iff_map_eq_one _).2 fun q hq => by
      induction q using QuotientGroup.induction_on with | H σ => ?_
      rw [QuotientGroup.lift_mk] at hq
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      refine (InfiniteGalois.fixingSubgroup_fixedField
        (⟨(V : Subgroup G_K), V.isClosed⟩ : ClosedSubgroup G_K)).le
        ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
      have h := AlgEquiv.restrictNormal_commutes
        ((fixingSubgroupEquiv (fixedField (U : Subgroup G_K))).toMonoidHom.comp
          (Subgroup.inclusion ((le_fixedField_iff_le_fixingSubgroup _ _).1 le_rfl)) σ) (fixedField
              (V : Subgroup G_K))
          ⟨x, hx⟩
      rw [show AlgEquiv.restrictNormal _ (fixedField (V : Subgroup G_K)) = 1 from hq] at h
      exact h.symm,
    fun τ => by
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure K) τ
      obtain ⟨σ', rfl⟩ := (fixingSubgroupEquiv (fixedField (U : Subgroup G_K))).surjective σ
      have hσ' : σ'.val ∈ (U : Subgroup G_K) :=
        (InfiniteGalois.fixingSubgroup_fixedField ⟨(U : Subgroup G_K), U.isClosed⟩).le σ'.property
      exact ⟨QuotientGroup.mk ⟨σ'.val, hσ'⟩, rfl⟩⟩

/-- The layer coefficient inclusion `F_Vˣ ↪ C_K^V` (`Kˢᵉᵖ ⊇ F_V`), as a morphism of
`U/V`-representations from the restriction of `F_Vˣ` along `SeparableClosure.layerMulEquiv`
to CFT_clean's layer coefficients `C_K^V` (`ClassFieldTheory.layerCoeff`). -/
-- blueprint: thm:layer-coeff-iso
noncomputable def layerCoeffUnitsHom (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    Rep.res (layerMulEquiv K U V hVU).toMonoidHom
        (Rep.ofAlgebraAutOnUnits (fixedField (U : Subgroup G_K))
          (fixedField (V : Subgroup G_K))) ⟶
      layerCoeff (unitsRep K) U V :=
  letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  haveI : IsScalarTower (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
      (SeparableClosure K) := .of_algebraMap_eq fun _ => rfl
  haveI : Normal (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) :=
    (isGalois_fixedField_of_normal K U V hVU).2.to_normal
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict _
        (Units.map ((fixedField (V : Subgroup G_K)).val : fixedField (V : Subgroup G_K) →*
          SeparableClosure K)).toAdditive.toIntLinearMap
        fun (x : Additive (fixedField (V : Subgroup G_K))ˣ) σ =>
          Additive.toMul.injective <| Units.ext <|
            (mem_fixedField_iff _ _).1 ((Additive.toMul x : (fixedField (V : Subgroup G_K))ˣ) :
              fixedField (V : Subgroup G_K)).property σ.val.val (Subgroup.mem_subgroupOf.1
                  σ.property)
      isIntertwining' := fun g => by
        induction g using QuotientGroup.induction_on with | H σ => ?_
        ext x
        exact Additive.toMul.injective (Units.ext (AlgEquiv.restrictNormal_commutes _ _ _)) }

/-- The layer index is the degree of the corresponding finite subextension:
`[U : V] = [F_V : F_U]`. -/
-- blueprint: thm:layer-index
theorem layerIndex_eq_finrank (U V : OpenSubgroup G_K) (hVU : V ≤ U) :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    layerIndex U V = finrank (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) := by
  let := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  have := finiteDimensional_fixedField K U
  -- `[F_U : K] = [G_K : U]` and `[F_V : K] = [G_K : V]` (infinite Galois correspondence)
  have hU : finrank K (fixedField (U : Subgroup G_K)) = (U : Subgroup G_K).index := by
    rw [finrank_eq_fixingSubgroup_index,
      InfiniteGalois.fixingSubgroup_fixedField ⟨(U : Subgroup G_K), U.isClosed⟩]
  have hV : finrank K (fixedField (V : Subgroup G_K)) = (V : Subgroup G_K).index := by
    rw [finrank_eq_fixingSubgroup_index,
      InfiniteGalois.fixingSubgroup_fixedField ⟨(V : Subgroup G_K), V.isClosed⟩]
  have hUne : (U : Subgroup G_K).index ≠ 0 := hU ▸ Module.finrank_pos.ne'
  have h1 := Subgroup.relIndex_mul_index (show (V : Subgroup G_K) ≤ U from hVU)
  have : Module.Free (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) :=
    Module.Free.of_divisionRing _ _
  have h2 := Module.finrank_mul_finrank K (fixedField (U : Subgroup G_K))
    (fixedField (V : Subgroup G_K))
  rw [layerIndex]
  refine mul_right_cancel₀ hUne ?_
  rw [h1, ← hV, ← h2, hU, mul_comm]

/-- The layer index of open subgroups `V ≤ U` of `G_K` is nonzero. -/
-- blueprint: thm:layer-index
theorem layerIndex_ne_zero (U V : OpenSubgroup G_K) (hVU : V ≤ U) :
    layerIndex U V ≠ 0 := by
  let := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  have := finiteDimensional_fixedField K V
  have : FiniteDimensional (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) :=
    FiniteDimensional.right K _ _
  rw [layerIndex_eq_finrank K U V hVU]
  exact Module.finrank_pos.ne'

/-- A group isomorphism `e : G ≃* H` together with a bijective morphism of representations
`Res(e)(A) ⟶ B` induces an isomorphism `Hⁿ(H, A) ≅ Hⁿ(G, B)` on group cohomology. -/
-- blueprint: thm:layer-coeff-iso
theorem _root_.groupCohomology.isIso_map_of_mulEquiv {k G H : Type u} [CommRing k] [Group G]
    [Group H] {A : Rep k H} {B : Rep k G} (e : G ≃* H) (φ : Rep.res e.toMonoidHom A ⟶ B)
    (hφ : Function.Bijective φ.hom) (n : ℕ) :
    IsIso (groupCohomology.map e.toMonoidHom φ n) := by
  let φe : A.V ≃ₗ[k] B.V := LinearEquiv.ofBijective φ.hom.toLinearMap hφ
  have he : ∀ h, φe.toLinearMap ∘ₗ A.ρ h = B.ρ (e.symm h) ∘ₗ φe.toLinearMap := fun h =>
    LinearMap.ext fun x => by
      have hx := Rep.hom_comm_apply φ (e.symm h) x
      simp only [Rep.res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply,
        MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hx
      exact hx
  exact (groupCohomology.mapIso e.symm φe he n).isIso_hom

/-- The layer coefficient inclusion `F_Vˣ ↪ C_K^V` is bijective: a `V`-fixed unit of `Kˢᵉᵖ`
is a unit of `F_V`. -/
-- blueprint: thm:layer-coeff-iso
theorem bijective_layerCoeffUnitsHom (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    Function.Bijective (layerCoeffUnitsHom K U V hVU).hom := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have h' := congrArg (fun z : layerCoeff (unitsRep K) U V =>
        ((Additive.toMul (show Additive (SeparableClosure K)ˣ from z.val) : (SeparableClosure K)ˣ) :
          SeparableClosure K)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  · obtain ⟨y, hy⟩ := y
    obtain ⟨w, hw⟩ := exists_units_fixedField_eq K V (Additive.toMul y) fun σ hσ =>
      congrArg (fun z : Additive (SeparableClosure K)ˣ => ((Additive.toMul z : _) :
          SeparableClosure K)) (hy ⟨⟨σ, hVU hσ⟩, Subgroup.mem_subgroupOf.2 hσ⟩)
    exact ⟨Additive.ofMul w, Subtype.ext <| Additive.toMul.injective <| Units.ext hw⟩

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
  letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  -- the map is induced by the compatible pair, an isomorphism since the group map is a group
  -- isomorphism and the coefficient map is bijective
  (@asIso _ _ _ _ (groupCohomology.map (layerMulEquiv K U V hVU).toMonoidHom
    (layerCoeffUnitsHom K U V hVU) 2)
    (groupCohomology.isIso_map_of_mulEquiv _ _ (bijective_layerCoeffUnitsHom K U V hVU) 2)).symm

/-- **Layer bridge, degree one**: for open `V ≤ U` with `V` normal in `U`,
`Ĥ¹(U/V, C_K^V) ≅ H¹(Gal(F_V/F_U), F_Vˣ)`. -/
-- blueprint: thm:layer-coeff-iso
noncomputable def layerCohH1UnitsIso (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    layerCohH1 (unitsRep K) U V hVU ≅
      groupCohomology (Rep.ofAlgebraAutOnUnits (fixedField (U : Subgroup G_K))
        (fixedField (V : Subgroup G_K))) 1 :=
  letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  -- the map is induced by the compatible pair, an isomorphism since the group map is a group
  -- isomorphism and the coefficient map is bijective
  (@asIso _ _ _ _ (groupCohomology.map (layerMulEquiv K U V hVU).toMonoidHom
    (layerCoeffUnitsHom K U V hVU) 1)
    (groupCohomology.isIso_map_of_mulEquiv _ _ (bijective_layerCoeffUnitsHom K U V hVU) 1)).symm

/-- For an open normal subgroup `U ⊴ G_K`, the fixed field `F_U` is Galois over `K`
(Mathlib's infinite Galois correspondence, `InfiniteGalois.normal_iff_isGalois`). -/
-- blueprint: thm:open-subgroup-fixed-field
theorem isGalois_fixedField (U : OpenNormalSubgroup G_K) :
    IsGalois K (fixedField (U : Subgroup G_K)) := by
  refine (InfiniteGalois.normal_iff_isGalois _).1 ?_
  rw [InfiniteGalois.fixingSubgroup_fixedField ⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩]
  exact U.isNormal'

/-- The coefficient inclusion `F_Uˣ ↪ C_K^U` for an open normal `U ⊴ G_K`, as a morphism of
`G_K/U`-representations from the restriction of `F_Uˣ` along Mathlib's
`InfiniteGalois.normalAutEquivQuotient : G_K/U ≃* Gal(F_U/K)` to the layer coefficients
`C_K^U` of CFT_clean's finite layer system (`ContinuousCohomology.finiteLayerSystem`). -/
-- blueprint: thm:layer-coeff-iso
noncomputable def quotientUnitsHom (U : OpenNormalSubgroup G_K) :
    Rep.res (InfiniteGalois.normalAutEquivQuotient
          (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
        (Rep.ofAlgebraAutOnUnits K (fixedField (U : Subgroup G_K))) ⟶
      Rep.quotientToInvariants (unitsRep K) (U : Subgroup G_K) :=
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict _
        (Units.map ((fixedField (U : Subgroup G_K)).val : fixedField (U : Subgroup G_K) →*
          SeparableClosure K)).toAdditive.toIntLinearMap
        fun (x : Additive (fixedField (U : Subgroup G_K))ˣ) σ =>
          Additive.toMul.injective <| Units.ext <|
            (mem_fixedField_iff _ _).1 ((Additive.toMul x : (fixedField (U : Subgroup G_K))ˣ) :
              fixedField (U : Subgroup G_K)).property σ.val σ.property
      isIntertwining' := fun g => by
        induction g using QuotientGroup.induction_on with | H σ => ?_
        ext x
        exact Additive.toMul.injective (Units.ext (AlgEquiv.restrictNormal_commutes _ _ _)) }

/-- The coefficient inclusion `F_Uˣ ↪ C_K^U` is bijective: a `U`-fixed unit of `Kˢᵉᵖ` is a
unit of `F_U`. -/
-- blueprint: thm:layer-coeff-iso
theorem bijective_quotientUnitsHom (U : OpenNormalSubgroup G_K) :
    Function.Bijective (quotientUnitsHom K U).hom := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have h' := congrArg (fun z : Rep.quotientToInvariants (unitsRep K) (U : Subgroup G_K) =>
        ((Additive.toMul (show Additive (SeparableClosure K)ˣ from z.val) : (SeparableClosure K)ˣ) :
          SeparableClosure K)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  · obtain ⟨y, hy⟩ := y
    obtain ⟨w, hw⟩ := exists_units_fixedField_eq K U (Additive.toMul y) fun σ hσ =>
      congrArg (fun z : Additive (SeparableClosure K)ˣ => ((Additive.toMul z : _) :
          SeparableClosure K)) (hy ⟨σ, hσ⟩)
    exact ⟨Additive.ofMul w, Subtype.ext <| Additive.toMul.injective <| Units.ext hw⟩

/-- The layer norm `N_{G_K/U}` of the image of `w ∈ F_Uˣ` in `C_K^U` (the layer bridge
`SeparableClosure.quotientUnitsHom`), for an open normal `U ⊴ G_K`, is `N_{F_U/K}(w) ∈ Kˣ`. -/
-- blueprint: thm:layer-coeff-iso
theorem coe_layerNorm_quotientUnitsHom (U : OpenNormalSubgroup G_K)
    (w : (fixedField (U : Subgroup G_K))ˣ) :
    ((layerNorm (unitsRep K) U ((quotientUnitsHom K U).hom (Additive.ofMul w)) :
        Rep.quotientToInvariants (unitsRep K) (U : Subgroup G_K)) : unitsRep K) =
      Additive.ofMul (Units.map (algebraMap K (SeparableClosure K) : K →* SeparableClosure K)
        (Units.map (Algebra.norm K : fixedField (U : Subgroup G_K) →* K) w)) := by
  have : FiniteDimensional K (fixedField (U : Subgroup G_K)) :=
    finiteDimensional_fixedField K U.toOpenSubgroup
  have := isGalois_fixedField K U
  -- `quotientUnitsHom` is equivariant, so it carries the norm of the `G_K/U`-module `F_Uˣ` to the
  -- layer norm
  have h1 : layerNorm (unitsRep K) U ((quotientUnitsHom K U).hom (Additive.ofMul w)) = _ :=
    Rep.norm_comm_apply (quotientUnitsHom K U) (Additive.ofMul w)
  -- the norm of the `G_K/U`-module `F_Uˣ` is that of the `Gal(F_U/K)`-module `F_Uˣ`, reindexed
  -- along `G_K/U ≃* Gal(F_U/K)`
  have h2 : (Rep.res (InfiniteGalois.normalAutEquivQuotient
      (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
        (Rep.ofAlgebraAutOnUnits K (fixedField (U : Subgroup G_K)))).ρ.norm =
      (Rep.ofAlgebraAutOnUnits K (fixedField (U : Subgroup G_K))).ρ.norm :=
    (InfiniteGalois.normalAutEquivQuotient
      (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toEquiv.sum_comp
        fun σ => (Rep.ofAlgebraAutOnUnits K (fixedField (U : Subgroup G_K))).ρ σ
  -- `∏_σ σ(w) = N_{F_U/K}(w)`
  have h3 : ((Additive.toMul ((Rep.ofAlgebraAutOnUnits K (fixedField (U : Subgroup G_K))).ρ.norm
      (Additive.ofMul w)) : (fixedField (U : Subgroup G_K))ˣ) : fixedField (U : Subgroup G_K)) =
        algebraMap K _ (Algebra.norm K (w : fixedField (U : Subgroup G_K))) :=
    groupCohomology.norm_ofAlgebraAutOnUnits_eq w
  -- `quotientUnitsHom` is the inclusion `F_Uˣ ⊆ (Kˢᵉᵖ)ˣ`
  have h4 : ∀ z, ((Additive.toMul (((quotientUnitsHom K U).hom z :
      Rep.quotientToInvariants (unitsRep K) (U : Subgroup G_K)) : unitsRep K) :
        (SeparableClosure K)ˣ) : SeparableClosure K) =
      (((Additive.toMul z : (fixedField (U : Subgroup G_K))ˣ) : fixedField (U : Subgroup G_K)) :
        SeparableClosure K) := fun _ => rfl
  refine (congrArg (fun z : Rep.quotientToInvariants (unitsRep K) (U : Subgroup G_K) =>
    (z : unitsRep K)) h1).trans ?_
  apply Additive.toMul.injective
  apply Units.ext
  refine (h4 _).trans ?_
  refine (congrArg (fun f => (((Additive.toMul (f (Additive.ofMul w)) :
    (fixedField (U : Subgroup G_K))ˣ) : fixedField (U : Subgroup G_K)) : SeparableClosure K))
      h2).trans ?_
  refine (congrArg (fun y : fixedField (U : Subgroup G_K) => (y : SeparableClosure K)) h3).trans ?_
  rfl

/-- An invariant `v ∈ C_K^{G_K} = Kˣ` is a norm from the layer `C_K^U` of an open normal
`U ⊴ G_K` iff it is a norm from the fixed field: `N_{G_K/U}(C_K^U) ∩ Kˣ = N_{F_U/K}(F_Uˣ)`. -/
-- blueprint: thm:layer-coeff-iso
theorem mem_normImage_unitsRep_iff (U : OpenNormalSubgroup G_K) (v : classInv (unitsRep K)) :
    (v : unitsRep K) ∈ normImage (unitsRep K) U ↔
      Additive.toMul (unitsRepInvariantsEquiv K v) ∈
        (Units.map (Algebra.norm K : fixedField (U : Subgroup G_K) →* K)).range := by
  obtain ⟨x, rfl⟩ : ∃ x : Kˣ, (unitsRepInvariantsEquiv K).symm (Additive.ofMul x) = v :=
    ⟨Additive.toMul (unitsRepInvariantsEquiv K v), by simp⟩
  rw [AddEquiv.apply_symm_apply, toMul_ofMul, normImage, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, hy⟩
    -- `y ∈ C_K^U` is the image of some `w ∈ F_Uˣ`, and its layer norm is `N_{F_U/K}(w)`
    obtain ⟨w, rfl⟩ := (bijective_quotientUnitsHom K U).2 y
    refine ⟨Additive.toMul w, Units.ext <| (algebraMap K (SeparableClosure K)).injective ?_⟩
    exact congrArg (fun z : unitsRep K => ((Additive.toMul z : (SeparableClosure K)ˣ) :
      SeparableClosure K)) ((coe_layerNorm_quotientUnitsHom K U (Additive.toMul w)).symm.trans hy)
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨(quotientUnitsHom K U).hom (Additive.ofMul w), rfl⟩,
      coe_layerNorm_quotientUnitsHom K U w⟩

/-- **Layer bridge for the colimit system**: for an open normal `U ⊴ G_K`, the layer
`H²(G_K/U, C_K^U)` of CFT_clean's finite layer system (whose colimit is
`Br(K) = ContinuousCohomology.tateProfinite (unitsRep K) 2`) is `H²(Gal(F_U/K), F_Uˣ)`, induced
by the compatible pair (`G_K/U ≃* Gal(F_U/K)`, `F_Uˣ = C_K^U`). -/
-- blueprint: thm:layer-coeff-iso
noncomputable def quotientCohH2UnitsIso (U : OpenNormalSubgroup G_K) :
    groupCohomology (Rep.quotientToInvariants (unitsRep K) (U : Subgroup G_K)) 2 ≅
      groupCohomology (Rep.ofAlgebraAutOnUnits K (fixedField (U : Subgroup G_K))) 2 :=
  -- the map is induced by the compatible pair, an isomorphism since the group map is a group
  -- isomorphism and the coefficient map is bijective
  (@asIso _ _ _ _ (groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
      (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
    (quotientUnitsHom K U) 2)
    (groupCohomology.isIso_map_of_mulEquiv _ _ (bijective_quotientUnitsHom K U) 2)).symm

/-- The layer isomorphism `U/V ≃* Gal(F_V/F_U)` sends the class of `σ ∈ U` to the restriction
`σ|_{F_V}`: on `y ∈ F_V` it acts as `σ` does on `y ∈ Kˢᵉᵖ`. -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem layerMulEquiv_mk_apply (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] (σ : (U : Subgroup G_K))
    (y : fixedField (V : Subgroup G_K)) :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    ((layerMulEquiv K U V hVU (QuotientGroup.mk σ) y : fixedField (V : Subgroup G_K)) :
      SeparableClosure K) = σ.val (y : SeparableClosure K) :=
  letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  haveI : IsScalarTower (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
      (SeparableClosure K) := .of_algebraMap_eq fun _ => rfl
  haveI : Normal (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K)) :=
    (isGalois_fixedField_of_normal K U V hVU).2.to_normal
  AlgEquiv.restrictNormal_commutes _ _ y

/-- Transport a commutative square along the inverses of two isomorphisms, at a point. -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem _root_.ModuleCat.hom_apply_eq_of_inv_comp_eq {A B C D : ModuleCat ℤ} (I : A ≅ C)
    (J : B ≅ D) {f : A ⟶ B} {g : C ⟶ D} (h : I.inv ≫ f = g ≫ J.inv) (x : A) :
    J.hom.hom (f.hom x) = g.hom (I.hom.hom x) :=
  congr($(((CommSq.mk h).horiz_inv (f := I.symm) (i := J.symm)).w.symm).hom x)

/-- The layer bridge carries the inflation `ClassFieldTheory.layerInf` to the Galois-cohomology
inflation `map_{F_V/F_U → F_W/F_U}`, for open `W ≤ V ≤ U` normal in `U`. -/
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
        ((layerCohH2UnitsIso K U V hVU).hom.hom x) := by
  let := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  let := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
  let := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
  have : IsScalarTower (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
      (fixedField (W : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := (isGalois_fixedField_of_normal K U V hVU).2
  have key : groupCohomology.map (layerMulEquiv K U V hVU).toMonoidHom
        (layerCoeffUnitsHom K U V hVU) 2 ≫ layerInf (unitsRep K) U V W hWV hVU =
      groupCohomology.galoisUnitsMap (fixedField (U : Subgroup G_K))
        (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) 2 ≫
        groupCohomology.map (layerMulEquiv K U W (hWV.trans hVU)).toMonoidHom
          (layerCoeffUnitsHom K U W (hWV.trans hVU)) 2 := by
    refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans
      (groupCohomology.map_congr ?_ ?_ 2)).trans (groupCohomology.map_comp _ _ _ _ 2)
    · refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun σ => AlgEquiv.ext fun y =>
        Subtype.ext ?_)
      have h1 := layerMulEquiv_mk_apply K U V hVU σ y
      have h2 := layerMulEquiv_mk_apply K U W (hWV.trans hVU) σ
        (algebraMap (fixedField (V : Subgroup G_K)) (fixedField (W : Subgroup G_K)) y)
      have h3 := AlgEquiv.restrictNormal_commutes
        (AlgEquiv.restrictScalars (fixedField (U : Subgroup G_K))
          (layerMulEquiv K U W (hWV.trans hVU) (QuotientGroup.mk σ)))
          (fixedField (V : Subgroup G_K)) y
      exact h1.trans (h2.symm.trans (congrArg Subtype.val h3).symm)
    · ext y
      rfl
  exact ModuleCat.hom_apply_eq_of_inv_comp_eq _ _ key x

/-- The layer bridge carries the restriction `ClassFieldTheory.layerRes` to the Galois-cohomology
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
        ((layerCohH2UnitsIso K U W (hWV.trans hVU)).hom.hom x) := by
  let := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  let := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
  let := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
  have : IsScalarTower (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
      (fixedField (W : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := (isGalois_fixedField_of_normal K U W (hWV.trans hVU)).2
  have key : groupCohomology.map (layerMulEquiv K U W (hWV.trans hVU)).toMonoidHom
        (layerCoeffUnitsHom K U W (hWV.trans hVU)) 2 ≫ layerRes (unitsRep K) U V W hWV hVU =
      groupCohomology.galoisUnitsMap (fixedField (U : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (W : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) 2 ≫
        groupCohomology.map (layerMulEquiv K V W hWV).toMonoidHom
          (layerCoeffUnitsHom K V W hWV) 2 := by
    refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans
      (groupCohomology.map_congr ?_ ?_ 2)).trans (groupCohomology.map_comp _ _ _ _ 2)
    · refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun σ => AlgEquiv.ext fun y =>
        Subtype.ext ?_)
      have h1 := layerMulEquiv_mk_apply K U W (hWV.trans hVU) ⟨σ.val, hVU σ.property⟩ y
      have h2 := layerMulEquiv_mk_apply K V W hWV σ y
      have h3 := AlgEquiv.restrictNormal_commutes
        (AlgEquiv.restrictScalars (fixedField (U : Subgroup G_K))
          (layerMulEquiv K V W hWV (QuotientGroup.mk σ))) (fixedField (W : Subgroup G_K)) y
      exact h1.trans (h2.symm.trans (congrArg Subtype.val h3).symm)
    · ext y
      rfl
  exact ModuleCat.hom_apply_eq_of_inv_comp_eq _ _ key x

end SeparableClosure
