/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic
public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.CriterionGeneral
public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.HomTensor
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap

/-!
# Galois cohomology of fields: generalities

Three facts about the Galois cohomology of fields. For an extension of finite fields `ℓ / k`, the
Galois module `ℓˣ` is Tate-trivial. For `L / K` finite Galois, the additive Galois module `L` is
Tate-trivial, by the normal basis theorem. For `H ⊴ Gal(L/K)`, the `Gal(L/K)/H`-module `(Lˣ)ᴴ` is
`(Lᴴ)ˣ` along `Gal(L/K)/H ≃* Gal(Lᴴ/K)`, compatibly with inflation.

Tate-triviality is CFT_clean's `groupCohomology.TateTrivial`: `Ĥ^q(H, A) = 0` for every
subgroup `H` and every `q ∈ ℤ`.

## Main definitions

* `IsGalois.unitsRepInvariantsIso`: for `H ⊴ Gal(L/K)`, the `Gal(L/K)/H`-module `(Lˣ)ᴴ` is the
  `Gal(Lᴴ/K)`-module `(Lᴴ)ˣ`, along `Gal(L/K)/H ≃* Gal(Lᴴ/K)`.

## Main statements

* `FiniteField.tateTrivial_units`: for an extension of finite fields `ℓ / k`, `ℓˣ` is
  Tate-trivial.
* `IsGalois.tateTrivial_ofAlgebraAut`: for `L / K` finite Galois, the additive Galois module `L`
  is Tate-trivial.
* `IsGalois.normalBasis_equivFun_smul`: the coordinates in the normal basis intertwine the Galois
  action on `L` with left translation on `Gal(L/K) → K`.
* `IsGalois.unitsRepInvariantsIso_inflation`: `IsGalois.unitsRepInvariantsIso` carries inflation
  `Hⁿ(Gal(L/K)/H, (Lˣ)ᴴ) → Hⁿ(Gal(L/K), Lˣ)` to the change-of-layer map `map_{Lᴴ/K → L/K}`.

## Implementation notes

This file formalises the blueprint nodes `thm:finite-field-units-trivial` and
`thm:additive-trivial` of chapter `chap:units`, and `thm:units-invariants-iso` of chapter
`chap:inv-general`.

## Tags

Galois cohomology, Tate cohomology, finite field, normal basis, units
-/

@[expose] public section

open CategoryTheory IntermediateField

namespace Rep

namespace FiniteCyclicGroup

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G] (A : Rep k G) (g : G)

/-- The first map of the periodic complex `A --N--> A --(ρ(g) - 𝟙)--> A` (`normHomCompSub`) is
the norm map. -/
theorem normHomCompSub_f_apply (x : A) : (normHomCompSub A g).f x = A.ρ.norm x := rfl

/-- The second map of the periodic complex `A --N--> A --(ρ(g) - 𝟙)--> A` (`normHomCompSub`) is
`ρ(g) - 𝟙`. -/
theorem normHomCompSub_g_apply (x : A) : (normHomCompSub A g).g x = A.ρ g x - x := rfl

/-- The first map of the periodic complex `A --(ρ(g) - 𝟙)--> A --N--> A` (`subCompNormHom`) is
`ρ(g) - 𝟙`. -/
theorem subCompNormHom_f_apply (x : A) : (subCompNormHom A g).f x = A.ρ g x - x := rfl

/-- The second map of the periodic complex `A --(ρ(g) - 𝟙)--> A --N--> A` (`subCompNormHom`) is
the norm map. -/
theorem subCompNormHom_g_apply (x : A) : (subCompNormHom A g).g x = A.ρ.norm x := rfl

end FiniteCyclicGroup

/-- The action on `Rep.ofMulDistribMulAction M G`, read through `Rep.toAdditive`:
`g • ofMul a = ofMul (g • a)`. -/
theorem ofMulDistribMulAction_ρ_apply_toAdditive_symm {M G : Type*} [Monoid M] [CommGroup G]
    [MulDistribMulAction M G] (g : M) (a : G) :
    (ofMulDistribMulAction M G).ρ g (toAdditive.symm (.ofMul a)) =
      toAdditive.symm (.ofMul (g • a)) :=
  rfl

end Rep

/-- For an extension of finite fields `ℓ / k`, the Galois module `ℓˣ` is Tate-trivial:
`Ĥ^q(H, ℓˣ) = 0` for every subgroup `H ≤ Gal(ℓ/k)` and every `q ∈ ℤ`. -/
-- blueprint: thm:finite-field-units-trivial
theorem FiniteField.tateTrivial_units (k ℓ : Type) [Field k] [Field ℓ] [Finite ℓ]
    [Algebra k ℓ] :
    groupCohomology.TateTrivial (Rep.ofAlgebraAutOnUnits k ℓ) := by
  -- Tate-triviality from vanishing of `Hⁿ(H, ℓˣ)`, `n > 0`, on every subgroup `H`. Each `H` is
  -- cyclic, so `Hⁿ` is computed by the periodic complex `ℓˣ --N--> ℓˣ --(σ-1)--> ℓˣ --N--> ⋯`.
  apply groupCohomology.tateTrivial_of_groupCohomology_vanishing
  intro H n hn
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := H)
  let : CommGroup H := IsCyclic.commGroup
  let : Fintype H := Fintype.ofFinite H
  -- `H = Gal(ℓ/F)` for its fixed field `F`, and `∏_{h ∈ H} h y = N_{F}(y)`.
  let F := fixedField H
  let e : H ≃* Gal(ℓ/F) := subgroupEquivAlgEquiv H
  have hprod (y : ℓˣ) :
      ((∏ h : H, (h : Gal(ℓ/k)) • y : ℓˣ) : ℓ) = algebraMap F ℓ (Algebra.norm F (y : ℓ)) := by
    rw [Algebra.norm_eq_prod_automorphisms, Units.coe_prod]
    exact Fintype.prod_equiv e.toEquiv _ _ (fun _ => rfl)
  -- Read the `H`-module `ℓˣ` on `ℓˣ` itself, through
  -- `Rep.toAdditive : Rep.ofMulDistribMulAction Gal(ℓ/k) ℓˣ ≃+ Additive ℓˣ`: there `h ∈ H` acts
  -- as `h •` and the norm map is `∏_{h ∈ H} h •`.
  rw [Rep.ofAlgebraAutOnUnits]
  have hsurj (x : Rep.ofMulDistribMulAction Gal(ℓ/k) ℓˣ) :
      ∃ x0 : ℓˣ, Rep.toAdditive.symm (Additive.ofMul x0) = x :=
    ⟨(Rep.toAdditive x).toMul, by rw [ofMul_toMul, AddEquiv.symm_apply_apply]⟩
  have hρ (h : H) (y : ℓˣ) :
      (Rep.res H.subtype (Rep.ofMulDistribMulAction Gal(ℓ/k) ℓˣ)).ρ h
          ((Rep.toAdditive (M := Gal(ℓ/k)) (G := ℓˣ)).symm (.ofMul y)) =
        (Rep.toAdditive (M := Gal(ℓ/k)) (G := ℓˣ)).symm (.ofMul ((h : Gal(ℓ/k)) • y)) := by
    rw [Rep.coe_res_obj_ρ', Subgroup.subtype_apply,
      Rep.ofMulDistribMulAction_ρ_apply_toAdditive_symm]
  have hN (y : ℓˣ) :
      (Rep.res H.subtype (Rep.ofMulDistribMulAction Gal(ℓ/k) ℓˣ)).ρ.norm
          ((Rep.toAdditive (M := Gal(ℓ/k)) (G := ℓˣ)).symm (.ofMul y)) =
        (Rep.toAdditive (M := Gal(ℓ/k)) (G := ℓˣ)).symm (.ofMul (∏ h : H, (h : Gal(ℓ/k)) • y)) := by
    rw [Representation.norm, LinearMap.sum_apply, ofMul_prod, map_sum]
    exact Finset.sum_congr rfl fun h _ => hρ h y
  rcases Nat.even_or_odd n with he | ho
  · have : NeZero n := ⟨hn.ne'⟩
    refine (Rep.FiniteCyclicGroup.groupCohomologyIsoEven _ σ hσ n he).isZero_iff.2 ?_
    rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨x0, rfl⟩ := hsurj x
    rw [Rep.FiniteCyclicGroup.normHomCompSub_g_apply, hρ, sub_eq_zero] at hx
    obtain ⟨y, hy⟩ : ∃ y : ℓˣ, ∏ g : H, (g : Gal(ℓ/k)) • y = x0 := by
      -- `x0` is fixed by `σ`, hence by `H`, so it lies in `F`; it is a norm from `ℓ`.
      have hfix : ∀ h ∈ H, h (x0 : ℓ) = x0 := by
        have hσx : (σ : Gal(ℓ/k)) ∈ MulAction.stabilizer Gal(ℓ/k) x0 :=
          MulAction.mem_stabilizer_iff.2 <|
            Additive.ofMul.injective (Rep.toAdditive.symm.injective hx)
        intro h hh
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hσ ⟨h, hh⟩)
        have : h • x0 = x0 := by
          have := (MulAction.stabilizer Gal(ℓ/k) x0).zpow_mem hσx m
          rwa [← Subgroup.coe_zpow, hm, MulAction.mem_stabilizer_iff] at this
        exact congrArg Units.val this
      obtain ⟨y, hy⟩ := FiniteField.unitsMap_norm_surjective F ℓ
        (Units.mk0 ⟨(x0 : ℓ), (mem_fixedField_iff _ _).2 hfix⟩
          (fun h => x0.ne_zero (congrArg Subtype.val h)))
      refine ⟨y, Units.ext ?_⟩
      rw [hprod]
      have := congrArg (fun u : Fˣ => ((u : F) : ℓ)) hy
      simpa using this
    refine ⟨(Rep.toAdditive (M := Gal(ℓ/k)) (G := ℓˣ)).symm (.ofMul y), ?_⟩
    rw [Rep.FiniteCyclicGroup.normHomCompSub_f_apply, hN, hy]
  · refine (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd _ σ hσ n ho).isZero_iff.2 ?_
    rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨x0, rfl⟩ := hsurj x
    rw [Rep.FiniteCyclicGroup.subCompNormHom_g_apply, hN, AddEquiv.map_eq_zero_iff,
      ofMul_eq_zero] at hx
    obtain ⟨y, hy⟩ : ∃ y : ℓˣ, (σ : Gal(ℓ/k)) • y / y = x0 := by
      -- `N_F(x0) = 1`, so Hilbert 90 for the cyclic extension `ℓ / F` applies.
      have hnorm : Algebra.norm F (x0 : ℓ) = 1 := by
        apply (algebraMap F ℓ).injective
        rw [← hprod, hx, map_one, Units.val_one]
      have hgen : ∀ g : Gal(ℓ/F), g ∈ Subgroup.zpowers (e σ) := by
        intro g
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hσ (e.symm g))
        exact Subgroup.mem_zpowers_iff.2 ⟨m, by rw [← map_zpow, hm, MulEquiv.apply_symm_apply]⟩
      obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hgen hnorm
      refine ⟨y⁻¹, Units.ext ?_⟩
      rw [← hy, smul_inv', inv_div_inv, Units.val_div_eq_div_val]
      rfl
    refine ⟨(Rep.toAdditive (M := Gal(ℓ/k)) (G := ℓˣ)).symm (.ofMul y), ?_⟩
    rw [Rep.FiniteCyclicGroup.subCompNormHom_f_apply, hρ, ← map_sub, ← ofMul_div, hy]

namespace IsGalois

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The coordinates in the normal basis `σ(b)` (`IsGalois.normalBasis`) intertwine the Galois
action on `L` with left translation on `Gal(L/K) → K`: the `τ`-coordinate of `σ • x` is the
`σ⁻¹τ`-coordinate of `x`. -/
-- blueprint: thm:additive-trivial
theorem normalBasis_equivFun_smul (σ : Gal(L/K)) (x : L) (τ : Gal(L/K)) :
    (normalBasis K L).equivFun (σ • x) τ = (normalBasis K L).equivFun x (σ⁻¹ * τ) := by
  set b := normalBasis K L
  obtain ⟨c, rfl⟩ := b.equivFun.symm.surjective x
  suffices h : σ • b.equivFun.symm c = b.equivFun.symm (fun τ ↦ c (σ⁻¹ * τ)) by
    rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [b.equivFun_symm_apply, b.equivFun_symm_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left, AlgEquiv.smul_def, map_smul, normalBasis_apply τ,
    normalBasis_apply (σ * τ), AlgEquiv.mul_apply]

/-- For `L / K` finite Galois, the additive Galois module `L` is Tate-trivial. -/
-- blueprint: thm:additive-trivial
theorem tateTrivial_ofAlgebraAut : groupCohomology.TateTrivial (Rep.ofAlgebraAut K L) := by
  -- Normal basis: `L ≅ Map(Gal(L/K), K) = Ind_G(K)`, which is induced, hence Tate-trivial.
  refine groupCohomology.tateTrivial_of_isInduced ⟨Rep.trivial ℤ Gal(L/K) K, ⟨Rep.mkIso ?_⟩⟩
  refine .mk ((normalBasis K L).equivFun.restrictScalars ℤ) fun σ ↦ ?_
  ext x τ
  exact normalBasis_equivFun_smul K L σ x τ

omit [FiniteDimensional K L] [IsGalois K L] in
/-- A unit of `L` is invariant under `H ≤ Gal(L/K)` iff it lies in the fixed field `Lᴴ`. -/
-- blueprint: thm:units-invariants-iso
theorem mem_unitsInvariants_iff (H : Subgroup Gal(L/K)) (x : Additive Lˣ) :
    x ∈ Representation.invariants ((Rep.ofAlgebraAutOnUnits K L).ρ.comp H.subtype) ↔
      ((x.toMul : Lˣ) : L) ∈ fixedField H := by
  rw [mem_fixedField_iff]
  constructor
  · intro hx h hh
    have : Additive.ofMul (h • x.toMul) = x := hx ⟨h, hh⟩
    have := congr_arg (fun y : Additive Lˣ => ((y.toMul : Lˣ) : L)) this
    simpa using this
  · intro hx h
    exact Additive.toMul.injective (Units.ext (hx h.val h.property))

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The `H`-invariant units of `L` are the units of the fixed field `Lᴴ`: the `ℤ`-linear
equivalence `(Lˣ)ᴴ ≃ (Lᴴ)ˣ` (in additive notation), `x ↦ x`, with inverse the inclusion. -/
-- blueprint: thm:units-invariants-iso
noncomputable def unitsInvariantsLinearEquiv (H : Subgroup Gal(L/K)) :
    Representation.invariants ((Rep.ofAlgebraAutOnUnits K L).ρ.comp H.subtype) ≃ₗ[ℤ]
      Additive (fixedField H)ˣ :=
  AddEquiv.toIntLinearEquiv
  { toFun x := Additive.ofMul <|
      Units.mk0 ⟨((Additive.toMul (x.val : Additive Lˣ) : Lˣ) : L),
        (mem_unitsInvariants_iff K L H _).1 x.property⟩ fun h => by
          simpa using congr_arg Subtype.val h
    invFun u := ⟨Additive.ofMul (Units.map (algebraMap (fixedField H) L : fixedField H →* L)
      u.toMul), (mem_unitsInvariants_iff K L H _).2
      ((Additive.toMul u : (fixedField H)ˣ) : fixedField H).property⟩
    left_inv x := by
      apply Subtype.ext
      apply (Additive.toMul : Additive Lˣ ≃ Lˣ).injective
      exact Units.ext rfl
    right_inv u := by
      apply Additive.toMul.injective
      ext; rfl
    map_add' x y := by
      apply Additive.toMul.injective
      ext; rfl }

/-- For `L / K` finite Galois and `H ⊴ Gal(L/K)`, the `Gal(L/K)/H`-module `(Lˣ)ᴴ` is identified
with the `Gal(Lᴴ/K)`-module `(Lᴴ)ˣ` along `Gal(L/K)/H ≃* Gal(Lᴴ/K)`
(`IsGalois.normalAutEquivQuotient`). -/
-- blueprint: thm:units-invariants-iso
noncomputable def unitsRepInvariantsIso (H : Subgroup Gal(L/K)) [H.Normal] :
    Rep.quotientToInvariants (Rep.ofAlgebraAutOnUnits K L) H ≅
      Rep.res (normalAutEquivQuotient H).toMonoidHom
        (Rep.ofAlgebraAutOnUnits K (fixedField H)) :=
  Rep.mkIso <| .mk (unitsInvariantsLinearEquiv K L H) fun q => by
    induction q using QuotientGroup.induction_on with
    | H σ =>
      ext x
      apply (Additive.toMul : Additive (fixedField H)ˣ ≃ (fixedField H)ˣ).injective
      apply Units.ext
      apply Subtype.ext
      exact (AlgEquiv.restrictNormal_commutes σ (fixedField H)
        ⟨_, (mem_unitsInvariants_iff K L H _).1 x.property⟩).symm

/-- The identification `IsGalois.unitsRepInvariantsIso` carries inflation
`Hⁿ(Gal(L/K)/H, (Lˣ)ᴴ) → Hⁿ(Gal(L/K), Lˣ)` to the change-of-layer map
`map_{Lᴴ/K → L/K}`. -/
-- blueprint: thm:units-invariants-iso
theorem unitsRepInvariantsIso_inflation (H : Subgroup Gal(L/K)) [H.Normal]
    [Normal K (fixedField H)]
    (n : ℕ) :
    groupCohomology.map (normalAutEquivQuotient H).toMonoidHom
        (unitsRepInvariantsIso K L H).inv n ≫
      (groupCohomology.infNatTrans (k := ℤ) H n).app (Rep.ofAlgebraAutOnUnits K L) =
      groupCohomology.galoisUnitsMap K K (fixedField H) L n := by
  rw [groupCohomology.infNatTrans_app, groupCohomology.galoisUnitsMap]
  refine (groupCohomology.map_comp _ _ _ _ n).symm.trans (groupCohomology.map_congr ?_ ?_ n)
  · ext σ x
    rfl
  · ext x
    rfl

end IsGalois
