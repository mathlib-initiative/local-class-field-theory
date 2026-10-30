/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic
public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.HomTensor
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap

/-!
# Galois cohomology of fields: generalities

Blueprint `thm:finite-field-units-trivial`, `thm:additive-trivial`, `thm:units-invariants-iso`.

* For an extension of finite fields `ℓ / k`, `ℓˣ` is Tate-trivial (`FiniteField.tateTrivial_units`).
* For `L / K` finite Galois, the additive Galois module `L` is Tate-trivial
  (`IsGalois.tateTrivial_ofAlgebraAut`), by the normal basis theorem.
* For `H ⊴ Gal(L/K)`, the `Gal(L/K)/H`-module `(Lˣ)ᴴ` is `(Lᴴ)ˣ` along
  `Gal(L/K)/H ≃* Gal(Lᴴ/K)`, compatibly with inflation (`IsGalois.unitsRepInvariantsIso`).

Tate-triviality is CFT_clean's `groupCohomology.TateTrivial`: `Ĥ^q(H, A) = 0` for every
subgroup `H` and every `q ∈ ℤ`.
-/

@[expose] public section

open CategoryTheory IntermediateField

/-- For an extension of finite fields `ℓ / k`, the Galois module `ℓˣ` is Tate-trivial:
`Ĥ^q(H, ℓˣ) = 0` for every subgroup `H ≤ Gal(ℓ/k)` and every `q ∈ ℤ`. -/
-- blueprint: thm:finite-field-units-trivial
theorem FiniteField.tateTrivial_units (k ℓ : Type) [Field k] [Field ℓ] [Finite ℓ]
    [Algebra k ℓ] :
    groupCohomology.TateTrivial (Rep.ofAlgebraAutOnUnits k ℓ) :=
  sorry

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
    change Additive.ofMul (h.1 • x.toMul) = x
    apply Additive.toMul.injective
    ext
    simpa using hx h.1 h.2

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The `H`-invariant units of `L` are the units of the fixed field `Lᴴ`: the `ℤ`-linear
equivalence `(Lˣ)ᴴ ≃ (Lᴴ)ˣ` (in additive notation), `x ↦ x`, with inverse the inclusion. -/
-- blueprint: thm:units-invariants-iso
noncomputable def unitsInvariantsLinearEquiv (H : Subgroup Gal(L/K)) :
    Representation.invariants ((Rep.ofAlgebraAutOnUnits K L).ρ.comp H.subtype) ≃ₗ[ℤ]
      Additive (fixedField H)ˣ :=
  AddEquiv.toIntLinearEquiv
  { toFun x := Additive.ofMul <|
      Units.mk0 ⟨((Additive.toMul (x.1 : Additive Lˣ) : Lˣ) : L),
        (mem_unitsInvariants_iff K L H _).1 x.2⟩ fun h => by
          simpa using congr_arg Subtype.val h
    invFun u := ⟨Additive.ofMul (Units.map (algebraMap (fixedField H) L : fixedField H →* L)
      u.toMul), (mem_unitsInvariants_iff K L H _).2
      ((Additive.toMul u : (fixedField H)ˣ) : fixedField H).2⟩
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
        ⟨_, (mem_unitsInvariants_iff K L H _).1 x.2⟩).symm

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
