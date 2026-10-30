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
  rcases Nat.even_or_odd n with he | ho
  · have : NeZero n := ⟨hn.ne'⟩
    refine (Rep.FiniteCyclicGroup.groupCohomologyIsoEven _ σ hσ n he).isZero_iff.2 ?_
    rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨x0, rfl⟩ : ∃ x0 : ℓˣ, Additive.ofMul x0 = x := ⟨Additive.toMul (α := ℓˣ) x, rfl⟩
    have hx' : Additive.ofMul ((σ : Gal(ℓ/k)) • x0) - Additive.ofMul x0 = 0 := hx
    rw [sub_eq_zero] at hx'
    obtain ⟨y, hy⟩ : ∃ y : ℓˣ, ∏ g : H, (g : Gal(ℓ/k)) • y = x0 := by
      -- `x0` is fixed by `σ`, hence by `H`, so it lies in `F`; it is a norm from `ℓ`.
      have hfix : ∀ h ∈ H, h (x0 : ℓ) = x0 := by
        have hσx : (σ : Gal(ℓ/k)) ∈ MulAction.stabilizer Gal(ℓ/k) x0 :=
          Additive.ofMul.injective hx'
        intro h hh
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hσ ⟨h, hh⟩)
        have : h • x0 = x0 := by
          have := (MulAction.stabilizer Gal(ℓ/k) x0).zpow_mem hσx m
          rwa [← Subgroup.coe_zpow, hm] at this
        exact congrArg Units.val this
      obtain ⟨y, hy⟩ := FiniteField.unitsMap_norm_surjective F ℓ
        (Units.mk0 ⟨(x0 : ℓ), (mem_fixedField_iff _ _).2 hfix⟩
          (fun h => x0.ne_zero (congrArg Subtype.val h)))
      refine ⟨y, Units.ext ?_⟩
      rw [hprod]
      have := congrArg (fun u : Fˣ => ((u : F) : ℓ)) hy
      simpa using this
    refine ⟨Additive.ofMul y, ?_⟩
    change (∑ g : H, Representation.ofMulDistribMulAction Gal(ℓ/k) ℓˣ (g : Gal(ℓ/k)))
      (Additive.ofMul y) = Additive.ofMul x0
    rw [LinearMap.sum_apply]
    simp only [Representation.ofMulDistribMulAction_apply_apply, toMul_ofMul, ← ofMul_prod, hy]
  · refine (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd _ σ hσ n ho).isZero_iff.2 ?_
    rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨x0, rfl⟩ : ∃ x0 : ℓˣ, Additive.ofMul x0 = x := ⟨Additive.toMul (α := ℓˣ) x, rfl⟩
    have hx' : (∑ g : H, Representation.ofMulDistribMulAction Gal(ℓ/k) ℓˣ (g : Gal(ℓ/k)))
      (Additive.ofMul x0) = 0 := hx
    rw [LinearMap.sum_apply] at hx'
    have hx'' : ∏ g : H, (g : Gal(ℓ/k)) • x0 = 1 := by
      simpa only [Representation.ofMulDistribMulAction_apply_apply, toMul_ofMul, ← ofMul_prod,
        ofMul_eq_zero] using hx'
    obtain ⟨y, hy⟩ : ∃ y : ℓˣ, (σ : Gal(ℓ/k)) • y / y = x0 := by
      -- `N_F(x0) = 1`, so Hilbert 90 for the cyclic extension `ℓ / F` applies.
      have hnorm : Algebra.norm F (x0 : ℓ) = 1 := by
        apply (algebraMap F ℓ).injective
        rw [← hprod, hx'', map_one, Units.val_one]
      have hgen : ∀ g : Gal(ℓ/F), g ∈ Subgroup.zpowers (e σ) := by
        intro g
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hσ (e.symm g))
        exact Subgroup.mem_zpowers_iff.2 ⟨m, by rw [← map_zpow, hm, MulEquiv.apply_symm_apply]⟩
      obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hgen hnorm
      refine ⟨y⁻¹, Units.ext ?_⟩
      rw [← hy, smul_inv', inv_div_inv, Units.val_div_eq_div_val]
      rfl
    refine ⟨Additive.ofMul y, ?_⟩
    change Additive.ofMul ((σ : Gal(ℓ/k)) • y) - Additive.ofMul y = Additive.ofMul x0
    rw [← ofMul_div, hy]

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

/-- For `L / K` finite Galois and `H ⊴ Gal(L/K)`, the `Gal(L/K)/H`-module `(Lˣ)ᴴ` is identified
with the `Gal(Lᴴ/K)`-module `(Lᴴ)ˣ` along `Gal(L/K)/H ≃* Gal(Lᴴ/K)`
(`IsGalois.normalAutEquivQuotient`). -/
-- blueprint: thm:units-invariants-iso
noncomputable def unitsRepInvariantsIso (H : Subgroup Gal(L/K)) [H.Normal] :
    Rep.quotientToInvariants (Rep.ofAlgebraAutOnUnits K L) H ≅
      Rep.res (normalAutEquivQuotient H).toMonoidHom
        (Rep.ofAlgebraAutOnUnits K (fixedField H)) :=
  sorry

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
      groupCohomology.galoisUnitsMap K K (fixedField H) L n :=
  sorry

end IsGalois
