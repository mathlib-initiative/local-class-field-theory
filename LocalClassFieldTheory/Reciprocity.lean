/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.FormationModule
public import LocalClassFieldTheory.Existence.Kummer
public import LocalClassFieldTheory.Existence.ArtinSchreierSymbol
public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Reciprocity

/-!
# Local reciprocity and Tate–Nakayama duality

Feeding the local formation module `LocalField.formationModule K` to CFT_clean's abstract
machinery gives:

* the local reciprocity map `rec_K : Kˣ → G_Kᵃᵇ` (`ClassFieldTheory.recMul`), with dense image
  and kernel the universal norms;
* the finite norm residue isomorphism `Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`, sending a uniformiser to
  Frobenius for `L / K` unramified;
* the invariant map `Br(K) ≃+ ℚ/ℤ`;
* local Tate–Nakayama duality (`ClassFieldTheory.nakayamaTateProfinite`).

With the Kummer and Artin–Schreier steps, the file then proves the local existence theorem: every
open subgroup of finite index of `Kˣ` contains a norm group. Hence the universal norms are trivial
and `rec_K` is injective.

## Main definitions

* `LocalField.localReciprocityMap`: the local reciprocity map `rec_K : Kˣ →* G_Kᵃᵇ`.
* `LocalField.universalNormSubgroup`: the universal norms `⋂_L N_{L/K}(Lˣ) ≤ Kˣ`, over the
  finite Galois extensions `L / K` inside `Kˢᵉᵖ`.
* `LocalField.normResidueMulEquiv`: finite local reciprocity, `Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`
  for `L / K` finite Galois.
* `LocalField.brauerAddEquiv`: the local invariant map `inv_K : Br(K) ≃+ ℚ/ℤ`.
* `LocalField.tateNakayamaDuality`: local Tate–Nakayama duality,
  `Ĥⁱ(G_K, Hom(A, (Kˢᵉᵖ)ˣ)) ≃ Ĥ²⁻ⁱ(G_K, A)^∨` for `A` discrete, finitely generated and `ℤ`-free.

## Main statements

* `LocalField.denseRange_localReciprocityMap`: `rec_K` has dense image.
* `LocalField.localReciprocityMap_eq_one_iff`: `rec_K(x) = 1` iff `x` is a universal norm.
* `LocalField.normResidueMulEquiv_unramified`: for `L / K` unramified, the class of `x ∈ Kˣ` is
  sent to `Frob_{L/K} ^ v_K(x)`.
* `LocalField.exists_range_units_map_norm_le`: the local existence theorem, every open subgroup
  of finite index of `Kˣ` contains the norm group of a finite Galois extension.
* `LocalField.universalNormSubgroup_eq_bot`: the universal norms of `K` are trivial.
* `LocalField.localReciprocityMap_injective`: `rec_K` is injective.

## Implementation notes

`G_Kᵃᵇ` is the profinite abelianization `ContinuousCohomology.profiniteAbelianization` of
`Gal(Kˢᵉᵖ/K)`, and `Br(K)` is `ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2`.

The sign in `LocalField.normResidueMulEquiv_unramified` is `+`: the Nakayama map `ρ` behind
`ClassFieldTheory.finiteRec` is characterised by `χ(σ) = inv(ρ(σ) ∪ δχ)`
(`ClassFieldTheory.finrec_nakayama_map_spec`), which is Serre's normalisation of the invariant
map.

This file formalises blueprint chapter `chap:deliverables`.

## References

* J.-P. Serre, *Local Fields*, Chapter XI, §3 (the normalisation, hence the sign)
* J.-P. Serre, *Local Fields*, Chapter XIV (the local existence theorem)

## Tags

local class field theory, local reciprocity, norm residue isomorphism, local existence theorem,
Brauer group, Tate–Nakayama duality
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ValuativeRel Module ClassFieldTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The **local reciprocity map** `rec_K : Kˣ → G_Kᵃᵇ`: `ClassFieldTheory.recMul` for the local
formation module, precomposed with `Kˣ ≅ C_K^{G_K}` (`SeparableClosure.unitsRepInvariantsEquiv`). -/
-- blueprint: def:local-reciprocity
noncomputable def localReciprocityMap :
    Kˣ →* ContinuousCohomology.profiniteAbelianization Gal(SeparableClosure K/K) where
  toFun x := recMul (formationModule K)
    ((SeparableClosure.unitsRepInvariantsEquiv K).symm (Additive.ofMul x))
  map_one' := by simp [recMul]
  map_mul' x y := by simp [recMul]

/-- Unfolding `LocalField.localReciprocityMap`: `rec_K(x)` is `ClassFieldTheory.recMul` at the
invariant `x ∈ C_K^{G_K}`. -/
-- blueprint: def:local-reciprocity
theorem localReciprocityMap_apply (x : Kˣ) :
    localReciprocityMap K x = recMul (formationModule K)
      ((SeparableClosure.unitsRepInvariantsEquiv K).symm (Additive.ofMul x)) := by
  -- `simp only`, not `rfl`: the defeq check of the `MonoidHom` coercion against `recMul` unfolds
  -- `recMul` first and is slow
  simp only [localReciprocityMap, MonoidHom.coe_mk, OneHom.coe_mk]

/-- `rec_K(Kˣ)` is dense in `G_Kᵃᵇ`. -/
-- blueprint: thm:local-reciprocity-dense
theorem denseRange_localReciprocityMap : DenseRange (localReciprocityMap K) := by
  -- `x ↦ x` is a bijection `Kˣ → C_K^{G_K}`, so `rec_K` has the range of CFT_clean's `recMul`
  have hs : Function.Surjective fun x : Kˣ =>
      (SeparableClosure.unitsRepInvariantsEquiv K).symm (Additive.ofMul x) :=
    (SeparableClosure.unitsRepInvariantsEquiv K).symm.surjective.comp Additive.ofMul.surjective
  rw [DenseRange, funext (localReciprocityMap_apply K), ← Function.comp_def, hs.range_comp]
  exact rec_denseRange (formationModule K)

/-- The **universal norms** `N(K) = ⋂_L N_{L/K}(Lˣ) ≤ Kˣ`, over the finite Galois extensions
`L / K` inside `Kˢᵉᵖ`. -/
-- blueprint: def:universal-norm-subgroup
noncomputable def universalNormSubgroup : Subgroup Kˣ :=
  ⨅ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L)
    (_ : IsGalois K L), (Units.map (Algebra.norm K : L →* K)).range

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The universal norms are the norms from all the layers: `N(K) = ⋂_U N_{F_U/K}(F_Uˣ)` over
the open normal subgroups `U ⊴ G_K`, as the finite Galois `L / K` inside `Kˢᵉᵖ` are exactly the
fixed fields `F_U` (Krull's Galois correspondence). -/
-- blueprint: thm:local-reciprocity-ker
theorem mem_universalNormSubgroup_iff (x : Kˣ) :
    x ∈ universalNormSubgroup K ↔ ∀ U : OpenNormalSubgroup Gal(SeparableClosure K/K),
      x ∈ (Units.map (Algebra.norm K :
        IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)) →* K)).range := by
  simp only [universalNormSubgroup, Subgroup.mem_iInf]
  refine ⟨fun h U => ?_, fun h L _ _ => ?_⟩
  · have := SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
    exact h _ this (SeparableClosure.isGalois_fixedField K U)
  · -- `L = F_U` for `U` the fixing subgroup of `L`, open and normal as `L / K` is finite Galois
    obtain ⟨U, hU⟩ := SeparableClosure.exists_openNormalSubgroup_coe_eq K L
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, ← hU]
    exact h U

end LocalField

namespace SeparableClosure

open IntermediateField

variable (K : Type) [Field K]

/-- `G_K = Gal(Kˢᵉᵖ/K)`. -/
local notation "G_K" => Gal(SeparableClosure K/K)

/-- The layer norm `N_{G_K/U}` of the image of `w ∈ F_Uˣ` in `C_K^U` (the layer bridge
`SeparableClosure.quotientUnitsHom`), for an open normal `U ⊴ G_K`, is `N_{F_U/K}(w) ∈ Kˣ`. -/
-- blueprint: thm:local-reciprocity-ker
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
-- blueprint: thm:local-reciprocity-ker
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

end SeparableClosure

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Kernel of local reciprocity**: `rec_K(x) = 1` iff `x` is a universal norm. -/
-- blueprint: thm:local-reciprocity-ker
theorem localReciprocityMap_eq_one_iff (x : Kˣ) :
    localReciprocityMap K x = 1 ↔ x ∈ universalNormSubgroup K := by
  -- CFT_clean's `rec_ker`: `rec(v) = 0` iff `v` is a norm from every layer `C_K^U`
  rw [localReciprocityMap_apply, recMul, toMul_eq_one, rec_ker, mem_universalNorms,
    mem_universalNormSubgroup_iff]
  -- on each layer, the norms from `C_K^U` in `Kˣ` are those from `F_U` (the bridge)
  refine forall_congr' fun U => ?_
  rw [SeparableClosure.mem_normImage_unitsRep_iff, AddEquiv.apply_symm_apply, toMul_ofMul]

end LocalField

namespace groupCohomology

variable (K : Type) [Field K]

/-- For `L / K` finite Galois and `y ∈ Lˣ`, the norm `∑_σ σ • y` of the `Gal(L/K)`-module `Lˣ`
(`Rep.ofAlgebraAutOnUnits K L`) is `N_{L/K}(y)`, for any `Fintype` structure on `Gal(L/K)`. -/
theorem ofAlgebraAutOnUnits_norm_apply (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [Fintype Gal(L/K)] (y : Lˣ) :
    ((Additive.toMul ((Rep.ofAlgebraAutOnUnits K L).ρ.norm (Additive.ofMul y)) : Lˣ) : L) =
      algebraMap K L (Algebra.norm K (y : L)) := by
  cases Subsingleton.elim ‹Fintype Gal(L/K)› (AlgEquiv.fintype K L)
  exact groupCohomology.norm_ofAlgebraAutOnUnits_eq y

end groupCohomology

namespace ClassFieldTheory

variable (K : Type) [Field K]

/-- The kernel of `ClassFieldTheory.finiteRec` for the class module `Lˣ`, read on
`Kˣ ⊆ (Lˣ)^{Gal(L/K)}`: for `v ∈ (Lˣ)^{Gal(L/K)}` the image of `x ∈ Kˣ`, `rec(v) = 0` iff
`x ∈ N_{L/K}(Lˣ)`. -/
theorem finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [DecidableEq Gal(L/K)]
    (c : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K L))
    (hC : TateCohomology.IsClassModule (Rep.ofAlgebraAutOnUnits K L))
    (hγ : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits K L)
      (TateCohomology.tateClassOfCocycle (Rep.ofAlgebraAutOnUnits K L) c))
    (x : Kˣ) (v : (Rep.ofAlgebraAutOnUnits K L).ρ.invariants)
    (hv : v.1 = (Additive.ofMul (Units.map (algebraMap K L : K →* L) x) : Additive Lˣ)) :
    (finiteRec _ c hC hγ).hom ((groupCohomology.H0Iso _).inv.hom v) = 0 ↔
      x ∈ (Units.map (Algebra.norm K : L →* K)).range := by
  have hinj : Function.Injective (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hnorm (y : (Rep.coinvariantsFunctor ℤ Gal(L/K)).obj (Rep.ofAlgebraAutOnUnits K L)) :
      (TateCohomology.tateH0Norm (Rep.ofAlgebraAutOnUnits K L)).hom
        ((groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom y) =
      (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom
        ((TateCohomology.normCoinvariantsToInvariants (Rep.ofAlgebraAutOnUnits K L)).hom y) := by
    have hcomp : (groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv ≫
        TateCohomology.tateH0Norm (Rep.ofAlgebraAutOnUnits K L) =
        TateCohomology.normCoinvariantsToInvariants (Rep.ofAlgebraAutOnUnits K L) ≫
          (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv := by
      rw [TateCohomology.tateH0Norm_eq_H0Iso_comp, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    exact congrArg (fun m => m.hom y) hcomp
  rw [← LinearMap.mem_ker, finiteRec_ker, normSubmodule, LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
      ((Rep.coinvariantsMk ℤ _).app (Rep.ofAlgebraAutOnUnits K L))).1 inferInstance
        ((groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).hom.hom z)
    have hz' : z = (groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom
        (((Rep.coinvariantsMk ℤ _).app (Rep.ofAlgebraAutOnUnits K L)).hom y) := by
      rw [hy, ModuleCat.inv_hom_apply]
    rw [hz', hnorm] at hz
    have hval := congrArg Subtype.val (hinj hz)
    rw [TateCohomology.normCoinvariantsToInvariants_coinvariantsMk] at hval
    refine ⟨Additive.toMul y, Units.ext <| (algebraMap K L).injective ?_⟩
    have hx : algebraMap K L x = ((Additive.toMul (v.1 : Additive Lˣ) : Lˣ) : L) := by
      rw [hv]; rfl
    rw [hx, ← hval]
    let : Fintype Gal(L/K) := Fintype.ofFinite _
    exact (groupCohomology.ofAlgebraAutOnUnits_norm_apply K L (Additive.toMul y)).symm
  · rintro ⟨y, rfl⟩
    refine ⟨(groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom
      (((Rep.coinvariantsMk ℤ _).app (Rep.ofAlgebraAutOnUnits K L)).hom (Additive.ofMul y)), ?_⟩
    rw [hnorm]
    congr 1
    apply Subtype.ext
    refine (TateCohomology.normCoinvariantsToInvariants_coinvariantsMk
      (Rep.ofAlgebraAutOnUnits K L)
      ((Additive.ofMul y : Additive Lˣ) : (Rep.ofAlgebraAutOnUnits K L).V)).trans ?_
    apply Additive.toMul.injective
    apply Units.ext
    let : Fintype Gal(L/K) := Fintype.ofFinite _
    refine (groupCohomology.ofAlgebraAutOnUnits_norm_apply K L y).trans ?_
    rw [hv]
    rfl

end ClassFieldTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Finite local reciprocity** (the norm residue isomorphism): for `L / K` finite Galois,
`Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`. It is induced by CFT_clean's reciprocity homomorphism
`ClassFieldTheory.finiteRec` of the class module `Lˣ` (`LocalField.isClassModule_units`) at a
cocycle representing the fundamental class `u_{L/K}` (`LocalField.fundamentalClass`),
precomposed with `Kˣ → (Lˣ)^{Gal(L/K)} = H⁰(Gal(L/K), Lˣ)`. This map kills the norms and
induces a bijection: its kernel is exactly `N_{L/K}(Lˣ)`
(`ClassFieldTheory.finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff`), and it is surjective
because `ClassFieldTheory.finiteRec` is and `(Lˣ)^{Gal(L/K)} = Kˣ`. -/
-- blueprint: thm:finite-local-reciprocity
noncomputable def normResidueMulEquiv (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] :
    Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range ≃* Abelianization Gal(L/K) :=
  letI : DecidableEq Gal(L/K) := Classical.decEq _
  -- a cocycle `c` representing `u_{L/K}`
  have hc := (ModuleCat.epi_iff_surjective
    (groupCohomology.H2π (Rep.ofAlgebraAutOnUnits K L))).1 inferInstance (fundamentalClass K L)
  have hγ : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits K L)
      (TateCohomology.tateClassOfCocycle (Rep.ofAlgebraAutOnUnits K L) hc.choose) := by
    have h := isFundamentalClass_fundamentalClass K L
    rw [← hc.choose_spec] at h
    exact h
  -- `Kˣ → (Lˣ)^{Gal(L/K)}`, `x ↦ x`
  let ι : Additive Kˣ →+ (Rep.ofAlgebraAutOnUnits K L).ρ.invariants :=
    { toFun := fun x => ⟨Additive.ofMul (Units.map (algebraMap K L : K →* L) x.toMul),
        fun σ => Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
      map_zero' := Subtype.ext <| Additive.toMul.injective <| Units.ext (map_one _)
      map_add' := fun _ _ =>
        Subtype.ext <| Additive.toMul.injective <| Units.ext (map_mul _ _ _) }
  -- `Kˣ → (Lˣ)^{Gal(L/K)} ≅ H⁰(Gal(L/K), Lˣ) → Gal(L/K)ᵃᵇ`
  let rec_L : Additive Kˣ →+ Additive (Abelianization Gal(L/K)) :=
    ((finiteRec (Rep.ofAlgebraAutOnUnits K L) hc.choose (isClassModule_units K L)
      hγ).hom.toAddMonoidHom.comp
        (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom.toAddMonoidHom).comp ι
  -- the kernel of `rec_L` is exactly the norm group
  have hker (x : Kˣ) : MonoidHom.toAdditive.symm rec_L x = 1 ↔
      x ∈ (Units.map (Algebra.norm K : L →* K)).range :=
    toMul_eq_one.trans (finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff K hc.choose
      (isClassModule_units K L) hγ x (ι (Additive.ofMul x)) rfl)
  MulEquiv.ofBijective
    (QuotientGroup.lift _ (MonoidHom.toAdditive.symm rec_L) fun x hx => (hker x).2 hx)
    ⟨(injective_iff_map_eq_one _).2 fun q => QuotientGroup.induction_on q fun x hx =>
        (QuotientGroup.eq_one_iff x).2 ((hker x).1 hx),
      fun a => by
        obtain ⟨h, hh⟩ := finiteRec_surjective (Rep.ofAlgebraAutOnUnits K L) hc.choose
          (isClassModule_units K L) hγ (Additive.ofMul a)
        generalize hw : (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).hom.hom h = w
        obtain ⟨k, hk⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
          ((Additive.toMul (w.1 : Additive Lˣ) : Lˣ) : L)).2 fun σ =>
            congrArg (fun u : Additive Lˣ => ((Additive.toMul u : Lˣ) : L)) (w.2 σ)
        have hk0 : k ≠ 0 := by
          rintro rfl
          rw [map_zero] at hk
          exact (Additive.toMul (w.1 : Additive Lˣ)).ne_zero hk.symm
        refine ⟨QuotientGroup.mk (Units.mk0 k hk0), ?_⟩
        have hι : ι (Additive.ofMul (Units.mk0 k hk0)) = w :=
          Subtype.ext <| Additive.toMul.injective <| Units.ext hk
        have hrec : (finiteRec _ _ (isClassModule_units K L) hγ).hom
            ((groupCohomology.H0Iso _).inv.hom (ι (Additive.ofMul (Units.mk0 k hk0)))) =
              Additive.ofMul a := by
          rw [hι, ← hw, ModuleCat.inv_hom_apply]
          exact hh
        exact congrArg Additive.toMul hrec⟩

end LocalField

/-- The `G`-map `ℤ → C`, `m ↦ m • a`, attached to an invariant `a ∈ Cᴳ` (`ℤ` with trivial
action). -/
noncomputable def Rep.intHomOfInvariant {G : Type} [Group G] (C : Rep.{0} ℤ G)
    (a : C.ρ.invariants) : Rep.trivial ℤ G ℤ ⟶ C :=
  Rep.ofHom
    { toLinearMap := LinearMap.toSpanSingleton ℤ C a.1
      isIntertwining' := fun g => by
        ext
        simp [a.2 g] }

/-- Characters `H¹(G, ℚ/ℤ) = Hom(Gᵃᵇ, ℚ/ℤ)` separate the points of `Gᵃᵇ`. -/
theorem TateCohomology.eq_of_hOneQModZIsoHom_apply_eq {G : Type} [Group G]
    {σ₀ σ₁ : Additive (Abelianization G)}
    (h : ∀ χ : groupCohomology (TateCohomology.QZMod (G := G)) 1,
      (hOneQModZIsoHom G).hom.hom χ σ₀ = (hOneQModZIsoHom G).hom.hom χ σ₁) : σ₀ = σ₁ := by
  rw [← sub_eq_zero]
  refine CharacterModule.eq_zero_of_character_apply fun c' => ?_
  let ψ : Additive (Abelianization G) →ₗ[ℤ] ℚ ⧸ Submodule.span ℤ {(1 : ℚ)} :=
    qModAddCircleEquiv.symm.toLinearMap ∘ₗ c'.toIntLinearMap
  have hψ := h ((hOneQModZIsoHom G).inv.hom ψ)
  rw [Iso.inv_hom_id_apply] at hψ
  have : c' σ₀ = c' σ₁ := by
    have := congrArg qModAddCircleEquiv hψ
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at this
    exact this
  rw [map_sub, this, sub_self]

namespace ClassFieldTheory

open MonoidalCategory TateCohomology groupCohomology

/-- **The reciprocity map against characters.** Let `C` be a class module for the finite group
`G` with fundamental class `[c]`, and let `I : H²(G, C) → ℚ/ℤ` be additive with
`I([c]) = 1/#G`. For `a ∈ Cᴳ` and a character `χ ∈ H¹(G, ℚ/ℤ)`,
`χ(rec_G(a)) = I(f_a* (δχ))`, where `f_a : ℤ → C` is `m ↦ m • a` and `δ : H¹(G, ℚ/ℤ) ≅ H²(G, ℤ)`.
This unwinds the characterising identity `ClassFieldTheory.finrec_nakayama_map_spec`
(`χ(σ) = inv(ρ(σ) ∪ δχ)`): `ρ(rec_G(a))` is the class of `a = f_a*(1)` in `Ĥ⁰(G, C)`, and
`f_a*(1) ∪ δχ = f_a*(1 ∪ δχ) = f_a*(δχ)` by functoriality and unitality of the cup product. -/
theorem hOneQModZIsoHom_finiteRec_H0Iso_inv {G : Type} [Group G] [Finite G]
    [DecidableEq G] (C : Rep.{0} ℤ G) (c : cocycles₂ C) (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (I : groupCohomology C 2 →+ ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
    (hI : I ((groupCohomology.H2π C).hom c) = Submodule.Quotient.mk ((1 : ℚ) / Nat.card G))
    (a : C.ρ.invariants) (χ : groupCohomology (QZMod (G := G)) 1) :
    (hOneQModZIsoHom G).hom.hom χ
        ((finiteRec C c hC hγ).hom ((groupCohomology.H0Iso C).inv.hom a)) =
      I ((groupCohomology.map (MonoidHom.id G) (Rep.intHomOfInvariant C a) 2).hom
        ((hTwoZIsoHOneQModZ G).inv.hom χ)) := by
  let : Fintype G := Fintype.ofFinite G
  set f := Rep.intHomOfInvariant C a
  -- `ρ(rec(a))` is the class of `a` in `Ĥ⁰(G, C)`
  have h1 : (rho C c hC hγ).hom.hom
      ((finiteRec C c hC hγ).hom ((groupCohomology.H0Iso C).inv.hom a)) =
      (tateH0ToTateZero C).hom ((groupCohomology.H0Iso C).inv.hom a) := by
    simp only [finiteRec, recProjection, reciprocityIso, rhoNormQuot, tateH0ToTateZero,
      Iso.symm_hom, Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact Iso.inv_hom_id_apply _ _
  -- the class of `a` is the image of `1 ∈ Ĥ⁰(G, ℤ)` under `f : ℤ → C`
  have h2 : (tateH0ToTateZero C).hom ((groupCohomology.H0Iso C).inv.hom a) =
      ((tateCohomologyFunctor 0).map f).hom groupCohomology.tateFundamentalClass := by
    let one1 : (𝟙_ (Rep ℤ G)).ρ.invariants :=
      ⟨(1 : ℤ), by rw [Representation.mem_invariants]; intro g; simp⟩
    have hnat : (tateH0ToTateZero C).hom
        ((groupCohomology.map (MonoidHom.id G) f 0).hom
          ((groupCohomology.H0Iso (𝟙_ (Rep ℤ G))).inv.hom one1)) =
        ((tateCohomologyFunctor 0).map f).hom
          ((tateH0ToTateZero (𝟙_ (Rep ℤ G))).hom
            ((groupCohomology.H0Iso (𝟙_ (Rep ℤ G))).inv.hom one1)) :=
      congrArg (fun φ => φ.hom ((groupCohomology.H0Iso (𝟙_ (Rep ℤ G))).inv.hom one1))
        (tateH0ToTateZero_naturality f)
    have h0 : (groupCohomology.map (MonoidHom.id G) f 0).hom
        ((groupCohomology.H0Iso (𝟙_ (Rep ℤ G))).inv.hom one1) =
        (groupCohomology.H0Iso C).inv.hom a := by
      apply (ModuleCat.mono_iff_injective (groupCohomology.H0Iso C).hom).1 inferInstance
      rw [← ModuleCat.comp_apply, groupCohomology.map_id_comp_H0Iso_hom, ModuleCat.comp_apply,
        Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
      apply Subtype.ext
      simp only [Rep.invariantsFunctor, f, Rep.intHomOfInvariant, one1]
      exact @one_smul _ _ _ C.hV2.toMulAction _
    rw [← h0]
    exact hnat
  -- `f_*(1) ∪ β = f_*(β)`: functoriality of the cup product and `1 ∪ β = β`
  have h3 : ∀ β : tateCohomology (Zrep (G := G)) 2, (nakayamaCup C).hom
        (((tateCohomologyFunctor 0).map f).hom tateFundamentalClass ⊗ₜ[ℤ] β) =
      ((tateCohomologyFunctor 2).map f).hom β := by
    intro β
    have hsq : MonoidalCategory.tensorHom f (𝟙 (Zrep (G := G))) ≫ trivPairing C =
        trivPairing (Zrep (G := G)) ≫ f := by
      rw [trivPairing, trivPairing, MonoidalCategory.tensorHom_id]
      exact MonoidalCategory.rightUnitor_naturality f
    have hfun := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G)).functorial
      f (𝟙 (Zrep (G := G))) f (trivPairing (Zrep (G := G))) (trivPairing C) hsq 0 2
    rw [CategoryTheory.Functor.map_id] at hfun
    have key := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfun)
      (tateFundamentalClass ⊗ₜ[ℤ] β)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
      ModuleCat.hom_id] at key
    have hunit := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (groupCohomology.tateCup_left_unitor (k := ℤ) (G := G) (𝟙_ (Rep ℤ G)) 2)) β
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_coe,
      id_eq, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply] at hunit
    have hone : (oneHom (k := ℤ) (G := G)).hom 1 = tateFundamentalClass := by
      rw [oneHom_apply]
      exact @one_smul _ _ _ (tateCohomology (𝟙_ (Rep ℤ G)) 0).isModule.toMulAction _
    have he : ∀ (X : Rep ℤ G) (h : tateCohomology X (0 + 2) = tateCohomology X 2) x,
        (eqToHom h).hom x = x := fun _ _ _ => rfl
    rw [unitors_equal, he, hone] at hunit
    simp only [nakayamaCup, ModuleCat.hom_comp, LinearMap.comp_apply, he]
    refine key.trans ?_
    exact congrArg (fun y => ((tateCohomologyFunctor 2).map f).hom y) hunit
  -- `inv` of `Ĥ²(G, C)` against `I`: both send the fundamental class to `1 / #G`
  have h5 : ∀ y, zmodQZ (G := G) (invTop C c hC hγ y) =
      I ((tateCohomologyIsoGroupCohomology C 2).hom.hom y) := by
    intro y
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((isFundamentalClass_iff C _).1 hγ ▸ AddSubgroup.mem_top y)
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, invTop_tateClass, tateClassOfCocycle,
      Iso.inv_hom_id_apply, hI]
    congr 1
    simpa using zmodQZ_intCast (G := G) 1
  have hs := congrArg (zmodQZ (G := G)) (finrec_nakayama_map_spec C c hC hγ
    ((finiteRec C c hC hγ).hom ((groupCohomology.H0Iso C).inv.hom a)) χ)
  rw [charEval, zmodQZ_zmodQZTorsionEquiv_symm, h1, h2, h3, h5] at hs
  refine hs.trans (congrArg I ?_)
  have h6 : (tateCohomologyIsoGroupCohomology C 2).hom.hom
      (((tateCohomologyFunctor 2).map f).hom ((deltaIso (G := G)).hom.hom χ)) =
      (groupCohomology.map (MonoidHom.id G) f 2).hom
        ((tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2).hom.hom
          ((deltaIso (G := G)).hom.hom χ)) :=
    congrArg (fun φ => φ.hom ((deltaIso (G := G)).hom.hom χ))
      (tateCohomologyFunctor_map_comp_isoGroupCohomology (k := ℤ) f 2)
  rw [h6]
  congr 1
  simp only [deltaIso, Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact Iso.inv_hom_id_apply (tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2) _

end ClassFieldTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Unramified normalisation**: for `L / K` unramified and `x ∈ Kˣ`, the norm residue
isomorphism sends the class of `x` to `Frob_{L/K} ^ v_K(x)`; in particular a uniformiser maps to
Frobenius. (Sign convention: the exponent is `+v_K(x)`, because the Nakayama map `ρ` is
characterised by `χ(σ) = inv(ρ(σ) ∪ δχ)` (`ClassFieldTheory.finrec_nakayama_map_spec`), which is
Serre's normalisation of the invariant map.) -/
-- blueprint: thm:local-reciprocity-unramified
theorem normResidueMulEquiv_unramified (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    [IsGalois K L] (h : IsUnramified K L) (x : Kˣ) :
    normResidueMulEquiv K L (QuotientGroup.mk x) =
      Abelianization.of (frobenius K L ^ addVal K (Additive.ofMul x)) := by
  let : DecidableEq Gal(L/K) := Classical.decEq _
  -- `ℚ ⧸ span ℤ {1} ≃+ ℚ/ℤ`
  let E := QuotientAddGroup.quotientAddEquivOfEq
    (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))
  -- `x` as an element of `(Lˣ)^{Gal(L/K)}`
  let a : (Rep.ofAlgebraAutOnUnits K L).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap K L : K →* L) x),
      fun σ => Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  have key : ∀ (c : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K L))
      (hc : (groupCohomology.H2π _).hom c = fundamentalClass K L)
      (hγ : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits K L)
        (TateCohomology.tateClassOfCocycle (Rep.ofAlgebraAutOnUnits K L) c)),
      (finiteRec (Rep.ofAlgebraAutOnUnits K L) c (isClassModule_units K L) hγ).hom
          ((groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom a) =
        Additive.ofMul (Abelianization.of (frobenius K L ^ addVal K (Additive.ofMul x))) := by
    intro c hc hγ
    -- `I = inv_{L/K}`, read in `ℚ ⧸ span ℤ {1}`
    let I : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2 →+ ℚ ⧸ Submodule.span ℤ {(1 : ℚ)} :=
      E.symm.toAddMonoidHom.comp ((cyclicTarget (finrank K L)).subtype.comp
        (inv K L).toAddMonoidHom)
    have hIapp : ∀ z, I z = E.symm (inv K L z : QModZ) := fun _ => rfl
    have hI : I ((groupCohomology.H2π _).hom c) =
        Submodule.Quotient.mk ((1 : ℚ) / Nat.card Gal(L/K)) := by
      rw [hIapp, hc, fundamentalClass, AddEquiv.apply_symm_apply, IsGalois.card_aut_eq_finrank]
      rfl
    refine TateCohomology.eq_of_hOneQModZIsoHom_apply_eq fun χ => ?_
    rw [hOneQModZIsoHom_finiteRec_H0Iso_inv _ c _ hγ I hI a χ]
    set y := (TateCohomology.hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ
    set n := addVal K (Additive.ofMul x)
    -- `v_L ∘ (m ↦ x^m) = v_K(x) • id` on `ℤ`, as `e(L/K) = 1`
    have hv : Rep.intHomOfInvariant _ a ≫ (unitsShortComplex K L).g =
        n • 𝟙 (Rep.trivial ℤ Gal(L/K) ℤ) := by
      ext
      have hx : addVal L ((1 : ℤ) • Additive.ofMul (Units.map (algebraMap K L : K →* L) x)) =
          n • (1 : ℤ) := by
        rw [one_smul, addVal_algebraMap, (isUnramified_iff_ramificationIdx_eq_one K L).mp h,
          smul_eq_mul, mul_one]
        simp only [Nat.cast_one, one_mul, n]
      exact hx
    have hz : ((groupCohomology.functor ℤ Gal(L/K) 2).map (unitsShortComplex K L).g).hom
        ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom y) =
          n • y := by
      have := congrArg (fun φ => φ.hom y)
        ((groupCohomology.functor ℤ Gal(L/K) 2).map_comp (Rep.intHomOfInvariant _ a)
          (unitsShortComplex K L).g)
      refine this.symm.trans ?_
      simp only [hv]
      exact groupCohomology.map_id_zsmul_apply _ 2 y
    have hH2 : ∀ g, groupCohomology.H2TrivialIntAddEquiv Gal(L/K) y g =
        E ((groupCohomology.H1IsoOfIsTrivial TateCohomology.QZMod).hom.hom χ g) := by
      intro g
      simp only [groupCohomology.H2TrivialIntAddEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk,
        Iso.toLinearMap_toLinearEquiv, Iso.trans_hom, ModuleCat.hom_comp, AddHom.toFun_eq_coe,
        LinearMap.coe_toAddHom, LinearMap.coe_comp, LinearEquiv.invFun_eq_symm, Equiv.coe_fn_mk,
        Function.comp_apply, Iso.inv_hom_id_apply, y]
      rfl
    have hinv : (inv K L ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
        y) : QModZ) = n • groupCohomology.H2TrivialIntAddEquiv Gal(L/K) y
          (Additive.ofMul (frobenius K L)) := by
      rw [inv_eq_invUnramified K L h, coe_invUnramified_apply]
      refine (congrArg (fun w => groupCohomology.H2TrivialIntAddEquiv Gal(L/K) w
        (Additive.ofMul (frobenius K L))) hz).trans ?_
      rw [map_zsmul, AddMonoidHom.smul_apply]
    rw [hIapp, hinv, hH2, map_zsmul E.symm, hOneQModZIsoHom_apply_of, ofMul_zpow, map_zsmul]
    exact congrArg (n • ·) (E.symm_apply_apply _)
  rw [normResidueMulEquiv]
  refine key _ ?_ _
  exact Exists.choose_spec (p := fun c => (groupCohomology.H2π _).hom c = fundamentalClass K L) _

/-- The invariant map on the layer `H²(G_K/U, C_K^U)` of the colimit system defining `Br(K)`:
`x ↦ inv_{F_U/K}(x)`, with `x` read in `H²(Gal(F_U/K), F_Uˣ)` through the layer bridge
`SeparableClosure.quotientCohH2UnitsIso`. -/
-- blueprint: thm:brauer-iso
noncomputable def brauerLayerInv (U : OpenNormalSubgroup Gal(SeparableClosure K/K)) :
    groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2 →ₗ[ℤ] QModZ :=
  haveI : FiniteDimensional K
      (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
  haveI := SeparableClosure.isGalois_fixedField K U
  letI f : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2 →+ QModZ :=
    (AddSubgroup.subtype _).comp ((inv K (IntermediateField.fixedField
      (U : Subgroup Gal(SeparableClosure K/K)))).toAddMonoidHom.comp
        (SeparableClosure.quotientCohH2UnitsIso K U).hom.hom.toAddMonoidHom)
  { f with
    map_smul' := fun n x => (congrArg f (int_smul_eq_zsmul _ n x)).trans (map_zsmul f n x) }

/-- Unfolding `LocalField.brauerLayerInv`. -/
-- blueprint: thm:brauer-iso
theorem brauerLayerInv_apply (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
    (x : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2) :
    haveI : FiniteDimensional K
        (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
      SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
    haveI := SeparableClosure.isGalois_fixedField K U
    brauerLayerInv K U x =
      (inv K (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        ((SeparableClosure.quotientCohH2UnitsIso K U).hom.hom x) : QModZ) :=
  rfl

/-- The layer invariant maps are compatible with the inflations of the colimit system
(`LocalField.inv_inf` transported along the layer bridge). -/
-- blueprint: thm:brauer-iso
theorem brauerLayerInv_inflationMap {U V : OpenNormalSubgroup Gal(SeparableClosure K/K)}
    (h : (V : Subgroup Gal(SeparableClosure K/K)) ≤ U)
    (x : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2) :
    brauerLayerInv K V ((ContinuousCohomology.inflationMap h 2).hom x) = brauerLayerInv K U x := by
  have : FiniteDimensional K
      (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
  have : FiniteDimensional K
      (IntermediateField.fixedField (V : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K V.toOpenSubgroup
  have := SeparableClosure.isGalois_fixedField K U
  have := SeparableClosure.isGalois_fixedField K V
  let := SeparableClosure.fixedFieldAlgebra K h
  rw [brauerLayerInv_apply, brauerLayerInv_apply,
    SeparableClosure.quotientCohH2UnitsIso_inflationMap]
  exact inv_inf K _ _ _

/-- The layer invariant maps as a cocone on CFT_clean's finite layer system, with vertex
`ℚ/ℤ`. -/
-- blueprint: thm:brauer-iso
noncomputable def brauerInvCocone :
    Cocone (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2) where
  pt := ModuleCat.of ℤ QModZ
  ι :=
    { app U := ModuleCat.ofHom (brauerLayerInv K U.unop)
      naturality U V f := by
        ext x
        exact brauerLayerInv_inflationMap K _ x }

/-- The invariant map `Br(K) → ℚ/ℤ`: the colimit of the layer invariant maps. -/
-- blueprint: thm:brauer-iso
noncomputable def brauerInv :
    ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 ⟶ (brauerInvCocone K).pt :=
  eqToHom (show ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 =
      colimit (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2) from
    ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)) ≫
    colimit.desc _ (brauerInvCocone K)

/-- On the image of the layer `U`, `LocalField.brauerInv` is the layer invariant map. -/
-- blueprint: thm:brauer-iso
theorem brauerInv_apply_layer (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
    (x : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2) :
    (brauerInv K).hom
        ((colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2)
            (Opposite.op U) ≫
          eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom x) =
      ((brauerInvCocone K).ι.app (Opposite.op U)).hom x := by
  have h : ∀ z, (eqToHom (show ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 =
      colimit (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2) from
        ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide))).hom
      ((eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom z) = z :=
    fun z => by
      rw [← ModuleCat.comp_apply, eqToHom_trans]
      rfl
  exact (congrArg (colimit.desc _ (brauerInvCocone K)).hom (h _)).trans
    (colimit.ι_desc_apply (brauerInvCocone K) (Opposite.op U) x)

/-- `Br(K) → ℚ/ℤ` is injective: each class comes from a layer, on which `inv` is injective. -/
-- blueprint: thm:brauer-iso
theorem brauerInv_injective : Function.Injective (brauerInv K).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hD := ContinuousCohomology.tateProfinite_of_pos (SeparableClosure.unitsRep K) 2 (by decide)
  obtain ⟨U, y, hy⟩ := Concrete.colimit_exists_rep
    (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2) ((eqToHom hD).hom x)
  induction U using Opposite.rec with | op U => ?_
  have hx' : x = ((colimit.ι (ContinuousCohomology.finiteLayerSystem
      (SeparableClosure.unitsRep K) 2) (Opposite.op U) ≫ eqToHom hD.symm).hom y) := by
    rw [ModuleCat.comp_apply, hy, ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl,
      ModuleCat.id_apply]
  rw [hx', brauerInv_apply_layer] at hx
  have : FiniteDimensional K
      (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
  have := SeparableClosure.isGalois_fixedField K U
  replace hx := ZeroMemClass.coe_eq_zero.1 ((brauerLayerInv_apply K U y).symm.trans hx)
  rw [map_eq_zero_iff _ (AddEquiv.injective _)] at hx
  have hy0 : y = 0 := by
    apply (ModuleCat.mono_iff_injective (SeparableClosure.quotientCohH2UnitsIso K U).hom).1
      inferInstance
    rw [hx, map_zero]
  rw [hx', hy0, map_zero]

/-- `Br(K) → ℚ/ℤ` is surjective: `r mod ℤ` is an invariant of the layer of `Kₙ`, `n = den r`. -/
-- blueprint: thm:brauer-iso
theorem brauerInv_surjective : Function.Surjective (brauerInv K).hom := by
  intro q
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective (show QModZ from q)
  -- `r mod ℤ` lies in `(1/n)ℤ/ℤ`, `n = den r`, the invariants of the layer `Kₙ`
  obtain ⟨V, hV⟩ := SeparableClosure.exists_openNormalSubgroup_coe_eq K
    (unramifiedOfDegree K (SeparableClosure K) r.den)
  have hFV : IntermediateField.fixedField (V : Subgroup Gal(SeparableClosure K/K)) =
      unramifiedOfDegree K (SeparableClosure K) r.den := by
    rw [hV]
    exact InfiniteGalois.fixedField_fixingSubgroup _
  have : FiniteDimensional K
      (IntermediateField.fixedField (V : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K V.toOpenSubgroup
  have := SeparableClosure.isGalois_fixedField K V
  have hq : (QuotientAddGroup.mk r : QModZ) ∈
      cyclicTarget (finrank K (IntermediateField.fixedField
        (V : Subgroup Gal(SeparableClosure K/K)))) := by
    rw [hFV, finrank_unramifiedOfDegree K _ r.den_nz]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨r.num, ?_⟩
    rw [cyclicGen, qmod, qmodHom, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_zsmul,
      zsmul_eq_mul, mul_one_div, Rat.num_div_den]
  refine ⟨(colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2)
      (Opposite.op V) ≫
        eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom
      ((SeparableClosure.quotientCohH2UnitsIso K V).inv.hom
        ((inv K (IntermediateField.fixedField (V : Subgroup Gal(SeparableClosure K/K)))).symm
          ⟨_, hq⟩)), ?_⟩
  refine (brauerInv_apply_layer K V _).trans ((brauerLayerInv_apply K V _).trans ?_)
  rw [Iso.inv_hom_id_apply, AddEquiv.apply_symm_apply]

/-- The **local invariant map on the Brauer group**: an additive isomorphism
`inv_K : Br(K) = Ĥ²(G_K, (Kˢᵉᵖ)ˣ) ≃+ ℚ/ℤ`, restricting to `inv_{L/K}` on the image of each layer
`H²(Gal(L/K), Lˣ)` (`LocalField.brauerAddEquiv_apply_layer`; together with
`LocalField.brauer_split_unramified` this determines it). -/
-- blueprint: thm:brauer-iso
noncomputable def brauerAddEquiv :
    ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 ≃+ QModZ :=
  AddEquiv.ofBijective (brauerInv K).hom.toAddMonoidHom
    ⟨brauerInv_injective K, brauerInv_surjective K⟩

/-- `inv_K` restricts to `inv_{L/K}` on each layer: for an open normal `U ⊴ G_K` with fixed field
`L = F_U` and `x ∈ H²(G_K/U, C_K^U)`, the image of `x` in `Br(K)` (the colimit coprojection of
CFT_clean's finite layer system) has invariant `inv_{F_U/K}(x)`, with `x` read in
`H²(Gal(F_U/K), F_Uˣ)` through the layer bridge `SeparableClosure.quotientCohH2UnitsIso`. -/
-- blueprint: thm:brauer-iso
theorem brauerAddEquiv_apply_layer (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
    (x : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2) :
    haveI : FiniteDimensional K
        (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
      SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
    haveI := SeparableClosure.isGalois_fixedField K U
    brauerAddEquiv K
        ((colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2)
            (Opposite.op U) ≫
          eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom x) =
      (inv K (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        ((SeparableClosure.quotientCohH2UnitsIso K U).hom.hom x) : QModZ) :=
  brauerInv_apply_layer K U x

/-- **Local Tate–Nakayama duality**: for a finitely generated `ℤ`-free discrete `G_K`-module `A`
and `i ∈ ℤ`, the topological isomorphism
`Ĥⁱ(G_K, Hom(A, (Kˢᵉᵖ)ˣ)) ≃ Ĥ²⁻ⁱ(G_K, A)^∨`: `ClassFieldTheory.nakayamaTateProfinite` for the
local formation module. -/
-- blueprint: def:tate-nakayama-duality
noncomputable def tateNakayamaDuality (A : Rep ℤ Gal(SeparableClosure K/K)) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : ContinuousCohomology.IsDiscrete A) (i : ℤ) :
    letI := homTateTopologyAll A hA (formationModule K) i
    letI := aSideTopology A (2 - i)
    ContinuousAddEquiv
      (ContinuousCohomology.tateProfinite ((Rep.ihom A).obj (SeparableClosure.unitsRep K)) i)
      (Additive (PontryaginDual (Multiplicative
        (ContinuousCohomology.tateProfinite A (2 - i))))) :=
  nakayamaTateProfinite A hA (formationModule K) i

/-- The open subgroups of finite index of `Kˣ` separate points: for `x ≠ 1` there is an open
subgroup `H ≤ Kˣ` of finite index with `x ∉ H`. If `v_K(x) ≠ 0`, `H = {y | n ∣ v_K(y)}` with
`n = |v_K(x)| + 1` works; if `v_K(x) = 0`, `H` is the kernel of `Kˣ → (𝒪[K] ⧸ 𝓂[K]ᵐ)ˣ`,
`y ↦ y π^{-v_K(y)}`, for `m` large (Krull's intersection theorem). -/
-- blueprint: thm:open-finite-index-separate
theorem exists_subgroup_isOpen_finiteIndex_notMem {x : Kˣ} (hx : x ≠ 1) :
    ∃ H : Subgroup Kˣ, IsOpen (H : Set Kˣ) ∧ H.FiniteIndex ∧ x ∉ H := by
  -- a subgroup containing a ball `{y | v(y - 1) < γ}` (`γ ≠ 0`) is open
  have hopen (H : Subgroup Kˣ) (γ : ValueGroupWithZero K) (hγ : γ ≠ 0)
      (hH : ∀ y : Kˣ, valuation K ((y : K) - 1) < γ → y ∈ H) : IsOpen (H : Set Kˣ) := by
    refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
    have hB : {z : K | valuation K (z - 1) < γ} ∈ nhds ((1 : Kˣ) : K) := by
      rw [Units.val_one]
      exact (IsValuativeTopology.hasBasis_nhds' (1 : K)).mem_of_mem hγ
    exact Filter.mem_of_superset (Units.continuous_val.continuousAt.preimage_mem_nhds hB)
      fun y hy => hH y hy
  -- `y` with `v(y - 1) < 1` is a unit of `𝒪[K]`
  have hball (y : Kˣ) (hy : valuation K ((y : K) - 1) < 1) :
      ∃ u : 𝒪[K]ˣ, Units.map (𝒪[K].subtype : 𝒪[K] →* K) u = y := by
    have hv : valuation K (y : K) = 1 := by
      have h := (valuation K).map_add_eq_of_lt_left (x := (1 : K)) (y := (y : K) - 1)
        (by rwa [map_one])
      rwa [add_sub_cancel, map_one] at h
    have hunit : IsUnit (⟨y, (Valuation.mem_integer_iff _ _).2 hv.le⟩ : 𝒪[K]) :=
      (Valuation.integer.integers _).isUnit_iff_valuation_eq_one.2 hv
    exact ⟨hunit.unit, Units.ext rfl⟩
  -- the units of `𝒪[K]` have valuation `0`
  have hval (u : 𝒪[K]ˣ) :
      addVal K (Additive.ofMul (Units.map (𝒪[K].subtype : 𝒪[K] →* K) u)) = 0 :=
    addVal_units_map_integer_subtype K (Additive.ofMul u)
  by_cases hv : addVal K (Additive.ofMul x) = 0
  swap
  · -- `v(x) ≠ 0`: `H = {y | (n + 1) ∣ v(y)}` with `n = |v(x)|`
    generalize hn : (addVal K (Additive.ofMul x)).natAbs = n
    let φ : Kˣ →* Multiplicative (ZMod (n + 1)) :=
      AddMonoidHom.toMultiplicativeRight ((Int.castAddHom (ZMod (n + 1))).comp (addVal K))
    refine ⟨φ.ker, hopen _ 1 one_ne_zero fun y hy => ?_, inferInstance, fun hxH => ?_⟩
    · obtain ⟨u, rfl⟩ := hball y hy
      rw [MonoidHom.mem_ker]
      simp [φ, hval]
    · rw [MonoidHom.mem_ker] at hxH
      have h0 : ((addVal K (Additive.ofMul x) : ℤ) : ZMod (n + 1)) = 0 := by
        simpa [φ] using hxH
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hv) (Int.natAbs_dvd_natAbs.2 h0)
      rw [Int.natAbs_natCast] at h1
      omega
  · -- `v(x) = 0`: `H = πᶻ U_K^{(m)}`, the kernel of `Kˣ → (𝒪[K] ⧸ 𝓂[K]ᵐ)ˣ`, `y ↦ y π^{-v(y)}`
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hϖ0 : (ϖ : K) ≠ 0 := by simpa using hϖ.ne_zero
    -- `ψ : y ↦ y π^{-v(y)}` takes values in `𝒪[K]ˣ`; `ρ` is `ψ` with this codomain
    let ψ : Kˣ →* Kˣ :=
      MonoidHom.mk' (fun y => y * uniformizerUnit K ^ (-addVal K (Additive.ofMul y)))
        fun a b => by simp only [ofMul_mul, map_add, neg_add, zpow_add, mul_mul_mul_comm]
    have hψapp (y : Kˣ) : ψ y = y * uniformizerUnit K ^ (-addVal K (Additive.ofMul y)) := rfl
    have hψ (y : Kˣ) : ψ y ∈ (Units.map (𝒪[K].subtype : 𝒪[K] →* K)).range := by
      have h : Additive.ofMul (ψ y) ∈ (addVal K).ker := by
        rw [AddMonoidHom.mem_ker, hψapp, ofMul_mul, map_add, ofMul_zpow, map_zsmul,
          addVal_uniformizerUnit, smul_eq_mul, mul_one, add_neg_cancel]
      rwa [ker_addVal] at h
    have hψ0 (y : Kˣ) (hy : addVal K (Additive.ofMul y) = 0) : ψ y = y := by
      rw [hψapp, hy, neg_zero, zpow_zero, mul_one]
    have hι : Function.Injective (Units.map (𝒪[K].subtype : 𝒪[K] →* K)) :=
      Units.map_injective Subtype.val_injective
    let ρ : Kˣ →* 𝒪[K]ˣ := (MonoidHom.ofInjective hι).symm.toMonoidHom.comp (ψ.codRestrict _ hψ)
    have hρ (y : Kˣ) : Units.map (𝒪[K].subtype : 𝒪[K] →* K) (ρ y) = ψ y :=
      MonoidHom.apply_ofInjective_symm hι _
    have hρx : ρ x ≠ 1 := fun h => hx (by rw [← hψ0 x hv, ← hρ, h, map_one])
    -- `ρ(x) ≢ 1 mod 𝓂[K]ᵐ` for some `m` (Krull's intersection theorem)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ((ρ x : 𝒪[K]) - 1) ∉ 𝓂[K] ^ m := by
      by_contra! h
      have h' : ((ρ x : 𝒪[K]) - 1) ∈ ⨅ i : ℕ, 𝓂[K] ^ i := Submodule.mem_iInf _ |>.2 h
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top,
        Ideal.mem_bot, sub_eq_zero] at h'
      exact hρx (Units.ext h')
    let φ : Kˣ →* (𝒪[K] ⧸ 𝓂[K] ^ m)ˣ :=
      (Units.map (Ideal.Quotient.mk (𝓂[K] ^ m) : 𝒪[K] →* 𝒪[K] ⧸ 𝓂[K] ^ m)).comp ρ
    refine ⟨φ.ker, hopen _ (valuation K (ϖ : K) ^ m)
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hϖ0)) fun y hy => ?_, inferInstance,
      fun hxH => hm ((Ideal.Quotient.units_map_mk_eq_one_iff _ _).1 hxH)⟩
    -- `y` in the ball `v(y - 1) < v(ϖ)ᵐ` is a unit `u ≡ 1 mod 𝓂[K]ᵐ` with `ρ(y) = u`
    obtain ⟨u, rfl⟩ := hball y (hy.trans_le (pow_le_one₀ zero_le ϖ.2))
    have hmem : ((u : 𝒪[K]) - 1) ∈ ((𝓂[K] ^ m : Ideal 𝒪[K]) : Set 𝒪[K]) := by
      rw [Irreducible.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) hϖ m]
      exact hy.le
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hι ((hρ _).trans (hψ0 _ (hval u))),
      Ideal.Quotient.units_map_mk_eq_one_iff]
    exact hmem

/-- **Kummer step.** If `K` contains the `n`-th roots of unity, then `Kˣⁿ` contains a norm
subgroup: for the Kummer extension `L = K(ⁿ√Kˣ)` (finite, as `Kˣ / Kˣⁿ` is finite), the norm
residue isomorphism `Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ` and Kummer theory give
`N_{L/K}(Lˣ) ≤ Kˣⁿ`. -/
-- blueprint: thm:kummer-norm-subgroup
theorem containsNormSubgroup_range_powMonoidHom_of_hasEnoughRootsOfUnity (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] : ContainsNormSubgroup (powMonoidHom n : Kˣ →* Kˣ).range := by
  -- `n ≠ 0` in `K`, which has a primitive `n`-th root of unity; so `Kˣ / Kˣⁿ` is finite
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hn : (n : K) ≠ 0 := hζ.neZero'.out
  have := finiteIndex_range_powMonoidHom K n hn
  -- the Kummer extension `L = K(ⁿ√Kˣ)`
  obtain ⟨L, _, _, hfin, hgal, hL⟩ := exists_isGalois_forall_exists_pow_eq n hn
  -- the norm residue map `Kˣ → Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`: surjective, with kernel the norms
  let r : Kˣ →* Abelianization Gal(L/K) :=
    (normResidueMulEquiv K L).toMonoidHom.comp (QuotientGroup.mk' _)
  have hr : Function.Surjective r :=
    (normResidueMulEquiv K L).surjective.comp (QuotientGroup.mk'_surjective _)
  have hker : r.ker = (Units.map (Algebra.norm K : L →* K)).range := by
    ext x
    simp [r]
  refine ⟨L, _, _, hfin, inferInstance, ?_⟩
  rw [← hker]
  exact IsGalois.ker_le_range_powMonoidHom n hL r hr

/-- For `n ≠ 0` in `K`, the subgroup `Kˣⁿ` of `n`-th powers contains a norm subgroup: over
`K' = K(μₙ)` it does (the Kummer step), and `N_{K'/K}(K'ˣⁿ) ≤ Kˣⁿ`, so base change applies. -/
-- blueprint: thm:pow-contains-norm-subgroup
theorem containsNormSubgroup_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
    ContainsNormSubgroup (powMonoidHom n : Kˣ →* Kˣ).range := by
  have : NeZero (n : K) := ⟨hn⟩
  have : NeZero n := .of_neZero_natCast K
  -- `K' = K(μₙ)`: a finite Galois extension, a local field with enough `n`-th roots of unity
  let K' := CyclotomicField n K
  have : FiniteDimensional K K' := IsCyclotomicExtension.finiteDimensional {n} K K'
  have : IsGalois K K' := IsCyclotomicExtension.isGalois {n} K K'
  let := valuativeRelOfFinite K K'
  let := ValuativeRel.topologicalSpace K'
  have := isNonarchimedeanLocalField_of_finite K K'
  have : HasEnoughRootsOfUnity K' n :=
    ⟨IsCyclotomicExtension.exists_isPrimitiveRoot K K' (Set.mem_singleton n) (NeZero.ne n),
      rootsOfUnity.isCyclic K' n⟩
  -- `N_{K'/K}(K'ˣⁿ) ≤ Kˣⁿ`, so the norm subgroup of `K'` inside `K'ˣⁿ` descends to `K`
  refine ContainsNormSubgroup.of_comap_norm (K' := K')
    ((containsNormSubgroup_range_powMonoidHom_of_hasEnoughRootsOfUnity K' n).mono ?_)
  rintro _ ⟨y, rfl⟩
  exact ⟨Units.map (Algebra.norm K : K' →* K) y, by simp⟩

/-- **The local reciprocity map on a finite layer.** For an open normal `U ≤ G_K`, `rec_K(x)`
maps to `1` in `(G_K/U)ᵃᵇ` iff `x ∈ N_{F_U/K}(F_Uˣ)`: the image of `rec_K(x)` in `(G_K/U)ᵃᵇ` is
the finite-layer reciprocity map `ClassFieldTheory.recLayerHom` at `x`, whose kernel is the layer
norm group (`ClassFieldTheory.recLayerHom_eq_zero_iff`), read on `F_U` through the layer
bridge. -/
-- blueprint: thm:local-reciprocity-layer
theorem abelianizedProj_localReciprocityMap_eq_one_iff
    (U : OpenNormalSubgroup Gal(SeparableClosure K/K)) (x : Kˣ) :
    ContinuousCohomology.profiniteAbelianization.abelianizedProj _ U (localReciprocityMap K x) =
        1 ↔
      x ∈ (Units.map (Algebra.norm K : IntermediateField.fixedField
        (U : Subgroup Gal(SeparableClosure K/K)) →* K)).range := by
  rw [localReciprocityMap_apply,
    ← ContinuousCohomology.profiniteAbelianization.toAbelianizedLimit_val_apply,
    toAbelianizedLimit_recMul, recToLimit_apply_val, toMul_eq_one, recLayerHom_eq_zero_iff,
    SeparableClosure.mem_normImage_unitsRep_iff, AddEquiv.apply_symm_apply, toMul_ofMul]

/-- **Artin–Schreier step.** If `K` has characteristic `p`, every open subgroup `H ≤ Kˣ` of
index `p` contains a norm subgroup. The local reciprocity map has dense image and kills the
norms of each finite layer, so the Artin–Schreier symbols `[a, b) = χ_a(rec_K(b))` give, by
counting, every character of `Kˣ / H`; hence `H` is the kernel of some `[a, ·)` and contains the
norm group of the Artin–Schreier extension `K(℘⁻¹(a))`
(`LocalField.containsNormSubgroup_of_index_eq_charP_of_denseRange`). -/
-- blueprint: thm:artin-schreier-norm-subgroup
theorem containsNormSubgroup_of_index_eq_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup Kˣ) (hH : IsOpen (H : Set Kˣ)) (hp : H.index = p) : ContainsNormSubgroup H :=
  containsNormSubgroup_of_index_eq_charP_of_denseRange K p (localReciprocityMap K)
    (denseRange_localReciprocityMap K)
    (fun U x hx => (abelianizedProj_localReciprocityMap_eq_one_iff K U x).2 hx) H hH hp

/-- Every open subgroup of prime index `ℓ` of `Kˣ` contains a norm subgroup: it contains `Kˣ^ℓ`,
which contains a norm subgroup if `ℓ ≠ char K`; if `ℓ = char K`, this is the Artin–Schreier
step. -/
-- blueprint: thm:local-existence-prime
theorem containsNormSubgroup_of_index_prime (H : Subgroup Kˣ) (hH : IsOpen (H : Set Kˣ))
    (hp : H.index.Prime) : ContainsNormSubgroup H := by
  by_cases hℓ : (H.index : K) = 0
  · -- `ℓ = char K`: the Artin–Schreier step
    have := Fact.mk hp
    have := (CharP.charP_iff_prime_eq_zero hp).2 hℓ
    exact containsNormSubgroup_of_index_eq_charP K H.index H hH rfl
  · -- `ℓ ≠ char K`: `Kˣ^ℓ ≤ H` (`Kˣ / H` has order `ℓ`), and `Kˣ^ℓ` contains a norm subgroup
    refine (containsNormSubgroup_range_powMonoidHom K H.index hℓ).mono ?_
    rintro _ ⟨x, rfl⟩
    exact H.pow_index_mem x

/-- **Local existence theorem** (the half used here): every open subgroup of finite index
`H ≤ Kˣ` contains the norm group `N_{L/K}(Lˣ)` of a finite Galois extension `L / K` inside
`Kˢᵉᵖ`. (In full: `H` *is* the norm group of a unique finite abelian `L / K`.) -/
-- blueprint: thm:local-existence
theorem exists_range_units_map_norm_le (H : Subgroup Kˣ) (hH : IsOpen (H : Set Kˣ))
    [H.FiniteIndex] :
    ∃ L : IntermediateField K (SeparableClosure K), FiniteDimensional K L ∧ IsGalois K L ∧
      (Units.map (Algebra.norm K : L →* K)).range ≤ H :=
  -- reduce to prime index (over all local fields), then pass to the Galois closure in `Kˢᵉᵖ`
  (containsNormSubgroup_of_forall_index_prime K
    (fun F _ _ _ _ H hH hp => containsNormSubgroup_of_index_prime F H hH hp) H
    hH).exists_intermediateField

/-- **Local existence theorem in characteristic zero.** If `K` has characteristic zero, every
subgroup of finite index `H ≤ Kˣ` contains the norm group `N_{L/K}(Lˣ)` of a finite Galois extension
`L / K` inside `Kˢᵉᵖ`. No Artin–Schreier step is needed: `H` contains `Kˣⁿ`, `n = [Kˣ : H]`, and
`n ≠ 0` in `K`. -/
-- blueprint: thm:local-existence-char-zero
theorem exists_range_units_map_norm_le_of_charZero [CharZero K] (H : Subgroup Kˣ)
    [H.FiniteIndex] :
    ∃ L : IntermediateField K (SeparableClosure K), FiniteDimensional K L ∧ IsGalois K L ∧
      (Units.map (Algebra.norm K : L →* K)).range ≤ H := by
  refine ((containsNormSubgroup_range_powMonoidHom K H.index
    (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)).mono ?_).exists_intermediateField
  rintro _ ⟨x, rfl⟩
  exact H.pow_index_mem x

/-- The universal norms of a local field are trivial. -/
-- blueprint: thm:universal-norms-trivial
theorem universalNormSubgroup_eq_bot : universalNormSubgroup K = ⊥ := by
  -- a universal norm `x ≠ 1` lies in every norm group, but some open subgroup of finite index
  -- misses it, and that subgroup contains a norm group (the existence theorem)
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  by_contra h
  obtain ⟨H, hHo, hHf, hxH⟩ := exists_subgroup_isOpen_finiteIndex_notMem K h
  obtain ⟨L, hL, hLG, hle⟩ := exists_range_units_map_norm_le K H hHo
  simp only [universalNormSubgroup, Subgroup.mem_iInf] at hx
  exact hxH (hle (hx L hL hLG))

/-- The local reciprocity map is injective: its kernel is the group of universal norms
(`LocalField.localReciprocityMap_eq_one_iff`), which is trivial. -/
-- blueprint: thm:universal-norms-trivial
theorem localReciprocityMap_injective : Function.Injective (localReciprocityMap K) :=
  (injective_iff_map_eq_one _).2 fun x hx => by
    simpa [universalNormSubgroup_eq_bot] using (localReciprocityMap_eq_one_iff K x).1 hx

end LocalField
