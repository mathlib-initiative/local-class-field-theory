/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Existence.ArtinSchreier
public import LocalClassFieldTheory.UnitsCohomology.Basic
public import LocalClassFieldTheory.Foundations.Layers
public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact

/-!
# The `p`-cohomological dimension of a field of characteristic `p` is at most one

For a field `K` of characteristic `p > 0` with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)`, the
profinite Tate cohomology `Ĥⁱ(G_K, B)` of a `G_K`-module `B` of order `p` with trivial action
vanishes for `i ≥ 2`. This is the Artin–Schreier argument:

* the Artin–Schreier map `℘(x) = x ^ p - x` is an additive, `G_K`-equivariant endomorphism of the
  additive Galois module `Kˢᵉᵖ` (`Rep.ofAlgebraAut K Kˢᵉᵖ`); it is onto, `Kˢᵉᵖ` being separably
  closed and `X ^ p - X - a` separable, and its kernel is the prime field `𝔽_p`, so
  `0 → B → Kˢᵉᵖ →℘ Kˢᵉᵖ → 0` is short exact for `B ≅ ℤ/p` embedded onto `𝔽_p`;
* `Ĥⁱ(G_K, Kˢᵉᵖ) = 0` for `i ≥ 1`: each finite layer `Hⁱ(G_K/U, (Kˢᵉᵖ)^U)` is
  `Hⁱ(Gal(F_U/K), F_U)`, which vanishes by the normal basis theorem
  (`IsGalois.tateTrivial_ofAlgebraAut`);
* in the Tate long exact sequence, `Ĥⁱ(G_K, B)` sits between `Ĥⁱ⁻¹(G_K, Kˢᵉᵖ) = 0` and
  `Ĥⁱ(G_K, Kˢᵉᵖ) = 0` for `i ≥ 2`.

## Main definitions

* `SeparableClosure.artinSchreierHom K p`: `℘` as an endomorphism of the additive Galois module
  `Kˢᵉᵖ`.
* `SeparableClosure.artinSchreierInclHom K p B hcard htriv`: an embedding of a `G_K`-module of order
  `p` with trivial action onto `𝔽_p ⊆ Kˢᵉᵖ`.
* `SeparableClosure.quotientAddHom K U`: the layer bridge `F_U ≅ (Kˢᵉᵖ)^U` for the additive Galois
  module.

## Main statements

* `SeparableClosure.artinSchreier_shortExact`: the Artin–Schreier sequence is short exact.
* `SeparableClosure.isZero_tateProfinite_ofAlgebraAut`: `Ĥⁱ(G_K, Kˢᵉᵖ) = 0` for `i ≥ 1`.
* `SeparableClosure.isZero_tateProfinite_trivial_of_charP`: `Ĥⁱ(G_K, B) = 0` for `i ≥ 2`, `B` of
  order `p = char K` with trivial action.

## Implementation notes

The additive Galois module is Mathlib's `Rep.ofAlgebraAut K Kˢᵉᵖ`, read through lcft's
`Rep.ofAlgebraAutAddEquiv`. Its `ℤ`-linear maps are built from additive maps, the `ℤ`-linearity
coming from `map_intCast_smul` (the module structure of the carrier is not syntactically
`AddCommGroup.toIntModule`, so `AddMonoidHom.toIntLinearMap` does not typecheck against it).

This file formalises the node `thm:cd-p-char-p` of blueprint chapter `chap:poitou-tate`, an input
of `thm:cd-two-trivial`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter II, §2.2
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VI, §1

## Tags

Artin–Schreier, cohomological dimension, characteristic p, Galois cohomology
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology IntermediateField Polynomial

universe u

/-- A representation on which `G` acts trivially is discrete: every stabiliser is all of `G`. -/
-- blueprint: thm:cd-p-char-p
theorem ContinuousCohomology.isDiscrete_of_forall_ρ_apply_eq {k G : Type u} [CommRing k]
    [Group G] [TopologicalSpace G] (B : Rep k G) (htriv : ∀ (g : G) (b : B), B.ρ g b = b) :
    IsDiscrete B := fun b => by
  simp only [htriv, Set.ofPred_true, isOpen_univ]

/-- `S ≃ₐ[R] S` acts on `Rep.ofAlgebraAut R S` by evaluation
(`Rep.ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm`, read on an element of the module). -/
-- blueprint: thm:cd-p-char-p
theorem Rep.ofAlgebraAut_ρ_apply (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (g : S ≃ₐ[R] S) (x : Rep.ofAlgebraAut R S) :
    (Rep.ofAlgebraAut R S).ρ g x =
      (Rep.ofAlgebraAutAddEquiv R S).symm (g (Rep.ofAlgebraAutAddEquiv R S x)) := by
  rw [← Rep.ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm, AddEquiv.symm_apply_apply]

namespace SeparableClosure

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- The additive Galois module `Kˢᵉᵖ` is discrete: stabilisers are open in the Krull topology. -/
-- blueprint: thm:cd-p-char-p
theorem isDiscrete_ofAlgebraAut : IsDiscrete (Rep.ofAlgebraAut K (SeparableClosure K)) := by
  intro x
  have h : {g : G_K | (Rep.ofAlgebraAut K (SeparableClosure K)).ρ g x = x} =
      (MulAction.stabilizer G_K (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K) x) : Set G_K) := by
    ext g
    rw [Set.mem_ofPred_eq, Rep.ofAlgebraAut_ρ_apply, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
      AlgEquiv.smul_def, AddEquiv.symm_apply_eq]
  rw [h]
  exact stabilizer_isOpen_of_isIntegral _

section ArtinSchreier

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The Artin–Schreier map `℘(x) = x ^ p - x` on `Kˢᵉᵖ`, additive in characteristic `p`. -/
-- blueprint: thm:cd-p-char-p
noncomputable def artinSchreierAddHom : SeparableClosure K →+ SeparableClosure K where
  toFun x := x ^ p - x
  map_zero' := by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
  map_add' x y := by rw [add_pow_char]; ring

/-- Unfolding `SeparableClosure.artinSchreierAddHom`. -/
-- blueprint: thm:cd-p-char-p
theorem artinSchreierAddHom_apply (x : SeparableClosure K) :
    artinSchreierAddHom K p x = x ^ p - x :=
  rfl

/-- The Artin–Schreier map `℘` on the additive Galois module `Kˢᵉᵖ`, as a `ℤ`-linear map. -/
-- blueprint: thm:cd-p-char-p
noncomputable def artinSchreierLinearMap :
    Rep.ofAlgebraAut K (SeparableClosure K) →ₗ[ℤ] Rep.ofAlgebraAut K (SeparableClosure K) where
  toFun x := (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)).symm
    (artinSchreierAddHom K p (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K) x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' n x := by
    have h := map_intCast_smul
      ((Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)).symm.toAddMonoidHom.comp
        ((artinSchreierAddHom K p).comp
          (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)).toAddMonoidHom)) ℤ ℤ n x
    rw [Int.cast_id] at h
    exact h

/-- Unfolding `SeparableClosure.artinSchreierLinearMap`. -/
-- blueprint: thm:cd-p-char-p
theorem artinSchreierLinearMap_apply (x : Rep.ofAlgebraAut K (SeparableClosure K)) :
    artinSchreierLinearMap K p x = (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)).symm
      (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K) x ^ p -
        Rep.ofAlgebraAutAddEquiv K (SeparableClosure K) x) :=
  rfl

/-- The Artin–Schreier map `℘` as an endomorphism of the additive Galois module `Kˢᵉᵖ`. -/
-- blueprint: thm:cd-p-char-p
noncomputable def artinSchreierHom :
    Rep.ofAlgebraAut K (SeparableClosure K) ⟶ Rep.ofAlgebraAut K (SeparableClosure K) :=
  ConcreteCategory.ofHom (C := Rep ℤ G_K)
    { toLinearMap := artinSchreierLinearMap K p
      isIntertwining' := fun g => LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, artinSchreierLinearMap_apply,
          artinSchreierLinearMap_apply, Rep.ofAlgebraAut_ρ_apply, Rep.ofAlgebraAut_ρ_apply,
          AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        exact congrArg _ (by rw [map_sub, map_pow]) }

/-- On elements, `SeparableClosure.artinSchreierHom` is
`SeparableClosure.artinSchreierLinearMap`. -/
-- blueprint: thm:cd-p-char-p
theorem artinSchreierHom_hom_apply (x : Rep.ofAlgebraAut K (SeparableClosure K)) :
    (artinSchreierHom K p).hom x = artinSchreierLinearMap K p x :=
  rfl

/-- For a `G_K`-module `B` of order `p`, an additive embedding of `B` into `Kˢᵉᵖ` onto the prime
field `𝔽_p`: `B ≃ ℤ/p` (both cyclic of order `p`) followed by `ℤ/p → Kˢᵉᵖ`. -/
-- blueprint: thm:cd-p-char-p
noncomputable def artinSchreierInclAddHom (B : Rep ℤ G_K) (hcard : Nat.card B = p) :
    B →+ Rep.ofAlgebraAut K (SeparableClosure K) :=
  haveI : IsAddCyclic B := isAddCyclic_of_prime_card hcard
  (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)).symm.toAddMonoidHom.comp
    ((ZMod.castHom (dvd_refl p) (SeparableClosure K)).toAddMonoidHom.comp
      (addEquivOfAddCyclicCardEq (hcard.trans (Nat.card_zmod p).symm)).toAddMonoidHom)

/-- Unfolding `SeparableClosure.artinSchreierInclAddHom`. -/
-- blueprint: thm:cd-p-char-p
theorem artinSchreierInclAddHom_apply (B : Rep ℤ G_K) (hcard : Nat.card B = p) (b : B) :
    artinSchreierInclAddHom K p B hcard b = (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)).symm
      (ZMod.castHom (dvd_refl p) (SeparableClosure K)
        (addEquivOfAddCyclicCardEq (hG := isAddCyclic_of_prime_card hcard)
          (hcard.trans (Nat.card_zmod p).symm) b)) :=
  rfl

/-- For a `G_K`-module `B` of order `p` with trivial action, the embedding of `B` into the additive
Galois module `Kˢᵉᵖ` onto `𝔽_p`, as a morphism of `G_K`-modules. -/
-- blueprint: thm:cd-p-char-p
noncomputable def artinSchreierInclHom (B : Rep ℤ G_K) (hcard : Nat.card B = p)
    (htriv : ∀ (g : G_K) (b : B), B.ρ g b = b) : B ⟶ Rep.ofAlgebraAut K (SeparableClosure K) :=
  ConcreteCategory.ofHom (C := Rep ℤ G_K)
    { toLinearMap :=
        { toFun := artinSchreierInclAddHom K p B hcard
          map_add' := map_add _
          map_smul' := fun n x => by
            have h := map_intCast_smul (artinSchreierInclAddHom K p B hcard) ℤ ℤ n x
            rw [Int.cast_id] at h
            exact h }
      isIntertwining' := fun g => LinearMap.ext fun b => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, htriv,
          Rep.ofAlgebraAut_ρ_apply, artinSchreierInclAddHom, AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, AddMonoidHom.comp_apply]
        exact congrArg _ (map_zmodCastHom p g _).symm }

/-- On elements, `SeparableClosure.artinSchreierInclHom` is
`SeparableClosure.artinSchreierInclAddHom`. -/
-- blueprint: thm:cd-p-char-p
theorem artinSchreierInclHom_hom_apply (B : Rep ℤ G_K) (hcard : Nat.card B = p)
    (htriv : ∀ (g : G_K) (b : B), B.ρ g b = b) (b : B) :
    (artinSchreierInclHom K p B hcard htriv).hom b = artinSchreierInclAddHom K p B hcard b :=
  rfl

/-- `℘` kills the prime field: `℘ ∘ ι = 0` (Fermat). -/
-- blueprint: thm:cd-p-char-p
theorem artinSchreierInclHom_comp_artinSchreierHom (B : Rep ℤ G_K) (hcard : Nat.card B = p)
    (htriv : ∀ (g : G_K) (b : B), B.ρ g b = b) :
    artinSchreierInclHom K p B hcard htriv ≫ artinSchreierHom K p = 0 := by
  apply Rep.hom_ext
  ext b
  rw [Rep.hom_comp, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.comp_apply,
    artinSchreierInclHom_hom_apply,
    artinSchreierHom_hom_apply, artinSchreierLinearMap_apply, artinSchreierInclAddHom,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply,
    AddMonoidHom.comp_apply, Rep.zero_hom, Representation.IntertwiningMap.coe_zero, Pi.zero_apply]
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [← map_pow, ZMod.pow_card, sub_self, map_zero]

/-- **The Artin–Schreier sequence** `0 → B → Kˢᵉᵖ →℘ Kˢᵉᵖ → 0` is short exact, for `B` of order
`p = char K` with trivial action: the kernel of `℘` is the prime field
(`CharP.exists_castHom_eq_sub_of_pow_sub_eq`), onto which `B` maps isomorphically, and `℘` is onto
(`Kˢᵉᵖ` is separably closed and `X ^ p - X - a` is separable). -/
-- blueprint: thm:cd-p-char-p
theorem artinSchreier_shortExact (B : Rep ℤ G_K) (hcard : Nat.card B = p)
    (htriv : ∀ (g : G_K) (b : B), B.ρ g b = b) :
    (ShortComplex.mk (artinSchreierInclHom K p B hcard htriv) (artinSchreierHom K p)
      (artinSchreierInclHom_comp_artinSchreierHom K p B hcard htriv)).ShortExact := by
  set e := Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)
  set eB : B ≃+ ZMod p := addEquivOfAddCyclicCardEq (hG := isAddCyclic_of_prime_card hcard)
    (hcard.trans (Nat.card_zmod p).symm)
  have hj : ∀ b, (artinSchreierInclHom K p B hcard htriv).hom b =
      e.symm (ZMod.castHom (dvd_refl p) (SeparableClosure K) (eB b)) := fun b => by
    rw [artinSchreierInclHom_hom_apply, artinSchreierInclAddHom_apply]
  have hexact : Function.Exact (artinSchreierInclHom K p B hcard htriv).hom
      (artinSchreierHom K p).hom := by
    intro x
    rw [artinSchreierHom_hom_apply, artinSchreierLinearMap_apply]
    constructor
    · intro hx
      have h0 : e x ^ p - e x = (0 : SeparableClosure K) ^ p - 0 := by
        rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
        exact (e.symm.map_eq_zero_iff).1 hx
      obtain ⟨i, hi⟩ := CharP.exists_castHom_eq_sub_of_pow_sub_eq p h0
      refine ⟨eB.symm i, ?_⟩
      rw [hj, eB.apply_symm_apply, hi, sub_zero, e.symm_apply_apply]
    · rintro ⟨b, rfl⟩
      rw [hj, e.apply_symm_apply, ← map_pow, ZMod.pow_card, sub_self, map_zero]
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply Functor.reflects_exact_of_faithful (forget₂ (Rep ℤ G_K) (ModuleCat ℤ))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact hexact
  · rw [Rep.mono_iff_injective]
    intro b₁ b₂ h
    rw [hj, hj] at h
    exact eB.injective ((ZMod.castHom (dvd_refl p) (SeparableClosure K)).injective
      (e.symm.injective h))
  · rw [Rep.epi_iff_surjective]
    intro y
    obtain ⟨z, hz⟩ := IsSepClosed.exists_root (X ^ p - X - C (e y) : (SeparableClosure K)[X])
      (by
        rw [degree_eq_natDegree (monic_X_pow_sub_X_sub_C p (e y)).ne_zero,
          natDegree_X_pow_sub_X_sub_C p]
        exact_mod_cast (Fact.out : p.Prime).ne_zero)
      (separable_X_pow_sub_X_sub_C p (e y))
    refine ⟨e.symm z, ?_⟩
    rw [artinSchreierHom_hom_apply, artinSchreierLinearMap_apply, e.apply_symm_apply,
      ← e.symm_apply_apply y]
    congr 1
    simpa [sub_eq_zero] using hz

end ArtinSchreier

/-- The inclusion `F_U ↪ Kˢᵉᵖ` of the fixed field of an open normal `U ⊴ G_K`, between the additive
Galois modules. -/
-- blueprint: thm:cd-p-char-p
noncomputable def fixedFieldAddHom (U : OpenNormalSubgroup G_K) :
    Rep.ofAlgebraAut K (fixedField (U : Subgroup G_K)) →+ Rep.ofAlgebraAut K (SeparableClosure K) :=
  (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)).symm.toAddMonoidHom.comp
    ((fixedField (U : Subgroup G_K)).val.toRingHom.toAddMonoidHom.comp
      (Rep.ofAlgebraAutAddEquiv K (fixedField (U : Subgroup G_K))).toAddMonoidHom)

/-- Unfolding `SeparableClosure.fixedFieldAddHom`. -/
-- blueprint: thm:cd-p-char-p
theorem fixedFieldAddHom_apply (U : OpenNormalSubgroup G_K)
    (y : Rep.ofAlgebraAut K (fixedField (U : Subgroup G_K))) :
    fixedFieldAddHom K U y = (Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)).symm
      ((Rep.ofAlgebraAutAddEquiv K (fixedField (U : Subgroup G_K)) y : SeparableClosure K)) :=
  rfl

/-- The coefficient inclusion `F_U ↪ (Kˢᵉᵖ)^U` for an open normal `U ⊴ G_K`, as a morphism of
`G_K/U`-representations from the restriction of the additive Galois module `F_U` along
`InfiniteGalois.normalAutEquivQuotient : G_K/U ≃* Gal(F_U/K)` to the layer coefficients of
`Kˢᵉᵖ`. -/
-- blueprint: thm:cd-p-char-p
noncomputable def quotientAddHom (U : OpenNormalSubgroup G_K) :
    Rep.res (InfiniteGalois.normalAutEquivQuotient
          (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
        (Rep.ofAlgebraAut K (fixedField (U : Subgroup G_K))) ⟶
      Rep.quotientToInvariants (Rep.ofAlgebraAut K (SeparableClosure K)) (U : Subgroup G_K) :=
  ConcreteCategory.ofHom (C := Rep ℤ (G_K ⧸ (U : Subgroup G_K)))
    { toLinearMap := LinearMap.codRestrict _
        { toFun := fixedFieldAddHom K U
          map_add' := map_add _
          map_smul' := fun n x => by
            have h := map_intCast_smul (fixedFieldAddHom K U) ℤ ℤ n x
            rw [Int.cast_id] at h
            exact h }
        fun y => (Representation.mem_invariants _ _).2 fun σ => by
          rw [MonoidHom.comp_apply, Subgroup.coe_subtype, Rep.ofAlgebraAut_ρ_apply,
            LinearMap.coe_mk, AddHom.coe_mk, fixedFieldAddHom_apply, AddEquiv.apply_symm_apply,
            (mem_fixedField_iff _ _).1
              (Rep.ofAlgebraAutAddEquiv K (fixedField (U : Subgroup G_K)) y).property σ
              σ.property]
      isIntertwining' := fun g => by
        induction g using QuotientGroup.induction_on with | H σ => ?_
        ext x
        have := isGalois_fixedField K U
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.codRestrict_apply, Rep.of_ρ,
          Rep.of_ρ, Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
          LinearMap.coe_restrict_apply, LinearMap.codRestrict_apply, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, InfiniteGalois.normalAutEquivQuotient_apply,
          Rep.ofAlgebraAut_ρ_apply, Rep.ofAlgebraAut_ρ_apply, LinearMap.coe_mk, AddHom.coe_mk,
          fixedFieldAddHom_apply, fixedFieldAddHom_apply, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply, AlgEquiv.restrictNormalHom_apply] }

/-- On elements, `SeparableClosure.quotientAddHom` is `SeparableClosure.fixedFieldAddHom`. -/
-- blueprint: thm:cd-p-char-p
theorem coe_quotientAddHom_apply (U : OpenNormalSubgroup G_K)
    (x : Rep.res (InfiniteGalois.normalAutEquivQuotient
          (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
        (Rep.ofAlgebraAut K (fixedField (U : Subgroup G_K)))) :
    ((quotientAddHom K U).hom x : Rep.ofAlgebraAut K (SeparableClosure K)) =
      fixedFieldAddHom K U x :=
  rfl

/-- The coefficient inclusion `F_U ↪ (Kˢᵉᵖ)^U` is bijective: a `U`-fixed element of `Kˢᵉᵖ` lies in
`F_U`. -/
-- blueprint: thm:cd-p-char-p
theorem bijective_quotientAddHom (U : OpenNormalSubgroup G_K) :
    Function.Bijective (quotientAddHom K U).hom := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [coe_quotientAddHom_apply, coe_quotientAddHom_apply, fixedFieldAddHom_apply,
      fixedFieldAddHom_apply] at h'
    exact (Rep.ofAlgebraAutAddEquiv K (fixedField (U : Subgroup G_K))).injective
      (Subtype.ext ((Rep.ofAlgebraAutAddEquiv K (SeparableClosure K)).symm.injective h'))
  · obtain ⟨v, hv⟩ := y
    have hmem : Rep.ofAlgebraAutAddEquiv K (SeparableClosure K) v ∈
        fixedField (U : Subgroup G_K) := (mem_fixedField_iff _ _).2 fun σ hσ => by
      have h := hv ⟨σ, hσ⟩
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, Rep.ofAlgebraAut_ρ_apply,
        AddEquiv.symm_apply_eq] at h
      exact h
    refine ⟨(Rep.ofAlgebraAutAddEquiv K (fixedField (U : Subgroup G_K))).symm ⟨_, hmem⟩,
      Subtype.ext ?_⟩
    rw [coe_quotientAddHom_apply, fixedFieldAddHom_apply, AddEquiv.apply_symm_apply,
      AddEquiv.symm_apply_apply]

/-- Each finite layer of the positive-degree Tate cohomology of the additive Galois module `Kˢᵉᵖ`
vanishes: `Hⁿ(G_K/U, (Kˢᵉᵖ)^U) ≅ Hⁿ(Gal(F_U/K), F_U) = 0` for `n ≥ 1` (normal basis theorem). -/
-- blueprint: thm:cd-p-char-p
theorem isZero_groupCohomology_quotientToInvariants_ofAlgebraAut (U : OpenNormalSubgroup G_K)
    {n : ℕ} (hn : 0 < n) :
    IsZero (groupCohomology (Rep.quotientToInvariants (Rep.ofAlgebraAut K (SeparableClosure K))
      (U : Subgroup G_K)) n) := by
  have : FiniteDimensional K (fixedField (U : Subgroup G_K)) :=
    finiteDimensional_fixedField K U.toOpenSubgroup
  have := isGalois_fixedField K U
  have h0 : IsZero (groupCohomology (Rep.ofAlgebraAut K (fixedField (U : Subgroup G_K))) n) :=
    groupCohomology.TateTrivial.isZero_groupCohomology_res
      (IsGalois.tateTrivial_ofAlgebraAut K (fixedField (U : Subgroup G_K))) (MonoidHom.id _)
      Function.injective_id n hn
  have := groupCohomology.isIso_map_of_mulEquiv _ _ (bijective_quotientAddHom K U) n
  exact h0.of_iso (asIso (groupCohomology.map _ (quotientAddHom K U) n)).symm

/-- **The additive Galois module `Kˢᵉᵖ` is cohomologically trivial**: `Ĥⁱ(G_K, Kˢᵉᵖ) = 0` for
`i ≥ 1`, as a colimit of vanishing finite layers. -/
-- blueprint: thm:cd-p-char-p
theorem isZero_tateProfinite_ofAlgebraAut {i : ℤ} (hi : 0 < i) :
    IsZero (tateProfinite (Rep.ofAlgebraAut K (SeparableClosure K)) i) := by
  have hi' : ¬ i ≤ 0 := by omega
  refine IsZero.of_iso ?_ (eqToIso (tateProfinite_of_pos _ i hi'))
  rw [IsZero.iff_id_eq_zero]
  refine colimit.hom_ext fun U => ?_
  rw [Category.comp_id, Limits.comp_zero]
  exact (isZero_groupCohomology_quotientToInvariants_ofAlgebraAut K U.unop (by omega)).eq_of_src _ _

/-- **`cd_p(G_K) ≤ 1` in characteristic `p`, on the modules of order `p`**: for `K` a field of
characteristic `p > 0`, a `G_K`-module `B` of order `p` with trivial action and `i ≥ 2`,
`Ĥⁱ(G_K, B) = 0`. In the Tate long exact sequence of the Artin–Schreier sequence
(`SeparableClosure.artinSchreier_shortExact`), `Ĥⁱ(G_K, B)` sits between
`Ĥⁱ⁻¹(G_K, Kˢᵉᵖ) = 0` and `Ĥⁱ(G_K, Kˢᵉᵖ) = 0`
(`SeparableClosure.isZero_tateProfinite_ofAlgebraAut`). -/
-- blueprint: thm:cd-p-char-p
theorem isZero_tateProfinite_trivial_of_charP {p : ℕ} (hp : p.Prime) (hpK : (p : K) = 0)
    (B : Rep ℤ G_K) (htriv : ∀ (g : G_K) (b : B), B.ρ g b = b) (hcard : Nat.card B = p) {i : ℤ}
    (hi : 2 ≤ i) : IsZero (tateProfinite B i) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).2 hpK
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m + 1 := ⟨i - 1, by ring⟩
  have hex₁ := tateProfiniteLES_exact₁_pos_general _ (artinSchreier_shortExact K p B hcard htriv)
    (isDiscrete_of_forall_ρ_apply_eq B htriv) (isDiscrete_ofAlgebraAut K)
    (isDiscrete_ofAlgebraAut K) m (by omega)
  exact hex₁.isZero_X₂ ((isZero_tateProfinite_ofAlgebraAut K (by omega)).eq_of_src _ _)
    ((isZero_tateProfinite_ofAlgebraAut K (by omega)).eq_of_tgt _ _)

end SeparableClosure
