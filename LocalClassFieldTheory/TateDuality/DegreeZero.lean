/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.FieldTheory.Galois.Infinite
public import LocalClassFieldTheory.Unramified.MaximalUnramified
public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteNormMult
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateZeroInvariantsSurjection
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroPadicBridge

/-!
# The degree-zero Tate group of a finite Galois module

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and `A` a
finite discrete `G_K`-module, the degree-zero profinite Tate group `Ĥ⁰(G_K, A)` is the module of
invariants `A^{G_K}` (the ordinary `H⁰` of Neukirch–Schmidt–Wingberg's duality theorem), not a
proper quotient of it.

By definition `Ĥ⁰(G_K, A) = lim_V A^{G_K} / N_{G_K/V}(A^V)` over the open normal subgroups `V`,
along the deflation maps (`ContinuousCohomology.tateProfinite_zero_addEquiv_invLim`). For `A` finite
and discrete the norm groups `N_{G_K/V}(A^V)` vanish for `V` small: if `U` acts trivially on `A` and
`V ≤ U` has index `[U : V]` divisible by `#A` (such `V` exist, as `K` has unramified extensions of
every degree), then `N_{G_K/V} = N_{G_K/U} ∘ N_{U/V}` and `N_{U/V} = [U : V]` kills `A`. So the
inverse limit is `A^{G_K}` itself: the canonical coset map
`A^{G_K} → lim_V A^{G_K} / N_{G_K/V}(A^V)` (`ClassFieldTheory.tateZeroFromInvariantsToInvLim`) is
bijective.

## Main definitions

* `LocalField.tateProfiniteZeroIso`: `Ĥ⁰(G_K, A) ≅ A^{G_K}` for `A` finite and discrete, whose
  inverse is the canonical coset map.

## Main statements

* `ContinuousCohomology.normFiltration_eq_bot_of_dvd`: for a compact group `G`, a `G`-module `A`
  fixed by an open normal `U` and an open normal `V ≤ U` with `#A ∣ [U : V]`, the norm group
  `N_{G/V}(A^V)` vanishes.
* `ClassFieldTheory.tateZeroFromInvariantsToInvLim_bijective`: the coset map
  `A^G → lim_V A^G / N_{G/V}(A^V)` is bijective as soon as one norm group vanishes.
* `LocalField.exists_normFiltration_eq_bot`: for `A` finite and discrete over `G_K`, some norm
  group `N_{G_K/V}(A^V)` vanishes.
* `LocalField.tateProfiniteZeroIso_inv_apply`: the inverse of `LocalField.tateProfiniteZeroIso`
  sends an invariant to its compatible family of cosets.
* `LocalField.tateProfiniteZeroIso_hom_naturality`: the identification is natural in `A`.

## Implementation notes

`A^{G_K}` is `(Rep.invariantsFunctor ℤ G_K).obj A`, the object CFT_clean also uses for the
invariants (`ContinuousCohomology.tateProfiniteZero_padic_addEquiv`). The degree-zero pin is needed
before the comparison of `ContinuousCohomology.tateProfinite` with continuous cohomology, which
covers the degrees `i ≥ 1` only.

The isomorphism is assembled from its additive equivalence, with
`CategoryTheory.ConcreteCategory.ofHom` on both components, rather than with
`LinearEquiv.toModuleIso`: the latter is stated for objects `ModuleCat.of ℤ X`, and unifying
`ModuleCat.of ℤ X` with `ContinuousCohomology.tateProfinite A 0` solves the module instance by
unfolding the profinite Tate group to its limit cone, a term that is not type-correct at implicit
transparency.

The local-field instance arguments of `LocalField.tateProfiniteZeroIso` are binders of the
definition itself rather than section variables, so that its signature does not depend on what its
body mentions: a definition takes only the section variables that its type or body mentions, and
the statement is false without them (for `K` separably closed, `G_K` is trivial and
`Ĥ⁰(G_K, A) = 0`). Every declaration binds `A : Rep ℤ G_K` itself: the local notation `G_K` must
not be used in a `variable` command, where it elaborates to `sorry` without an error.

This file formalises the Stage 3 node `thm:tate-profinite-zero-invariants` of blueprint chapter
`chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §9, and
  Chapter VII, §2

## Tags

Tate cohomology, profinite group, invariants, universal norms, local field
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The norm groups of a finite module vanish deep enough.** If an open normal subgroup `U` of
`G` acts trivially on a `G`-module `A` and `V ≤ U` is open normal with `#A ∣ [U : V]` (so `A` is
finite, as `[U : V] ≠ 0` and `Nat.card A = 0` for infinite `A`), then `N_{G/V}(A^V) = 0`: on
`A^V = A`, `N_{G/V} = N_{G/U} ∘ N_{U/V} = [U : V] · N_{G/U}`
(`ContinuousCohomology.normFiltration_scaling`), and `#A` kills `A`. -/
-- blueprint: thm:tate-profinite-zero-invariants
theorem normFiltration_eq_bot_of_dvd (A : Rep ℤ G) {U V : OpenNormalSubgroup G}
    (hU : ∀ (a : A) (g : (U : Subgroup G)), A.ρ g a = a) (hVU : (V : Subgroup G) ≤ U)
    (hdvd : Nat.card A ∣ (V : Subgroup G).relIndex U) :
    normFiltration A V = ⊥ := by
  rw [normFiltration_scaling A U V hU hVU, AddSubgroup.map_eq_bot_iff]
  intro x _
  obtain ⟨m, hm⟩ := hdvd
  rw [AddMonoidHom.mem_ker, smulAddHom_apply, ← Subgroup.relIndex, hm, Nat.cast_mul, mul_comm,
    mul_smul]
  have hx : (Nat.card A : ℤ) • x = 0 := Subtype.ext (by
    rw [Submodule.coe_smul_of_tower, natCast_zsmul]
    exact card_nsmul_eq_zero')
  rw [hx, smul_zero]

end ContinuousCohomology

namespace ClassFieldTheory

open ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The coset map `A^G → Ĥ⁰(G, A)` is bijective once a norm group vanishes.** If
`N_{G/V₀}(A^{V₀}) = 0` for some open normal `V₀`, the coset map
`A^G → lim_V A^G / N_{G/V}(A^V)` sending `a` to its compatible family of cosets is bijective. It is
injective since its `V₀`-component `A^G → A^G / 0` is. It is surjective since a compatible family
`(x_V)_V` is the family of cosets of a representative `m` of `x_{V₀}`: for every `V`, a
representative of `x_{V ∩ V₀}` maps to `x_{V₀}` in `A^G / 0`, so it is `m`, and it maps to `x_V`. -/
-- blueprint: thm:tate-profinite-zero-invariants
theorem tateZeroFromInvariantsToInvLim_bijective (A : Rep ℤ G) {V₀ : OpenNormalSubgroup G}
    (hV₀ : normFiltration A V₀ = ⊥) :
    Function.Bijective (tateZeroFromInvariantsToInvLim A) := by
  rw [Function.Bijective, injective_iff_map_eq_zero, Function.Surjective]
  refine ⟨fun m hm => ?_, fun y => ?_⟩
  · have h : (tateZeroFromInvariantsToInvLim A m).val V₀ =
        (0 : ↥(invLim (normFiltration A))).val V₀ := by
      rw [hm]
    rwa [tateZeroFromInvariantsToInvLim_coe, ZeroMemClass.coe_zero, Pi.zero_apply,
      QuotientAddGroup.eq_zero_iff, hV₀, AddSubgroup.mem_bot] at h
  · obtain ⟨m, hm⟩ : ∃ m, (QuotientAddGroup.mk m : _ ⧸ normFiltration A V₀) = y.val V₀ :=
      ⟨_, QuotientAddGroup.out_eq' _⟩
    refine ⟨m, Subtype.ext (funext fun V => ?_)⟩
    obtain ⟨w, hw⟩ :
        ∃ w, (QuotientAddGroup.mk w : _ ⧸ normFiltration A (V ⊓ V₀)) = y.val (V ⊓ V₀) :=
      ⟨_, QuotientAddGroup.out_eq' _⟩
    have h₀ := (mem_invLim_iff _ y.val).1 y.property (V ⊓ V₀) V₀
      (normFiltration_mono A inf_le_right)
    have h₁ := (mem_invLim_iff _ y.val).1 y.property (V ⊓ V₀) V
      (normFiltration_mono A inf_le_left)
    rw [← hw, qm_mk] at h₀ h₁
    rw [← hm, QuotientAddGroup.eq, hV₀, AddSubgroup.mem_bot, neg_add_eq_zero] at h₀
    rw [tateZeroFromInvariantsToInvLim_coe, ← h₁, h₀]

end ClassFieldTheory

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

section NormGroups

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Some norm group of a finite discrete `G_K`-module vanishes.** For `K` a nonarchimedean local
field and `A` a finite discrete `G_K`-module, `N_{G_K/V}(A^V) = 0` for some open normal subgroup
`V`. Take `U` open normal acting trivially on `A` (`ContinuousCohomology.exists_openNormal_fixed`)
and `V = U ∩ W`, where `W` is the fixing subgroup of the unramified extension of degree
`#A · [G_K : U]`: then `#A · [G_K : U] = [G_K : W]` divides `[G_K : V] = [U : V] · [G_K : U]`, so
`#A ∣ [U : V]` and `ContinuousCohomology.normFiltration_eq_bot_of_dvd` applies. -/
-- blueprint: thm:tate-profinite-zero-invariants
theorem exists_normFiltration_eq_bot (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) :
    ∃ V : OpenNormalSubgroup G_K, ContinuousCohomology.normFiltration A V = ⊥ := by
  obtain ⟨U, hU⟩ := ContinuousCohomology.exists_openNormal_fixed A hA
  have hd : (U : Subgroup G_K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨W, hW⟩ := SeparableClosure.exists_openNormalSubgroup_coe_eq K
    (unramifiedOfDegree K (SeparableClosure K) (Nat.card A * (U : Subgroup G_K).index))
  have hWi : (W : Subgroup G_K).index = Nat.card A * (U : Subgroup G_K).index := by
    rw [hW, ← IntermediateField.finrank_eq_fixingSubgroup_index,
      finrank_unramifiedOfDegree K _ (mul_ne_zero Nat.card_pos.ne' hd)]
  refine ⟨U ⊓ W, ContinuousCohomology.normFiltration_eq_bot_of_dvd A hU inf_le_left ?_⟩
  have h₁ := Subgroup.relIndex_mul_index (inf_le_left : (U : Subgroup G_K) ⊓ W ≤ U)
  have h₂ := Subgroup.index_dvd_of_le (inf_le_right : (U : Subgroup G_K) ⊓ W ≤ W)
  rw [hWi, ← h₁] at h₂
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hd) h₂

end NormGroups

/-- **The degree-zero Tate group of a finite module is its invariants**: for `K` a nonarchimedean
local field and `A` a finite discrete `G_K`-module, `Ĥ⁰(G_K, A) = tateProfinite A 0 ≅ A^{G_K}`.

`Ĥ⁰(G_K, A)` is the inverse limit of the quotients `A^{G_K} / N_{G_K/V}(A^V)` along deflation
(`ContinuousCohomology.tateProfinite_zero_addEquiv_invLim`), and the norm group `N_{G_K/V}(A^V)`
vanishes once `V` lies in an open normal `U` acting trivially on `A`, with `#A ∣ [U : V]`
(`LocalField.exists_normFiltration_eq_bot`). So the canonical coset map
`ClassFieldTheory.tateZeroFromInvariantsToInvLim` from `A^{G_K}` to the inverse limit is bijective
(`ClassFieldTheory.tateZeroFromInvariantsToInvLim_bijective`); the inverse of this isomorphism is
that coset map (`LocalField.tateProfiniteZeroIso_inv_apply`). -/
-- blueprint: thm:tate-profinite-zero-invariants
noncomputable def tateProfiniteZeroIso [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) :
    ContinuousCohomology.tateProfinite A 0 ≅ (Rep.invariantsFunctor ℤ G_K).obj A :=
  let e : ContinuousCohomology.tateProfinite A 0 ≃+ (Rep.invariantsFunctor ℤ G_K).obj A :=
    (ContinuousCohomology.tateProfinite_zero_addEquiv_invLim A).trans
      (AddEquiv.ofBijective (ClassFieldTheory.tateZeroFromInvariantsToInvLim A) (by
        obtain ⟨V, hV⟩ := exists_normFiltration_eq_bot K A hA
        exact ClassFieldTheory.tateZeroFromInvariantsToInvLim_bijective A hV)).symm
  { hom := ConcreteCategory.ofHom e.toIntLinearEquiv.toLinearMap
    inv := ConcreteCategory.ofHom e.symm.toIntLinearEquiv.toLinearMap
    hom_inv_id := by
      ext x
      rw [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom, ConcreteCategory.hom_ofHom,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, AddEquiv.coe_toIntLinearEquiv,
        AddEquiv.coe_toIntLinearEquiv, AddEquiv.symm_apply_apply, ConcreteCategory.id_apply]
    inv_hom_id := by
      ext a
      rw [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom, ConcreteCategory.hom_ofHom,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, AddEquiv.coe_toIntLinearEquiv,
        AddEquiv.coe_toIntLinearEquiv, AddEquiv.apply_symm_apply, ConcreteCategory.id_apply] }

section API

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The inverse of `LocalField.tateProfiniteZeroIso` is the canonical coset map: it sends an
invariant `a ∈ A^{G_K}` to the element of `Ĥ⁰(G_K, A)` whose image in
`lim_V A^{G_K} / N_{G_K/V}(A^V)` is the family of cosets `V ↦ a + N_{G_K/V}(A^V)`. -/
-- blueprint: thm:tate-profinite-zero-invariants
theorem tateProfiniteZeroIso_inv_apply (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) (a : (Rep.invariantsFunctor ℤ G_K).obj A) :
    (tateProfiniteZeroIso K A hA).inv a =
      (ContinuousCohomology.tateProfinite_zero_addEquiv_invLim A).symm
        (ClassFieldTheory.tateZeroFromInvariantsToInvLim A a) := by
  rw [tateProfiniteZeroIso, ConcreteCategory.hom_ofHom, LinearEquiv.coe_toLinearMap,
    AddEquiv.coe_toIntLinearEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    AddEquiv.ofBijective_apply]

/-- **Naturality of `LocalField.tateProfiniteZeroIso`.** For a morphism `f : A ⟶ B` of finite
discrete `G_K`-modules, the identifications `Ĥ⁰(G_K, -) ≅ (-)^{G_K}` intertwine the map induced by
`f` on `Ĥ⁰` (`ContinuousCohomology.tateProfiniteMap`) with the map induced on invariants: on the
inverse-limit model both send the family of cosets of `a` to the family of cosets of `f a`
(`ContinuousCohomology.tateProfinite_zero_addEquiv_invLim_naturality`). -/
-- blueprint: thm:tate-profinite-zero-invariants
@[reassoc]
theorem tateProfiniteZeroIso_hom_naturality {A B : Rep ℤ G_K} [Finite A] [Finite B]
    (hA : ContinuousCohomology.IsDiscrete A) (hB : ContinuousCohomology.IsDiscrete B)
    (f : A ⟶ B) :
    ContinuousCohomology.tateProfiniteMap A B f 0 ≫ (tateProfiniteZeroIso K B hB).hom =
      (tateProfiniteZeroIso K A hA).hom ≫ (Rep.invariantsFunctor ℤ G_K).map f := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  ext a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, tateProfiniteZeroIso_inv_apply,
    tateProfiniteZeroIso_inv_apply]
  rw [AddEquiv.eq_symm_apply]
  have hnat := DFunLike.congr_fun
    (ContinuousCohomology.tateProfinite_zero_addEquiv_invLim_naturality A B f)
    ((ContinuousCohomology.tateProfinite_zero_addEquiv_invLim A).symm
      (ClassFieldTheory.tateZeroFromInvariantsToInvLim A a))
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, LinearMap.toAddMonoidHom_coe] at hnat
  refine hnat.trans (Subtype.ext (funext fun V => ?_))
  rw [ContinuousCohomology.invLimNormMap_coe, ClassFieldTheory.tateZeroFromInvariantsToInvLim_coe,
    ClassFieldTheory.tateZeroFromInvariantsToInvLim_coe, ContinuousCohomology.invLimLayerMap_mk,
    LinearMap.toAddMonoidHom_coe]

end API

end LocalField
