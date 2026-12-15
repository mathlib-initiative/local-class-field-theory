/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Extending characters into the circle group

The circle group `Circle` is divisible, hence an injective abelian group: a character into
`Circle` defined on a subgroup extends to the whole group. This file records that fact and the
two exactness statements for Pontryagin duals that follow from it: if `χ` is a continuous
character of `M` that is trivial on the kernel of a homomorphism `φ : M →* N`, then `χ = ψ ∘ φ`
for a continuous character `ψ` of `N`, provided that

* `N` is discrete (then the extension is purely algebraic), or
* `M` is compact, `N` is profinite and `φ` is continuous.

These say that the Pontryagin dual of an exact sequence of discrete groups, or of compact groups
with a profinite target, is exact at the corresponding term.

## Main statements

* `Circle.exists_monoidHom_comp_eq_of_injective`: a character into `Circle` extends along an
  injective homomorphism of commutative groups.
* `Circle.exists_monoidHom_comp_eq_of_ker_le`: a character into `Circle` that is trivial on the
  kernel of `φ : M →* N`, with `N` commutative, factors through `φ`.
* `PontryaginDual.exists_apply_eq_of_discreteTopology`: the continuous version for a discrete
  target.
* `PontryaginDual.exists_apply_eq_of_compactSpace`: the continuous version for a compact source, a
  profinite target and a continuous `φ`.

## Implementation notes

In the compact case, the character descends to a continuous character of the range of `φ` (the
corestriction of `φ` is a quotient map, from a compact space onto a Hausdorff one). As `Circle`
has no small subgroups, that character is trivial on an open subgroup of the range, hence on the
trace of an open normal subgroup `W` of `N`; it then extends algebraically to `N ⧸ W`, which is
discrete.

This file realises the node `thm:circle-character-extension` of blueprint chapter
`chap:poitou-tate`, an input of the Stage 4 node `def:aside-les-dual`.

## Tags

Pontryagin dual, character, circle group, divisible group, profinite group
-/

@[expose] public section

open Function

namespace Circle

/-- **`Circle` is an injective abelian group**: written additively, it satisfies Baer's
criterion, because it is divisible (every element `exp(i t)` has the `n`-th root `exp(i t / n)`). -/
-- blueprint: thm:circle-character-extension
theorem baer_additive : Module.Baer ℤ (Additive Circle) := by
  let : DivisibleBy (Additive Circle) ℤ :=
    { div := fun x n =>
        Additive.ofMul (Circle.exp (Complex.arg ((Additive.toMul x : Circle) : ℂ) / n))
      div_zero := fun x => by simp
      div_cancel := fun {n} x hn => by
        apply Additive.toMul.injective
        rw [toMul_zsmul, toMul_ofMul, ← Circle.exp_intCast_mul,
          mul_div_cancel₀ _ (by exact_mod_cast hn), Circle.exp_arg] }
  exact Module.Baer.of_divisible _

/-- **Characters into `Circle` extend from subgroups**: for an injective homomorphism `f : M →* N`
of commutative groups, every character `χ : M →* Circle` is `ψ ∘ f` for a character `ψ` of `N`
(`Circle.baer_additive`). -/
-- blueprint: thm:circle-character-extension
theorem exists_monoidHom_comp_eq_of_injective {M N : Type*} [CommGroup M] [CommGroup N]
    (f : M →* N) (hf : Injective f) (χ : M →* Circle) : ∃ ψ : N →* Circle, ψ.comp f = χ := by
  obtain ⟨h, hh⟩ := baer_additive.extension_property_addMonoidHom (MonoidHom.toAdditive f) hf
    (MonoidHom.toAdditive χ)
  exact ⟨MonoidHom.toAdditive.symm h, MonoidHom.ext fun m =>
    congrArg Additive.toMul (DFunLike.congr_fun hh (Additive.ofMul m))⟩

/-- **A character into `Circle` factors through every homomorphism whose kernel it contains**: if
`χ : M →* Circle` is trivial on the kernel of `φ : M →* N`, with `N` commutative, then `χ = ψ ∘ φ`
for a character `ψ` of `N`. The character `χ` descends to the range of `φ`, and extends from
there to `N` (`Circle.exists_monoidHom_comp_eq_of_injective`). -/
-- blueprint: thm:circle-character-extension
theorem exists_monoidHom_comp_eq_of_ker_le {M N : Type*} [Group M] [CommGroup N] (φ : M →* N)
    (χ : M →* Circle) (h : φ.ker ≤ χ.ker) : ∃ ψ : N →* Circle, ψ.comp φ = χ := by
  have hker : φ.rangeRestrict.ker ≤ χ.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact h
  let χ' : φ.range →* Circle :=
    (φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective) ⟨χ, hker⟩
  have hχ' : ∀ m, χ' (φ.rangeRestrict m) = χ m := fun m =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨χ, hker⟩ m
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_eq_of_injective φ.range.subtype
    φ.range.subtype_injective χ'
  refine ⟨ψ, MonoidHom.ext fun m => ?_⟩
  rw [MonoidHom.comp_apply, ← hχ' m, ← hψ]
  rfl

end Circle

namespace PontryaginDual

/-- **Dual exactness into a discrete group**: a continuous character `χ` of `M` that is trivial on
the kernel of a homomorphism `φ : M →* N` to a discrete commutative group is `ψ ∘ φ` for a
continuous character `ψ` of `N`. Neither the topology of `M` nor the continuity of `φ` plays a
role. -/
-- blueprint: thm:circle-character-extension
theorem exists_apply_eq_of_discreteTopology {M N : Type*} [Group M] [TopologicalSpace M]
    [CommGroup N] [TopologicalSpace N] [DiscreteTopology N] (φ : M →* N)
    (χ : PontryaginDual M) (h : φ.ker ≤ (χ : M →* Circle).ker) :
    ∃ ψ : PontryaginDual N, ∀ m, ψ (φ m) = χ m := by
  obtain ⟨ψ, hψ⟩ := Circle.exists_monoidHom_comp_eq_of_ker_le φ (χ : M →* Circle) h
  exact ⟨⟨ψ, continuous_of_discreteTopology⟩, fun m => DFunLike.congr_fun hψ m⟩

/-- **Dual exactness from a compact group into a profinite group**: a continuous character `χ` of
a compact group `M` that is trivial on the kernel of a continuous homomorphism `φ : M →* N` to a
profinite commutative group is `ψ ∘ φ` for a continuous character `ψ` of `N`. -/
-- blueprint: thm:circle-character-extension
theorem exists_apply_eq_of_compactSpace {M N : Type*} [Group M] [TopologicalSpace M]
    [CompactSpace M] [CommGroup N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    [T2Space N] [TotallyDisconnectedSpace N] (φ : M →* N) (hφ : Continuous φ)
    (χ : PontryaginDual M) (h : φ.ker ≤ (χ : M →* Circle).ker) :
    ∃ ψ : PontryaginDual N, ∀ m, ψ (φ m) = χ m := by
  -- `χ` descends to a continuous character `χ'` of the range `R` of `φ`: the corestriction
  -- `p : M → R` is a continuous surjection from a compact space onto a Hausdorff one, hence a
  -- quotient map.
  set R := φ.range with hR
  set p := φ.rangeRestrict with hp
  have hpcont : Continuous p := hφ.subtype_mk _
  have hquot := hpcont.isClosedMap.isQuotientMap hpcont φ.rangeRestrict_surjective
  have hker : p.ker ≤ (χ : M →* Circle).ker := by
    rw [hp, MonoidHom.ker_rangeRestrict]
    exact h
  let χ' : R →* Circle := (p.liftOfSurjective φ.rangeRestrict_surjective) ⟨χ, hker⟩
  have hχ' : ∀ m, χ' (p m) = χ m := fun m =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨(χ : M →* Circle), hker⟩ m
  have hχ'cont : Continuous χ' := by
    rw [hquot.continuous_iff]
    have : (χ' : R → Circle) ∘ p = χ := funext hχ'
    rw [this]
    exact χ.continuous
  -- `R` is profinite and `Circle` has no small subgroups, so `χ'` is trivial on an open
  -- subgroup `H` of `R`.
  have : CompactSpace R := isCompact_iff_compactSpace.mp (by
    rw [hR, MonoidHom.coe_range]
    exact isCompact_range hφ)
  have h1arc : (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2) := by
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos]), Circle.arg_eq_zero.mpr rfl,
      abs_zero]
    linarith [Real.pi_pos]
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((Circle.isOpen_centeredArc _).preimage hχ'cont) (by simpa using h1arc)
  have hHχ : ∀ r ∈ H, χ' r = 1 := fun r hr =>
    Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ => by
      simpa using hH (pow_mem hr n)
  -- `H` is the trace on `R` of an open neighbourhood `O` of `1` in `N`, which contains an open
  -- normal subgroup `W` of `N`.
  obtain ⟨O, hOopen, hO⟩ := isOpen_induced_iff.mp H.isOpen
  have h1O : (1 : N) ∈ O := by
    have : (1 : R) ∈ Subtype.val ⁻¹' O := by
      rw [hO]
      exact one_mem H
    simpa using this
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hOopen h1O
  -- `χ'` factors through `R → N ⧸ W`, the factorization extends to the discrete group `N ⧸ W`,
  -- and the extension is continuous on `N`.
  set q : N →* N ⧸ (W : Subgroup N) := QuotientGroup.mk' (W : Subgroup N) with hq
  obtain ⟨ψ₀, hψ₀⟩ := Circle.exists_monoidHom_comp_eq_of_ker_le (q.comp R.subtype) χ' (by
    intro r hr
    apply hHχ
    have hrW : (r : N) ∈ (W : Subgroup N) := (QuotientGroup.eq_one_iff _).mp hr
    have : r ∈ Subtype.val ⁻¹' O := hW hrW
    rwa [hO] at this)
  have hψcont : Continuous (ψ₀.comp q) :=
    (continuous_of_discreteTopology : Continuous ψ₀).comp QuotientGroup.continuous_mk
  exact ⟨⟨ψ₀.comp q, hψcont⟩, fun m => (DFunLike.congr_fun hψ₀ (p m)).trans (hχ' m)⟩

end PontryaginDual
