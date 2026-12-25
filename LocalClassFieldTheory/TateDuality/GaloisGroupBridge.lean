/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# The absolute Galois group `Aut(K̄/K)` and the Galois group `Gal(Kˢᵉᵖ/K)`

Mathlib's absolute Galois group `Field.absoluteGaloisGroup K` is the group `Aut(K̄/K)` of the
`K`-automorphisms of the algebraic closure `K̄ = AlgebraicClosure K`, with the Krull topology. The
Galois cohomology of this development is that of `G_K = Gal(Kˢᵉᵖ/K)`, the Galois group of the
separable closure `Kˢᵉᵖ = SeparableClosure K`, which Mathlib realises as the separable closure of
`K` in `K̄`. An automorphism of `K̄` over `K` preserves `Kˢᵉᵖ`, and restriction to `Kˢᵉᵖ` is a
continuous homomorphism `Aut(K̄/K) → Gal(Kˢᵉᵖ/K)`
(`Field.absoluteGaloisGroup.restrictSeparableClosure`). It is an isomorphism of topological
groups:

* for `K` perfect, `K̄` is separable over `K`, so `Kˢᵉᵖ` is all of `K̄` and restriction is
  bijective; it is a homeomorphism, being a continuous bijection from a compact group onto a
  Hausdorff group (`Field.absoluteGaloisGroupEquivGalSep`);
* for every field `K`, `K̄ / Kˢᵉᵖ` is purely inseparable, so an automorphism of `K̄` is
  determined by its restriction to `Kˢᵉᵖ` (injectivity), every automorphism of `Kˢᵉᵖ` extends to
  the normal extension `K̄` (surjectivity), and an automorphism of `K̄` fixes `x ∈ K̄` if and only
  if its restriction fixes the power `x ^ q ^ n` of `x` lying in `Kˢᵉᵖ`, so the inverse of
  restriction is continuous and restriction is open
  (`Field.absoluteGaloisGroupEquivGalSepGeneral`).

This is the group side of the bridge (Stage 6 of blueprint chapter `chap:poitou-tate`) from local
Tate duality over `Rep ℤ G_K` to Mathlib's `continuousCohomology` over `Field.absoluteGaloisGroup`,
the world of `ContinuousCohomology.tateShafarevich`. The file also equips
`Field.absoluteGaloisGroup K` with the instances of a profinite group, for every `K`: it is
Hausdorff and totally disconnected (`K̄ / K` is algebraic), and compact, being homeomorphic to
`Gal(Kˢᵉᵖ/K)` through `Field.absoluteGaloisGroupEquivGalSepGeneral`.

Both isomorphisms are proved (the bijectivity of restriction for `K` perfect, and its bijectivity
and openness for every field); the file has no `sorry`.

## Main definitions

* `Field.absoluteGaloisGroup.restrictSeparableClosure K`: restriction `Aut(K̄/K) →ₜ* Gal(Kˢᵉᵖ/K)`.
* `Field.absoluteGaloisGroupEquivGalSep K`: for `K` perfect, the isomorphism of topological groups
  `Aut(K̄/K) ≃ₜ* Gal(Kˢᵉᵖ/K)` given by restriction.
* `Field.absoluteGaloisGroupEquivGalSepGeneral K`: the same isomorphism, for every field `K`.

## Main statements

* `Field.absoluteGaloisGroup.bijective_restrictSeparableClosure_of_perfectField`: for `K` perfect,
  restriction is bijective.
* `Field.absoluteGaloisGroup.bijective_restrictSeparableClosure`: restriction is bijective.
* `Field.absoluteGaloisGroup.isOpenMap_restrictSeparableClosure`: restriction is open.
* `Field.absoluteGaloisGroup.instCompactSpace`: the absolute Galois group is compact.

## Implementation notes

Both isomorphisms are restriction itself (`Field.absoluteGaloisGroupEquivGalSep_apply`,
`Field.absoluteGaloisGroupEquivGalSepGeneral_apply`): the data is fixed by construction, and the
statements are the properties of the restriction map. Restriction is Mathlib's restriction to a
normal intermediate field (`Field.absoluteGaloisGroup.restrictSeparableClosure_apply`), and the
proofs read it through that lemma and the API of `AlgEquiv.restrictNormalHom`. For `K` perfect,
the continuity of the inverse comes from the compactness of `Aut(K̄/K)`, `K̄ / K` being then
Galois; for a general field it comes from the openness of restriction, and the compactness of
`Aut(K̄/K)` is a consequence of the isomorphism (`Field.absoluteGaloisGroup.instCompactSpace`,
declared after it).

The openness of restriction is the continuity of its inverse, checked on stabilisers by the
Krull-topology criterion `AlgEquiv.continuous_of_isOpen_setOf_apply_eq`: for `x ∈ K̄` and `n` with
`y = x ^ q ^ n ∈ Kˢᵉᵖ` (`q` the exponential characteristic, `IsPurelyInseparable.pow_mem`), the
elements of `Gal(Kˢᵉᵖ/K)` whose preimage fixes `x` form the stabiliser of `y`, which is open, the
Frobenius `x ↦ x ^ q ^ n` of `K̄` being injective.

`Field.absoluteGaloisGroup K` is a definition, `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`; the
instances and the restriction map are stated through it, as Mathlib's
`Field.absoluteGaloisGroup.mapOfAlgebra` does.

This file formalises the Stage 6 nodes `def:absgal-galsep-iso-perfect` and
`def:absgal-galsep-iso-general` of blueprint chapter `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §1
* J.-P. Serre, *Galois Cohomology*, Chapter II, §1

## Tags

absolute Galois group, separable closure, algebraic closure, Krull topology, profinite group
-/

@[expose] public section

namespace Field

variable (K : Type*) [Field K]

namespace absoluteGaloisGroup

/-- The Krull topology of the absolute Galois group is Hausdorff, `K̄ / K` being algebraic. -/
-- blueprint: def:absgal-galsep-iso-perfect
instance instT2Space : T2Space (absoluteGaloisGroup K) :=
  inferInstanceAs (T2Space Gal(AlgebraicClosure K/K))

/-- The Krull topology of the absolute Galois group is totally disconnected, `K̄ / K` being
algebraic. -/
-- blueprint: def:absgal-galsep-iso-perfect
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (absoluteGaloisGroup K) :=
  inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure K/K))

/-- **Restriction to the separable closure**: an automorphism of `K̄ = AlgebraicClosure K` over
`K` preserves the separable closure `Kˢᵉᵖ = SeparableClosure K` of `K` in `K̄`, a normal
extension of `K`, and restricts to an automorphism of it. Restriction is a continuous
homomorphism `Aut(K̄/K) → Gal(Kˢᵉᵖ/K)` (`AlgEquiv.restrictNormalHom`,
`InfiniteGalois.restrictNormalHom_continuous`). -/
-- blueprint: def:absgal-galsep-iso-perfect
noncomputable def restrictSeparableClosure :
    absoluteGaloisGroup K →ₜ* Gal(SeparableClosure K/K) where
  toMonoidHom := AlgEquiv.restrictNormalHom (separableClosure K (AlgebraicClosure K))
  continuous_toFun := InfiniteGalois.restrictNormalHom_continuous _

/-- Restriction to the separable closure is Mathlib's restriction to the normal intermediate field
`Kˢᵉᵖ` of `K̄ / K`, `AlgEquiv.restrictNormalHom`. -/
-- blueprint: def:absgal-galsep-iso-perfect
theorem restrictSeparableClosure_apply (σ : absoluteGaloisGroup K) :
    restrictSeparableClosure K σ =
      AlgEquiv.restrictNormalHom (K₁ := AlgebraicClosure K)
        (separableClosure K (AlgebraicClosure K)) σ :=
  rfl

/-- For `K` perfect, restriction to the separable closure is bijective. It is injective: `K̄` is
separable over `K`, so every `x ∈ K̄` lies in its separable closure `Kˢᵉᵖ`, where `σ` acts as its
restriction. It is surjective: every automorphism of the normal extension `Kˢᵉᵖ` of `K` extends
to the normal extension `K̄` (`AlgEquiv.restrictNormalHom_surjective`). -/
-- blueprint: def:absgal-galsep-iso-perfect
theorem bijective_restrictSeparableClosure_of_perfectField [PerfectField K] :
    Function.Bijective (restrictSeparableClosure K) := by
  refine ⟨fun σ τ h => AlgEquiv.ext fun x => ?_, fun τ => ?_⟩
  · have hx : x ∈ separableClosure K (AlgebraicClosure K) :=
      mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable K x)
    rw [restrictSeparableClosure_apply, restrictSeparableClosure_apply] at h
    rw [← AlgEquiv.restrictNormalHom_apply _ σ ⟨x, hx⟩,
      ← AlgEquiv.restrictNormalHom_apply _ τ ⟨x, hx⟩, h]
  · obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K) τ
    exact ⟨σ, (restrictSeparableClosure_apply K σ).trans hσ⟩

/-- Restriction to the separable closure is bijective, for every field `K`: `K̄` is purely
inseparable over `Kˢᵉᵖ`, so an automorphism of `K̄` is determined by its restriction to `Kˢᵉᵖ`
(`IsPurelyInseparable.injective_comp_algebraMap`), and every automorphism of `Kˢᵉᵖ` extends to
the normal extension `K̄` of `K` (`AlgEquiv.restrictNormalHom_surjective`). -/
-- blueprint: def:absgal-galsep-iso-general
theorem bijective_restrictSeparableClosure :
    Function.Bijective (restrictSeparableClosure K) := by
  have key (σ τ : Gal(AlgebraicClosure K/K))
      (h : AlgEquiv.restrictNormalHom (separableClosure K (AlgebraicClosure K)) σ =
        AlgEquiv.restrictNormalHom (separableClosure K (AlgebraicClosure K)) τ) : σ = τ := by
    have hστ : (σ : AlgebraicClosure K →+* AlgebraicClosure K) = τ := by
      refine IsPurelyInseparable.injective_comp_algebraMap
        (separableClosure K (AlgebraicClosure K)) (AlgebraicClosure K) (AlgebraicClosure K) ?_
      ext x
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe,
        IntermediateField.algebraMap_apply, ← AlgEquiv.restrictNormalHom_apply _ σ x,
        ← AlgEquiv.restrictNormalHom_apply _ τ x, h]
    exact AlgEquiv.ext fun x => RingHom.congr_fun hστ x
  refine ⟨fun σ τ h => key σ τ ((restrictSeparableClosure_apply K σ).symm.trans
    (h.trans (restrictSeparableClosure_apply K τ))), fun τ => ?_⟩
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K) τ
  exact ⟨σ, (restrictSeparableClosure_apply K σ).trans hσ⟩

/-- Restriction to the separable closure is open, for every field `K`: its inverse is continuous.
For `x ∈ K̄`, some power `y = x ^ q ^ n` lies in `Kˢᵉᵖ` (`q` the exponential characteristic), `K̄`
being purely inseparable over `Kˢᵉᵖ`; the Frobenius `x ↦ x ^ q ^ n` of `K̄` being injective, an
automorphism of `K̄` fixes `x` if and only if its restriction fixes `y`. So the elements of
`Gal(Kˢᵉᵖ/K)` whose preimage fixes `x` form the stabiliser of `y`, which is open, and the inverse
of restriction is continuous by the Krull-topology criterion
`AlgEquiv.continuous_of_isOpen_setOf_apply_eq`. -/
-- blueprint: def:absgal-galsep-iso-general
theorem isOpenMap_restrictSeparableClosure :
    IsOpenMap (restrictSeparableClosure K) := by
  let e := MulEquiv.ofBijective (restrictSeparableClosure K) (bijective_restrictSeparableClosure K)
  let g : Gal(SeparableClosure K/K) →* Gal(AlgebraicClosure K/K) := e.symm.toMonoidHom
  have hg (τ : Gal(SeparableClosure K/K)) :
      AlgEquiv.restrictNormalHom (separableClosure K (AlgebraicClosure K)) (g τ) = τ :=
    (restrictSeparableClosure_apply K (g τ)).symm.trans (e.apply_symm_apply τ)
  have hcont : Continuous g := by
    refine AlgEquiv.continuous_of_isOpen_setOf_apply_eq g fun x => ?_
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure K (AlgebraicClosure K))
      (ringExpChar (AlgebraicClosure K)) x
    suffices hx : {τ | g τ x = x} = (MulAction.stabilizer Gal(SeparableClosure K/K) y : Set _) by
      rw [hx]
      exact stabilizer_isOpen_of_isIntegral y
    ext τ
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def,
      ← (iterateFrobenius_inj (AlgebraicClosure K) (ringExpChar (AlgebraicClosure K)) n).eq_iff,
      iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← hy,
      IntermediateField.algebraMap_apply,
      ← AlgEquiv.restrictNormalHom_apply (separableClosure K (AlgebraicClosure K)), hg,
      SetLike.coe_eq_coe]
  exact IsOpenMap.of_inverse hcont (fun τ => e.apply_symm_apply τ) (fun σ => e.symm_apply_apply σ)

end absoluteGaloisGroup

/-- **The absolute Galois group of a perfect field is the Galois group of its separable
closure**: for `K` perfect, restriction to `Kˢᵉᵖ` is an isomorphism of topological groups
`Aut(K̄/K) ≃ₜ* Gal(Kˢᵉᵖ/K)`. It is bijective
(`Field.absoluteGaloisGroup.bijective_restrictSeparableClosure_of_perfectField`), continuous, and a
continuous bijection from the compact group `Aut(K̄/K)` onto the Hausdorff group `Gal(Kˢᵉᵖ/K)` is
a homeomorphism. -/
-- blueprint: def:absgal-galsep-iso-perfect
noncomputable def absoluteGaloisGroupEquivGalSep [PerfectField K] :
    absoluteGaloisGroup K ≃ₜ* Gal(SeparableClosure K/K) :=
  let e := MulEquiv.ofBijective (absoluteGaloisGroup.restrictSeparableClosure K)
    (absoluteGaloisGroup.bijective_restrictSeparableClosure_of_perfectField K)
  have he : Continuous e := (absoluteGaloisGroup.restrictSeparableClosure K).continuous
  -- `Aut(K̄/K)` is compact, `K̄ / K` being Galois for `K` perfect
  have : CompactSpace (absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure K/K))
  { e with
    continuous_toFun := he
    continuous_invFun := he.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) }

/-- `Field.absoluteGaloisGroupEquivGalSep` is restriction to the separable closure. -/
-- blueprint: def:absgal-galsep-iso-perfect
theorem absoluteGaloisGroupEquivGalSep_apply [PerfectField K] (σ : absoluteGaloisGroup K) :
    absoluteGaloisGroupEquivGalSep K σ = absoluteGaloisGroup.restrictSeparableClosure K σ :=
  rfl

/-- **The absolute Galois group is the Galois group of the separable closure**, for every field
`K`: restriction to `Kˢᵉᵖ` is an isomorphism of topological groups `Aut(K̄/K) ≃ₜ* Gal(Kˢᵉᵖ/K)`,
being a continuous open bijection
(`Field.absoluteGaloisGroup.bijective_restrictSeparableClosure`,
`Field.absoluteGaloisGroup.isOpenMap_restrictSeparableClosure`). -/
-- blueprint: def:absgal-galsep-iso-general
noncomputable def absoluteGaloisGroupEquivGalSepGeneral :
    absoluteGaloisGroup K ≃ₜ* Gal(SeparableClosure K/K) :=
  let e := MulEquiv.ofBijective (absoluteGaloisGroup.restrictSeparableClosure K)
    (absoluteGaloisGroup.bijective_restrictSeparableClosure K)
  let h := e.toEquiv.toHomeomorphOfContinuousOpen
    (absoluteGaloisGroup.restrictSeparableClosure K).continuous
    (absoluteGaloisGroup.isOpenMap_restrictSeparableClosure K)
  { e with
    continuous_toFun := h.continuous
    continuous_invFun := h.symm.continuous }

/-- `Field.absoluteGaloisGroupEquivGalSepGeneral` is restriction to the separable closure. -/
-- blueprint: def:absgal-galsep-iso-general
theorem absoluteGaloisGroupEquivGalSepGeneral_apply (σ : absoluteGaloisGroup K) :
    absoluteGaloisGroupEquivGalSepGeneral K σ =
      absoluteGaloisGroup.restrictSeparableClosure K σ :=
  rfl

namespace absoluteGaloisGroup

/-- **The absolute Galois group is compact**, for every field `K`: it is homeomorphic to the
compact group `Gal(Kˢᵉᵖ/K)` (`Field.absoluteGaloisGroupEquivGalSepGeneral`), `Kˢᵉᵖ / K` being
Galois. For `K` perfect, `K̄ / K` is itself Galois, which is how
`Field.absoluteGaloisGroupEquivGalSep` gets the continuity of its inverse. -/
-- blueprint: def:absgal-galsep-iso-general
instance instCompactSpace : CompactSpace (absoluteGaloisGroup K) :=
  (absoluteGaloisGroupEquivGalSepGeneral K).toHomeomorph.symm.compactSpace

end absoluteGaloisGroup

end Field
