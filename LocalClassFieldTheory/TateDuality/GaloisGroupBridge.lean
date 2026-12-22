/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed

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
  the normal extension `K̄` (surjectivity), and the image of the fixing subgroup of a finite
  extension `E ⊆ K̄` of `K` is the fixing subgroup of its separable part, so restriction is open
  (`Field.absoluteGaloisGroupEquivGalSepGeneral`).

This is the group side of the bridge (Stage 6 of blueprint chapter `chap:poitou-tate`) from local
Tate duality over `Rep ℤ G_K` to Mathlib's `continuousCohomology` over `Field.absoluteGaloisGroup`,
the world of `ContinuousCohomology.tateShafarevich`. The file also equips
`Field.absoluteGaloisGroup K` with the instances of a profinite group: it is Hausdorff and totally
disconnected for every `K` (`K̄ / K` is algebraic), and compact for `K` perfect (`K̄ / K` is then
Galois).

For `K` perfect the isomorphism is proved. For a general field the bijectivity and openness of
restriction are open: the `sorry`s of this file are the blueprint-anchored frontier of the node
`def:absgal-galsep-iso-general`.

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

## Implementation notes

Both isomorphisms are restriction itself (`Field.absoluteGaloisGroupEquivGalSep_apply`,
`Field.absoluteGaloisGroupEquivGalSepGeneral_apply`): the data is fixed by construction, and the
statements are the properties of the restriction map. Restriction is Mathlib's restriction to a
normal intermediate field (`Field.absoluteGaloisGroup.restrictSeparableClosure_apply`), and the
proofs read it through that lemma and the API of `AlgEquiv.restrictNormalHom`. For `K` perfect,
the continuity of the inverse comes from the compactness of `Aut(K̄/K)`; for a general field it
comes from the openness of restriction, since the compactness of `Aut(K̄/K)` is then a
consequence of the isomorphism.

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

/-- For `K` perfect, the absolute Galois group is compact: `K̄ / K` is then Galois. -/
-- blueprint: def:absgal-galsep-iso-perfect
instance instCompactSpace [PerfectField K] : CompactSpace (absoluteGaloisGroup K) :=
  inferInstanceAs (CompactSpace Gal(AlgebraicClosure K/K))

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
inseparable over `Kˢᵉᵖ`, so an automorphism of `K̄` fixing `Kˢᵉᵖ` is the identity, and every
automorphism of `Kˢᵉᵖ` extends to the normal extension `K̄` of `K`. -/
-- blueprint: def:absgal-galsep-iso-general
theorem bijective_restrictSeparableClosure :
    Function.Bijective (restrictSeparableClosure K) :=
  sorry

/-- Restriction to the separable closure is open, for every field `K`: the image of the fixing
subgroup of a finite extension `E ⊆ K̄` of `K` is the fixing subgroup of the separable closure
`E ∩ Kˢᵉᵖ` of `K` in `E`, which is open, an automorphism of `K̄` fixing `E ∩ Kˢᵉᵖ` fixing the
purely inseparable extension `E` of it. -/
-- blueprint: def:absgal-galsep-iso-general
theorem isOpenMap_restrictSeparableClosure :
    IsOpenMap (restrictSeparableClosure K) :=
  sorry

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

end Field
