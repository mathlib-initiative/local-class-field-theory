/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.ContCohomologyBridge
public import LocalClassFieldTheory.TateDuality.EulerPoincareWild
public import LocalClassFieldTheory.TateDuality.GaloisGroupBridge
public import LocalClassFieldTheory.TateDuality.GroupTransport
public import LocalClassFieldTheory.TateDuality.Perfectness
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha

/-!
# Local Tate duality over the absolute Galois group, in continuous cohomology

Local Tate duality (Neukirch–Schmidt–Wingberg VII 7.2.6, `LocalField.localTateDuality`) and the
local Euler–Poincaré formula (VII 7.3.1, `LocalField.localEulerPoincare`) are proved in this
development over `Rep ℤ G_K`, `G_K = Gal(Kˢᵉᵖ/K)`, with CFT_clean's `ℤ`-graded profinite Tate
cohomology. Mathlib's Tate–Shafarevich group `ContinuousCohomology.tateShafarevich`, with which
global Poitou–Tate duality (NSW VIII §6) is stated, lives over another trio: the absolute Galois
group `Field.absoluteGaloisGroup K = Aut(K̄/K)`, topological representations `TopRep ℤ _`, and
Mathlib's `ℕ`-graded `continuousCohomology`. This file restates both theorems there, for every
nonarchimedean local field `K`, of characteristic `0` or `p`:

* the **Cartier dual** of a topological `Aut(K̄/K)`-module `A` is `A' = Hom(A, K̄ˣ)`
  (`LocalField.cartierDualSha`, with `K̄ˣ` the module `Field.absoluteGaloisGroup.unitsRep K`),
  with the discrete topology;
* the **local Tate pairing** `Hⁱ_cont(K, A') × H²⁻ⁱ_cont(K, A) → ℚ/ℤ`, `0 ≤ i ≤ 2`, is the
  local Tate pairing of `G_K` (`LocalField.localTatePairing`) read through the identifications of
  continuous cohomology with profinite Tate cohomology
  (`LocalField.continuousCohomologyShaIso`, `LocalField.continuousCohomologyCartierDualShaIso`):
  `LocalField.localTatePairingSha`;
* it is **perfect** (`LocalField.localTatePairingSha_perfect`), as the local Tate pairing of `G_K`
  is (`LocalField.localTatePairing_perfect`), and its adjoint is a topological isomorphism
  `Hⁱ_cont(K, A') ≅ H²⁻ⁱ_cont(K, A)^∨` onto the Pontryagin dual
  (`LocalField.localTateDualitySha`, `LocalField.localTateDualitySha_apply`);
* the **Euler–Poincaré characteristic** `#H⁰_cont · #H²_cont / #H¹_cont` of `A` is `‖#A‖_K`
  (`LocalField.localEulerPoincare_sha`);
* for a field `F`, a family `f` of nonarchimedean local fields over `F` (the completions of a
  global field `F` at its finite places) and a finite discrete `Aut(F̄/F)`-module `A`, the local
  Tate pairing of the restriction of `A` to each `Aut(f v‾/f v)` is perfect
  (`LocalField.localTatePairingSha_res_perfect`): these restrictions are the modules whose
  continuous cohomology receives the localisation maps whose kernels define
  `ContinuousCohomology.tateShafarevich f A n`.

The bridge from `Aut(K̄/K)` to `G_K` is restriction to the separable closure, an isomorphism of
topological groups for every field (`Field.absoluteGaloisGroupEquivGalSepGeneral`); a module `A`
over `Aut(K̄/K)` becomes the `G_K`-module `Field.absoluteGaloisGroup.resGalSep K A`, and its
continuous cohomology the profinite Tate cohomology of the latter
(`LocalField.continuousCohomologyShaIso`, assembled from
`ContinuousCohomology.continuousCohomologyTransportDiscreteModel`,
`ContinuousCohomology.tateProfiniteContinuousCohomologyIso` and
`LocalField.tateProfiniteContinuousCohomologyZeroIso`). The Cartier dual of a finite `A` becomes
the Cartier dual of the `G_K`-module (`LocalField.cartierDualShaResIso`): restriction to `G_K`
commutes with the internal hom (`TateCohomology.resHomRepIso`), and postcomposition with the
inclusion `ι : C_K = (Kˢᵉᵖ)ˣ ⊆ K̄ˣ`, a morphism of `G_K`-modules
(`Field.absoluteGaloisGroup.unitsRepResHom`), is an isomorphism `Hom(A, C_K) ≅ Hom(A, K̄ˣ)`
(`Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepResHom`): a homomorphism from the finite `A`
to `K̄ˣ` takes values in the roots of unity, and every root of unity of `K̄` is separable over `K`
(`IsSeparable.of_pow_eq_one`), so lies in `Kˢᵉᵖ`, also for `K` imperfect, where `ι` itself is not
surjective.

This file holds the Stage 6 restatements (blueprint chapter `chap:poitou-tate`), all proved, for
every nonarchimedean local field: the file has no `sorry`. The Cartier dual over `Aut(K̄/K)` is
proved finite, discrete and, moved to `G_K`, the Cartier dual over `G_K`; the restated local Tate
duality is proved (the pairing is perfect, and its adjoint is a topological isomorphism onto the
Pontryagin dual), and so are the restated Euler–Poincaré formula and local Tate duality at the
objects of the Tate–Shafarevich group.

## Main definitions

* `TateCohomology.resHomRepIso f A C`: the restriction of `Hom(A, C)` along a group homomorphism
  `f` is `Hom(A, C)` of the restrictions.
* `ContinuousCohomology.toRepDiscreteModelIso X`: the representation underlying the discrete
  model of `X` is `X`.
* `Field.absoluteGaloisGroup.unitsRep K`: the `Aut(K̄/K)`-module `K̄ˣ`.
* `Field.absoluteGaloisGroup.resGalSep K A`: a topological `Aut(K̄/K)`-module `A`, as a
  `G_K`-module.
* `Field.absoluteGaloisGroup.unitsRepHom K`: the inclusion `(Kˢᵉᵖ)ˣ ⊆ K̄ˣ`.
* `Field.absoluteGaloisGroup.unitsRepResHom K`: the inclusion `C_K = (Kˢᵉᵖ)ˣ ⊆ K̄ˣ`, as a morphism
  of `G_K`-modules.
* `LocalField.cartierDualSha K A`: the Cartier dual `Hom(A, K̄ˣ)`.
* `LocalField.continuousCohomologyShaIso K A hA n`: `Hⁿ_cont(K, A) ≅ Ĥⁿ(G_K, A)`.
* `LocalField.cartierDualShaResIso K A`: the Cartier dual of `A`, as a `G_K`-module, is the
  Cartier dual of the `G_K`-module `A`.
* `LocalField.continuousCohomologyCartierDualShaIso K A hA n`: `Hⁿ_cont(K, A') ≅ Ĥⁿ(G_K, A')`.
* `LocalField.localTatePairingSha K A hA i hi`: the local Tate pairing in continuous cohomology.
* `LocalField.localTateDualitySha K A hA i hi`: the topological isomorphism
  `Hⁱ_cont(K, A') ≅ H²⁻ⁱ_cont(K, A)^∨`.

## Main statements

* `AddMonoidHom.bijective_compl₂_comp`, `AddMonoidHom.bijective_flip_compl₂_comp`: reading both
  arguments of a pairing through bijections keeps its adjoints bijective.
* `TateCohomology.isDiscrete_homRep_of_finite`: over any group with separately continuous
  multiplication, the internal hom of a finite discrete module into a discrete module is discrete.
* `IsSeparable.of_pow_eq_one`: every root of unity is separable.
* `Field.absoluteGaloisGroup.isDiscrete_unitsRep`: `K̄ˣ` is a discrete `Aut(K̄/K)`-module.
* `Field.absoluteGaloisGroup.exists_unitsRepHom_apply_eq`: every root of unity of `K̄` lies in
  `Kˢᵉᵖ`.
* `Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepResHom`: for a finite `G_K`-module `A`,
  postcomposition with the inclusion `C_K ⊆ K̄ˣ` is an isomorphism `Hom(A, C_K) ≅ Hom(A, K̄ˣ)`.
* `LocalField.finite_cartierDualSha`, `LocalField.isDiscrete_cartierDualSha`: the Cartier dual of
  a finite (discrete) module is finite (discrete).
* `LocalField.finite_continuousCohomology`: the continuous cohomology of a finite discrete module
  whose order is nonzero in `K` is finite.
* `LocalField.localTatePairingSha_perfect`: local Tate duality in continuous cohomology.
* `LocalField.localTateDualitySha_apply`: `LocalField.localTateDualitySha` is the adjoint of the
  local Tate pairing.
* `LocalField.localEulerPoincare_sha`: the local Euler–Poincaré formula in continuous cohomology.
* `LocalField.localTatePairingSha_res_perfect`: local Tate duality at the restrictions of a module
  over a field to its local fields, the objects of `ContinuousCohomology.tateShafarevich`.

## Implementation notes

The degrees are those of `continuousCohomology`, `ℕ`: the pairing is stated for `0 ≤ i ≤ 2`,
where both `i` and `2 - i` are degrees of continuous cohomology. In the other degrees of the
`ℤ`-graded `LocalField.localTateDuality` one side is a Tate group of negative degree, which has
no counterpart in `continuousCohomology`, and both groups vanish (`cd(G_K) ≤ 2`,
`LocalField.isZero_tateProfinite_of_three_le`, and the vanishing in negative degrees). Degree `0`
is ordinary `H⁰`, the invariants, as in Neukirch–Schmidt–Wingberg's statement: for a finite
module the degree-zero Tate group is the invariants (`LocalField.tateProfiniteZeroIso`).

The topologies are those of `continuousCohomology`: `LocalField.localTateDualitySha` is a
homeomorphism for the subquotient topologies of the continuous cochains, which are discrete
(`ContinuousCohomology.discreteTopology_continuousCohomology`), and its target is the Pontryagin
dual for that topology.

A finite discrete Galois module is a topological module `A` with `[Finite A]`,
`[DiscreteTopology A]` and open stabilisers (`ContinuousCohomology.IsDiscrete (TopRep.toRep A)`).
The order hypothesis `[NeZero (Nat.card A : K)]` is the one of `LocalField.localTateDuality`; the
pairing itself is defined without it.

The Cartier dual of a finite discrete module is discrete for every field `K`
(`LocalField.isDiscrete_cartierDualSha`). CFT_clean's `TateCohomology.isDiscrete_homRep` asks for
a profinite group; the discreteness of the internal hom is proved here for a finite module over
any group with separately continuous multiplication (`TateCohomology.isDiscrete_homRep_of_finite`),
so it does not need the compactness of `Aut(K̄/K)` (`Field.absoluteGaloisGroup.instCompactSpace`,
a consequence of the isomorphism `Field.absoluteGaloisGroupEquivGalSepGeneral`). The carrier of
Mathlib's `Rep.ofAlgebraAutOnUnits` is `Additive K̄ˣ` only after unfolding:
`Field.absoluteGaloisGroup.isDiscrete_unitsRep` reads it through the equation lemmas of
`Rep.ofAlgebraAutOnUnits` and `Rep.ofMulDistribMulAction`.

The modules are moved to `G_K` along `Field.absoluteGaloisGroupEquivGalSepGeneral`, restriction
to the separable closure, an isomorphism of topological groups for every field (for `K` perfect it
is the map of `Field.absoluteGaloisGroupEquivGalSep`); so the statements hold for every
nonarchimedean local field, with no perfectness hypothesis. The comparison of Cartier duals
(`LocalField.cartierDualShaResIso`) is the one place where a hypothesis on the module enters: `A`
finite. For `K` imperfect, `K̄ˣ` and `C_K = (Kˢᵉᵖ)ˣ` differ (`K̄ˣ` is `p`-divisible, `C_K` is not),
and so do `Hom(A, K̄ˣ)` and `Hom(A, C_K)` for `A = ℤ`; for `A` finite only the roots of unity
matter, and those of `K̄` lie in `Kˢᵉᵖ`. Every consumer of the comparison has `A` finite. The
definitions take their instance arguments as binders of the definition itself rather than as
section variables, as `LocalField.localTatePairing` and `LocalField.localTateDuality` do: a
definition takes only the section variables its type or body mentions, and the type of
`LocalField.localTateDualitySha` mentions none of the local-field instances. The theorems take
them as section variables.

The modules are in `Type`, as are the `G_K`-modules of `LocalField.localTateDuality`: CFT_clean's
profinite Tate cohomology `ContinuousCohomology.tateProfinite` takes modules in the universe of
their coefficients `ℤ`. So the bridges are stated for `A : TopRep.{0} ℤ _`, and so is everything
built on them; `LocalField.finite_continuousCohomology`, `LocalField.localTateDualitySha` and
`LocalField.localEulerPoincare_sha`, whose types do not mention the bridges, write the universe.
Mathlib's `ContinuousCohomology.tateShafarevich` takes modules in every universe.

This file formalises the Stage 6 nodes `def:contcoh-sha-bridge`, `def:cartier-dual-sha`,
`def:local-tate-pairing-sha`, `thm:local-tate-duality-sha`, `thm:local-euler-poincare-sha` and
`cor:local-duality-sha-objects` of blueprint chapter `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §2–§3, and
  Chapter VIII, §6
* J. S. Milne, *Arithmetic Duality Theorems*, Chapter I, §2

## Tags

local Tate duality, Euler–Poincaré characteristic, absolute Galois group, continuous cohomology,
Tate–Shafarevich group, Poitou–Tate duality
-/

@[expose] public section

open CategoryTheory ContinuousCohomology

/-! ### Pairings composed with bijections -/

namespace AddMonoidHom

variable {M N P Q R : Type*} [AddZeroClass M] [AddZeroClass N] [AddZeroClass P] [AddZeroClass Q]
  [AddCommMonoid R]

/-- **Bijections of both arguments keep the first adjoint of a pairing bijective**: if
`B : N →+ P →+ R` is bijective, so is `(B.comp f).compl₂ g`, `m ↦ (q ↦ B (f m) (g q))`, for
bijective `f : M →+ N` and `g : Q →+ P`. It is `f`, then `B`, then `φ ↦ φ ∘ g`, whose inverse
is `ψ ↦ ψ ∘ g⁻¹`. -/
-- blueprint: thm:local-tate-duality-sha
theorem bijective_compl₂_comp {B : N →+ P →+ R} {f : M →+ N} {g : Q →+ P}
    (hB : Function.Bijective B) (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective ((B.comp f).compl₂ g) :=
  (AddEquiv.ofBijective g hg).symm.addMonoidHomCongrLeftEquiv.bijective.comp (hB.comp hf)

/-- **Bijections of both arguments keep the second adjoint of a pairing bijective**: if
`B.flip : P →+ N →+ R` is bijective, so is the flip of `(B.comp f).compl₂ g`,
`q ↦ (m ↦ B (f m) (g q))`, for bijective `f : M →+ N` and `g : Q →+ P`. It is `g`, then
`B.flip`, then `φ ↦ φ ∘ f`, whose inverse is `ψ ↦ ψ ∘ f⁻¹`. -/
-- blueprint: thm:local-tate-duality-sha
theorem bijective_flip_compl₂_comp {B : N →+ P →+ R} {f : M →+ N} {g : Q →+ P}
    (hB : Function.Bijective B.flip) (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective ((B.comp f).compl₂ g).flip :=
  (AddEquiv.ofBijective f hf).symm.addMonoidHomCongrLeftEquiv.bijective.comp (hB.comp hg)

end AddMonoidHom

/-! ### The internal hom: discreteness and restriction -/

namespace TateCohomology

section HomRep

variable {G : Type} [Group G]

/-- **The internal hom of a finite discrete module into a discrete module is discrete**, over any
group `G` with a topology in which multiplication is continuous in each argument
(`SeparatelyContinuousMul`; a topological group, for instance): the stabiliser of `φ : A → C`
contains the elements of `G` fixing each of the finitely many `a ∈ A` and `φ(a) ∈ C`, an open
neighbourhood `T` of `1`, so it contains the open neighbourhood `sT` of each of its elements `s`.
CFT_clean's `TateCohomology.isDiscrete_homRep` proves this for a profinite `G` and a finitely
generated `A`. -/
-- blueprint: def:cartier-dual-sha
theorem isDiscrete_homRep_of_finite [TopologicalSpace G] [SeparatelyContinuousMul G]
    (A C : Rep ℤ G) [Finite A] (hA : IsDiscrete A) (hC : IsDiscrete C) :
    IsDiscrete (homRep A C) := by
  refine (isDiscrete_iff _).2 fun φ => ?_
  -- `T`: the elements fixing every `a ∈ A` and every `φ(a) ∈ C`, an open neighbourhood of `1`
  set T : Set G := ⋂ a : A, {g | A.ρ g a = a} ∩
    {g | C.ρ g (homRepApply A C φ a) = homRepApply A C φ a}
  have hTo : IsOpen T := isOpen_iInter_of_finite fun a =>
    ((isDiscrete_iff A).1 hA a).inter ((isDiscrete_iff C).1 hC _)
  have hT1 : (1 : G) ∈ T := Set.mem_iInter.2 fun a => by simp
  -- every element of `T` fixes `φ`: it fixes `A` pointwise, so its inverse does too
  have hTφ (g : G) (hg : g ∈ T) : (homRep A C).ρ g φ = φ := by
    refine homRep_ext A C fun a => ?_
    have hinv : A.ρ g⁻¹ a = a := by
      rw [Representation.inv_apply_eq_iff]
      exact ((Set.mem_iInter.1 hg a).1).symm
    rw [homRepApply_rho, hinv]
    exact (Set.mem_iInter.1 hg a).2
  -- so the stabiliser of `φ` contains the neighbourhood `sT` of each of its elements `s`
  rw [isOpen_iff_mem_nhds]
  intro s hs
  refine Filter.mem_of_superset
    (((Homeomorph.mulLeft s).isOpen_image.2 hTo).mem_nhds ⟨1, hT1, mul_one s⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [Set.mem_ofPred_eq] at hs ⊢
  rw [Homeomorph.coe_mulLeft, map_mul, mul_apply_eq_comp, hTφ t ht, hs]

/-- Postcomposition with `g : C ⟶ C'` (`(Rep.ihom A).map g`) sends `φ : A → C` to `g ∘ φ`. -/
-- blueprint: def:cartier-dual-sha
theorem homRepApply_ihom_map_hom (A : Rep ℤ G) {C C' : Rep ℤ G} (g : C ⟶ C') (φ : homRep A C)
    (a : A) : homRepApply A C' (((Rep.ihom A).map g).hom φ) a = g.hom (homRepApply A C φ a) :=
  rfl

variable {H : Type} [Group H]

/-- The action of `h ∈ H` on `Hom(A|_H, C|_H)`, for a group homomorphism `f : H →* G`, is that of
`f h` on `Hom(A, C)`: both send `φ` to `a ↦ f(h) φ(f(h)⁻¹ a)`, as `f(h⁻¹) = f(h)⁻¹`. -/
-- blueprint: def:cartier-dual-sha
theorem homRep_res_ρ_apply (f : H →* G) (A C : Rep ℤ G) (h : H) (φ : homRep A C) :
    (homRep (Rep.res f A) (Rep.res f C)).ρ h φ = (homRep A C).ρ (f h) φ :=
  homRep_ext _ _ fun a => (homRepApply_rho (Rep.res f A) (Rep.res f C) h φ a).trans <|
    (congrArg (fun b => C.ρ (f h) (homRepApply A C φ (A.ρ b a))) (map_inv f h)).trans
      (homRepApply_rho A C (f h) φ a).symm

/-- **Restriction commutes with the internal hom**: for a group homomorphism `f : H →* G` and
`G`-modules `A`, `C`, the restriction of `Hom(A, C)` to `H` is `Hom(A|_H, C|_H)`. Both are the
`ℤ`-linear maps `A → C`, with the same action (`TateCohomology.homRep_res_ρ_apply`); the
isomorphism is the identity (`TateCohomology.resHomRepIso_hom_hom_apply`). -/
-- blueprint: def:cartier-dual-sha
noncomputable def resHomRepIso (f : H →* G) (A C : Rep ℤ G) :
    Rep.res f (homRep A C) ≅ homRep (Rep.res f A) (Rep.res f C) where
  hom := ConcreteCategory.ofHom (C := Rep ℤ H) ⟨LinearMap.id, fun h => LinearMap.ext fun φ =>
    (homRep_res_ρ_apply f A C h φ).symm⟩
  inv := ConcreteCategory.ofHom (C := Rep ℤ H) ⟨LinearMap.id, fun h => LinearMap.ext fun φ =>
    homRep_res_ρ_apply f A C h φ⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `TateCohomology.resHomRepIso` is the identity on elements. -/
-- blueprint: def:cartier-dual-sha
theorem resHomRepIso_hom_hom_apply (f : H →* G) (A C : Rep ℤ G) (φ : Rep.res f (homRep A C)) :
    (resHomRepIso f A C).hom.hom φ = φ :=
  rfl

end HomRep

end TateCohomology

namespace ContinuousCohomology

section DiscreteModel

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] {G : Type u}
  [Monoid G]

/-- The representation underlying the discrete model of a representation `X` is `X`: the identity
of `X` (`ContinuousCohomology.toRepDiscreteModelIso_hom_hom_apply`), `G` acting on the discrete
model as on `X` (`ContinuousCohomology.discreteModel_ρ_apply`). -/
-- blueprint: def:cartier-dual-sha
noncomputable def toRepDiscreteModelIso (X : Rep k G) : TopRep.toRep (discreteModel X) ≅ X where
  hom := ConcreteCategory.ofHom (C := Rep k G) ⟨LinearMap.id, fun g => LinearMap.ext fun x =>
    discreteModel_ρ_apply X g x⟩
  inv := ConcreteCategory.ofHom (C := Rep k G) ⟨LinearMap.id, fun g => LinearMap.ext fun x =>
    (discreteModel_ρ_apply X g x).symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `ContinuousCohomology.toRepDiscreteModelIso` is the identity on elements. -/
-- blueprint: def:cartier-dual-sha
theorem toRepDiscreteModelIso_hom_hom_apply (X : Rep k G) (x : TopRep.toRep (discreteModel X)) :
    (toRepDiscreteModelIso X).hom.hom x = x :=
  rfl

end DiscreteModel

end ContinuousCohomology

/-! ### Roots of unity are separable -/

/-- **Every root of unity is separable**: for a field extension `L / K`, an element `ζ ∈ L` with
`ζ ^ n = 1` for some `n ≠ 0` is separable over `K`. Its order `m` is nonzero in `L`, `ζ` being a
primitive `m`-th root of unity (`IsPrimitiveRoot.neZero'`: in characteristic `p`, a primitive
root of order divisible by `p` would have a smaller order, the Frobenius being injective), hence
nonzero in `K`. So `X ^ m - 1` is separable over `K` (`Polynomial.X_pow_sub_one_separable_iff`),
and so is its divisor, the minimal polynomial of its root `ζ`. In particular every root of unity
of `K̄` lies in `Kˢᵉᵖ`, also for `K` imperfect. -/
-- blueprint: def:cartier-dual-sha
theorem IsSeparable.of_pow_eq_one (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    {ζ : L} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) : IsSeparable K ζ := by
  have : NeZero (orderOf ζ) :=
    ⟨(isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩).orderOf_pos.ne'⟩
  -- the order of `ζ` is nonzero in `L`, hence in `K`
  have hL : (orderOf ζ : L) ≠ 0 := (IsPrimitiveRoot.orderOf ζ).neZero'.out
  have hK : (orderOf ζ : K) ≠ 0 := fun h0 =>
    hL (by rw [← map_natCast (algebraMap K L), h0, map_zero])
  rw [IsSeparable]
  exact (Polynomial.X_pow_sub_one_separable_iff.2 hK).of_dvd (minpoly.dvd K ζ (by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, pow_orderOf_eq_one, sub_self]))

namespace Field.absoluteGaloisGroup

variable (K : Type) [Field K]

/-- `K̄ˣ`, written additively, as a `ℤ`-linear representation of the absolute Galois group
`Aut(K̄/K)` (Mathlib's `Rep.ofAlgebraAutOnUnits`). -/
-- blueprint: def:cartier-dual-sha
noncomputable abbrev unitsRep : Rep ℤ (absoluteGaloisGroup K) :=
  Rep.ofAlgebraAutOnUnits K (AlgebraicClosure K)

/-- A topological representation `A` of `Aut(K̄/K)` as a representation of
`G_K = Gal(Kˢᵉᵖ/K)`: the module `A` on which `σ ∈ G_K` acts as its preimage under restriction
`Aut(K̄/K) ≃ₜ* G_K` (`Field.absoluteGaloisGroupEquivGalSepGeneral`, an isomorphism for every
field). -/
-- blueprint: def:contcoh-sha-bridge
noncomputable abbrev resGalSep (A : TopRep ℤ (absoluteGaloisGroup K)) :
    Rep ℤ Gal(SeparableClosure K/K) :=
  Rep.res (absoluteGaloisGroupEquivGalSepGeneral K).symm.toMulEquiv.toMonoidHom (TopRep.toRep A)

/-! ### The module `K̄ˣ` -/

/-- `K̄ˣ` is a discrete `Aut(K̄/K)`-module: the stabiliser of `u ∈ K̄ˣ` is the stabiliser of the
element `u` of `K̄`, open in the Krull topology as `K̄ / K` is algebraic
(`stabilizer_isOpen_of_isIntegral`). The carrier of `Rep.ofAlgebraAutOnUnits` is read as
`Additive K̄ˣ` through the equation lemmas of `Rep.ofAlgebraAutOnUnits` and
`Rep.ofMulDistribMulAction`. -/
-- blueprint: def:cartier-dual-sha
theorem isDiscrete_unitsRep : IsDiscrete (unitsRep K) := by
  have h : IsDiscrete (Rep.ofAlgebraAutOnUnits K (AlgebraicClosure K)) := by
    rw [Rep.ofAlgebraAutOnUnits, Rep.ofMulDistribMulAction, isDiscrete_iff]
    intro a
    obtain ⟨u, rfl⟩ : ∃ u : (AlgebraicClosure K)ˣ, Additive.ofMul u = a :=
      ⟨Additive.toMul (α := (AlgebraicClosure K)ˣ) a, ofMul_toMul (α := (AlgebraicClosure K)ˣ) a⟩
    have hset : {g : Gal(AlgebraicClosure K/K) |
        (Rep.of (Representation.ofMulDistribMulAction Gal(AlgebraicClosure K/K)
          (AlgebraicClosure K)ˣ)).ρ g (Additive.ofMul (α := (AlgebraicClosure K)ˣ) u) =
            Additive.ofMul u} =
        MulAction.stabilizer Gal(AlgebraicClosure K/K) (u : AlgebraicClosure K) := by
      ext g
      rw [Set.mem_ofPred_eq, Rep.of_ρ, Representation.ofMulDistribMulAction_apply_apply,
        toMul_ofMul, Additive.ofMul.injective.eq_iff, ← Units.val_inj, AlgEquiv.smul_units_def,
        Units.coe_map, MonoidHom.coe_ofClass, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
        AlgEquiv.smul_def]
    rw [hset]
    exact stabilizer_isOpen_of_isIntegral _
  exact h

/-! ### The inclusion `(Kˢᵉᵖ)ˣ ⊆ K̄ˣ` -/

/-- `σ ∈ G_K` is the restriction to `Kˢᵉᵖ` of its preimage under
`Field.absoluteGaloisGroupEquivGalSepGeneral`, which is restriction
(`Field.absoluteGaloisGroupEquivGalSepGeneral_apply`,
`Field.absoluteGaloisGroup.restrictSeparableClosure_apply`). -/
-- blueprint: def:cartier-dual-sha
theorem restrictNormalHom_absoluteGaloisGroupEquivGalSepGeneral_symm_apply
    (σ : Gal(SeparableClosure K/K)) :
    AlgEquiv.restrictNormalHom (separableClosure K (AlgebraicClosure K))
      ((absoluteGaloisGroupEquivGalSepGeneral K).symm σ) = σ := by
  rw [← restrictSeparableClosure_apply, ← absoluteGaloisGroupEquivGalSepGeneral_apply,
    ContinuousMulEquiv.apply_symm_apply]

/-- The inclusion `ι : C_K = (Kˢᵉᵖ)ˣ → K̄ˣ`, as a homomorphism of the underlying groups of
`SeparableClosure.unitsRep K` and `Field.absoluteGaloisGroup.unitsRep K`
(`Field.absoluteGaloisGroup.coe_unitsRepHom_apply`). It is injective
(`Field.absoluteGaloisGroup.unitsRepHom_injective`) and its image contains the torsion of `K̄ˣ`
(`Field.absoluteGaloisGroup.exists_unitsRepHom_apply_eq`); it is surjective only for `K` perfect,
where `Kˢᵉᵖ = K̄`. -/
-- blueprint: def:cartier-dual-sha
noncomputable def unitsRepHom : SeparableClosure.unitsRep K →+ unitsRep K :=
  (MonoidHom.toAdditive
      (Units.map (algebraMap (SeparableClosure K) (AlgebraicClosure K)).toMonoidHom) :
    Additive (SeparableClosure K)ˣ →+ Additive (AlgebraicClosure K)ˣ)

/-- `Field.absoluteGaloisGroup.unitsRepHom` is the map of units of the inclusion `Kˢᵉᵖ ⊆ K̄`. -/
-- blueprint: def:cartier-dual-sha
theorem toMul_unitsRepHom_apply (y : SeparableClosure.unitsRep K) :
    (Additive.toMul (unitsRepHom K y) : (AlgebraicClosure K)ˣ) =
      Units.map (algebraMap (SeparableClosure K) (AlgebraicClosure K)).toMonoidHom
        (Additive.toMul y : (SeparableClosure K)ˣ) :=
  rfl

/-- `Field.absoluteGaloisGroup.unitsRepHom` is the inclusion `Kˢᵉᵖ ⊆ K̄` on units. -/
-- blueprint: def:cartier-dual-sha
theorem coe_unitsRepHom_apply (y : SeparableClosure.unitsRep K) :
    ((Additive.toMul (unitsRepHom K y) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) =
      algebraMap (SeparableClosure K) (AlgebraicClosure K)
        (Additive.toMul y : (SeparableClosure K)ˣ) :=
  rfl

/-- The inclusion `(Kˢᵉᵖ)ˣ ⊆ K̄ˣ` is injective, as `Kˢᵉᵖ ⊆ K̄` is. -/
-- blueprint: def:cartier-dual-sha
theorem unitsRepHom_injective : Function.Injective (unitsRepHom K) := fun y y' h =>
  Additive.toMul.injective (α := (SeparableClosure K)ˣ) <| Units.ext <|
    (algebraMap (SeparableClosure K) (AlgebraicClosure K)).injective <|
      (coe_unitsRepHom_apply K y).symm.trans <|
        (congrArg (fun z : unitsRep K =>
          ((Additive.toMul z : (AlgebraicClosure K)ˣ) : AlgebraicClosure K)) h).trans
          (coe_unitsRepHom_apply K y')

/-- **The inclusion `C_K ⊆ K̄ˣ` is equivariant along restriction**: for `τ ∈ Aut(K̄/K)`,
`ι(τ|_{Kˢᵉᵖ}(y)) = τ(ι(y))` (`AlgEquiv.restrictNormalHom_apply`). -/
-- blueprint: def:cartier-dual-sha
theorem unitsRepHom_ρ_restrictNormalHom (τ : Gal(AlgebraicClosure K/K))
    (y : SeparableClosure.unitsRep K) :
    unitsRepHom K ((SeparableClosure.unitsRep K).ρ
        (AlgEquiv.restrictNormalHom (separableClosure K (AlgebraicClosure K)) τ) y) =
      (Rep.ofAlgebraAutOnUnits K (AlgebraicClosure K)).ρ τ (unitsRepHom K y) := by
  refine (Additive.toMul (α := (AlgebraicClosure K)ˣ)).apply_eq_iff_eq.1 (Units.ext ?_)
  rw [coe_unitsRepHom_apply]
  exact (AlgEquiv.restrictNormalHom_apply _ τ _).trans
    (congrArg τ (coe_unitsRepHom_apply K y).symm)

/-- **Every root of unity of `K̄` lies in `Kˢᵉᵖ`**, for every field `K`: an element `x` of `K̄ˣ`
with `n • x = 0` for some `n ≠ 0` is in the image of the inclusion `ι : (Kˢᵉᵖ)ˣ ⊆ K̄ˣ`, a root of
unity being separable over `K` (`IsSeparable.of_pow_eq_one`). -/
-- blueprint: def:cartier-dual-sha
theorem exists_unitsRepHom_apply_eq {n : ℕ} (hn : n ≠ 0) {x : unitsRep K} (hx : n • x = 0) :
    ∃ y : SeparableClosure.unitsRep K, unitsRepHom K y = x := by
  -- the underlying group of `K̄ˣ`
  let u : unitsRep K ≃+ Additive (AlgebraicClosure K)ˣ := AddEquiv.refl _
  -- `x` is an `n`-th root of unity, so it is separable over `K`
  have hx' : ((Additive.toMul (u x) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul, hx, map_zero, toMul_zero,
      Units.val_one]
  have hmem := mem_separableClosure_iff.2 (IsSeparable.of_pow_eq_one K hn hx')
  -- so it is the image of the unit `x` of `Kˢᵉᵖ`
  exact ⟨Additive.ofMul (Units.mk0 (⟨_, hmem⟩ : SeparableClosure K) fun h0 =>
    (Additive.toMul (u x)).ne_zero (congrArg Subtype.val h0)),
    u.injective (Additive.toMul.injective (Units.ext ((coe_unitsRepHom_apply K _).trans rfl)))⟩

/-- **The inclusion `ι : C_K ⊆ K̄ˣ` is a morphism of `G_K`-modules**, into `K̄ˣ` on which
`σ ∈ G_K` acts as its preimage in `Aut(K̄/K)`: `ι` is equivariant along restriction
(`Field.absoluteGaloisGroup.unitsRepHom_ρ_restrictNormalHom`), and `σ` is the restriction of its
preimage
(`Field.absoluteGaloisGroup.restrictNormalHom_absoluteGaloisGroupEquivGalSepGeneral_symm_apply`).
It is the inclusion on elements (`Field.absoluteGaloisGroup.unitsRepResHom_hom_apply`).
Postcomposition with it is an isomorphism on the homomorphisms out of a finite module
(`Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepResHom`), for every field `K`; `ι` itself is
an isomorphism only for `K` perfect. -/
-- blueprint: def:cartier-dual-sha
noncomputable def unitsRepResHom :
    SeparableClosure.unitsRep K ⟶
      Rep.res (absoluteGaloisGroupEquivGalSepGeneral K).symm.toMulEquiv.toMonoidHom (unitsRep K) :=
  ConcreteCategory.ofHom (C := Rep ℤ _)
    ⟨(unitsRepHom K).toIntLinearMap, fun σ => LinearMap.ext fun y => by
      have h := unitsRepHom_ρ_restrictNormalHom K
        ((absoluteGaloisGroupEquivGalSepGeneral K).symm σ) y
      rw [restrictNormalHom_absoluteGaloisGroupEquivGalSepGeneral_symm_apply] at h
      exact h⟩

/-- `Field.absoluteGaloisGroup.unitsRepResHom` is the inclusion
`Field.absoluteGaloisGroup.unitsRepHom` on elements. -/
-- blueprint: def:cartier-dual-sha
theorem unitsRepResHom_hom_apply (y : SeparableClosure.unitsRep K) :
    (unitsRepResHom K).hom y = unitsRepHom K y :=
  rfl

/-- **The homomorphisms from a finite module to `K̄ˣ` land in `C_K`**: for every field `K` and
every finite `G_K`-module `A`, postcomposition with the inclusion `ι : C_K ⊆ K̄ˣ`
(`Field.absoluteGaloisGroup.unitsRepResHom`) is an isomorphism `Hom(A, C_K) ≅ Hom(A, K̄ˣ)`. It is
injective as `ι` is (`Field.absoluteGaloisGroup.unitsRepHom_injective`). It is surjective as
`#A • φ(a) = φ(#A • a) = 0` for every homomorphism `φ : A → K̄ˣ` and `a ∈ A`: the values of `φ`
are roots of unity, which lie in `Kˢᵉᵖ` (`Field.absoluteGaloisGroup.exists_unitsRepHom_apply_eq`).
Some hypothesis on `A` is needed for `K` imperfect: for `A = ℤ` the map is `ι` itself, which is not
surjective. -/
-- blueprint: def:cartier-dual-sha
theorem isIso_ihom_map_unitsRepResHom (A : Rep ℤ Gal(SeparableClosure K/K)) [Finite A] :
    IsIso ((Rep.ihom A).map (unitsRepResHom K)) := by
  have hinj : Function.Injective (unitsRepResHom K).hom := fun y y' h =>
    unitsRepHom_injective K (by rwa [unitsRepResHom_hom_apply, unitsRepResHom_hom_apply] at h)
  -- postcomposition with `ι` is injective
  have : Mono ((Rep.ihom A).map (unitsRepResHom K)) :=
    (Rep.mono_iff_injective _).2 fun φ ψ h =>
      LinearMap.ext fun a => hinj (LinearMap.congr_fun h a)
  -- every `φ : A → K̄ˣ` takes values in the image of `ι`, and factors through `ι` as the inverse
  -- of `C_K ≃ range ι` after the corestriction of `φ`
  have : Epi ((Rep.ihom A).map (unitsRepResHom K)) := by
    refine (Rep.epi_iff_surjective _).2 fun (φ : A →ₗ[ℤ] Rep.res
      (absoluteGaloisGroupEquivGalSepGeneral K).symm.toMulEquiv.toMonoidHom (unitsRep K)) => ?_
    let i := (unitsRepResHom K).hom.toLinearMap
    have hmem (a : A) : φ a ∈ LinearMap.range i := by
      obtain ⟨y, hy⟩ := exists_unitsRepHom_apply_eq K (Nat.card_pos.ne' : Nat.card A ≠ 0)
        (x := φ a) (by rw [← map_nsmul, card_nsmul_eq_zero', map_zero])
      exact ⟨y, (unitsRepResHom_hom_apply K y).trans hy⟩
    refine ⟨(LinearEquiv.ofInjective i hinj).symm.toLinearMap ∘ₗ φ.codRestrict _ hmem,
      LinearMap.ext fun a => ?_⟩
    exact LinearEquiv.ofInjective_symm_apply (f := i) (h := hinj) ⟨φ a, hmem a⟩
  exact isIso_of_mono_of_epi _

end Field.absoluteGaloisGroup

namespace LocalField

variable (K : Type) [Field K]

/-! ### Continuous cohomology over `Aut(K̄/K)` is profinite Tate cohomology over `G_K` -/

/-- **Continuous cohomology of the absolute Galois group is profinite Tate cohomology of
`G_K`**: for `K` a nonarchimedean local field and `A` a finite discrete `Aut(K̄/K)`-module,
`Hⁿ_cont(Aut(K̄/K), A) ≅ Ĥⁿ(G_K, A)` in every degree `n`, `A` being moved to `G_K` by
restriction (`Field.absoluteGaloisGroup.resGalSep`). It is the transport along restriction
`Aut(K̄/K) ≃ₜ* G_K` (`ContinuousCohomology.continuousCohomologyTransportDiscreteModel` along
`Field.absoluteGaloisGroupEquivGalSepGeneral`) followed by the comparison of continuous
cohomology with profinite Tate cohomology,
`ContinuousCohomology.tateProfiniteContinuousCohomologyIso` in degrees `n ≥ 1` and
`LocalField.tateProfiniteContinuousCohomologyZeroIso` in degree `0`. -/
-- blueprint: def:contcoh-sha-bridge
noncomputable def continuousCohomologyShaIso [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) :
    (n : ℕ) → ((forgetTopModuleCat ℤ).obj (continuousCohomology n A) ≅
      tateProfinite (Field.absoluteGaloisGroup.resGalSep K A) n)
  | 0 => (forgetTopModuleCat ℤ).mapIso
        (continuousCohomologyTransportDiscreteModel (Field.absoluteGaloisGroupEquivGalSepGeneral K)
          A 0) ≪≫
      (tateProfiniteContinuousCohomologyZeroIso K (Field.absoluteGaloisGroup.resGalSep K A)
        (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm
          hA)).symm
  | n + 1 => (forgetTopModuleCat ℤ).mapIso
        (continuousCohomologyTransportDiscreteModel (Field.absoluteGaloisGroupEquivGalSepGeneral K)
          A (n + 1)) ≪≫
      (tateProfiniteContinuousCohomologyIso (Field.absoluteGaloisGroup.resGalSep K A)
        (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm hA)
        ((n + 1 : ℕ) : ℤ) (by omega)).symm

/-! ### The Cartier dual -/

/-- The **Cartier dual** `A' = Hom(A, K̄ˣ)` of a topological `Aut(K̄/K)`-module `A`, with
`(σφ)(a) = σ φ(σ⁻¹ a)` (CFT_clean's `TateCohomology.homRep` of the underlying module and of
`K̄ˣ`), as a topological module with the discrete topology. -/
-- blueprint: def:cartier-dual-sha
noncomputable abbrev cartierDualSha (A : TopRep ℤ (Field.absoluteGaloisGroup K)) :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  discreteModel (TateCohomology.homRep (TopRep.toRep A) (Field.absoluteGaloisGroup.unitsRep K))

/-- The Cartier dual of a finite module is finite: a homomorphism from `A` to `K̄ˣ` lands in the
finite group of the roots of unity of order dividing `#A`. -/
-- blueprint: def:cartier-dual-sha
instance finite_cartierDualSha (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A] :
    Finite (cartierDualSha K A) := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  -- the underlying group of `K̄ˣ`
  let u : Field.absoluteGaloisGroup.unitsRep K ≃+ Additive (AlgebraicClosure K)ˣ :=
    AddEquiv.refl _
  -- `#A • φ(a) = φ(#A • a) = 0`: the values of `φ` are `#A`-th roots of unity
  have hroot (φ : TateCohomology.homRep (TopRep.toRep A) (Field.absoluteGaloisGroup.unitsRep K))
      (a : A) : Additive.toMul (u (TateCohomology.homRepApply _ _ φ a)) ∈
        rootsOfUnity (Nat.card A) (AlgebraicClosure K) := by
    rw [mem_rootsOfUnity, ← toMul_nsmul, ← map_nsmul, ← natCast_zsmul,
      ← TateCohomology.homRepApply_argZsmul, natCast_zsmul, card_nsmul_eq_zero',
      ← zero_smul ℤ (0 : TopRep.toRep A), TateCohomology.homRepApply_argZsmul, zero_smul, map_zero,
      toMul_zero]
  -- and `φ` is determined by its values
  exact Finite.of_injective
    (fun φ : TateCohomology.homRep (TopRep.toRep A) (Field.absoluteGaloisGroup.unitsRep K) =>
      fun a : A => (⟨Additive.toMul (u (TateCohomology.homRepApply _ _ φ a)), hroot φ a⟩ :
        rootsOfUnity (Nat.card A) (AlgebraicClosure K)))
    fun φ ψ h => TateCohomology.homRep_ext _ _ fun a =>
      u.injective (Additive.toMul.injective (congrArg Subtype.val (congrFun h a)))

/-- The Cartier dual of a finite discrete module is discrete: the stabiliser of `φ : A → K̄ˣ`
contains the intersection of the stabilisers of the finitely many `a ∈ A` and `φ(a) ∈ K̄ˣ`, which
is open (`TateCohomology.isDiscrete_homRep_of_finite`,
`Field.absoluteGaloisGroup.isDiscrete_unitsRep`). -/
-- blueprint: def:cartier-dual-sha
theorem isDiscrete_cartierDualSha (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    (hA : IsDiscrete (TopRep.toRep A)) : IsDiscrete (TopRep.toRep (cartierDualSha K A)) :=
  isDiscrete_of_injective (toRepDiscreteModelIso _).hom
    ((Rep.mono_iff_injective _).1 inferInstance)
    (TateCohomology.isDiscrete_homRep_of_finite _ _ hA
      (Field.absoluteGaloisGroup.isDiscrete_unitsRep K))

/-- **The Cartier dual over `Aut(K̄/K)` is the Cartier dual over `G_K`**: for every field `K`
and every finite topological `Aut(K̄/K)`-module `A`, the Cartier dual `Hom(A, K̄ˣ)`, moved to
`G_K`, is the Cartier dual `Hom(A, (Kˢᵉᵖ)ˣ)` of the `G_K`-module `A` (`LocalField.cartierDual`):
`φ ↦ ι⁻¹ ∘ φ` for the inclusion `ι : (Kˢᵉᵖ)ˣ ⊆ K̄ˣ` is an isomorphism of `G_K`-modules
(`LocalField.cartierDualShaResIso_hom_apply`). It is defined on every `φ` as `A` is finite: the
values of `φ` are roots of unity, which lie in `Kˢᵉᵖ`
(`Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepResHom`). Some such hypothesis is needed for
`K` imperfect: for `A = ℤ`, `Hom(A, K̄ˣ) = K̄ˣ` is `p`-divisible and `(Kˢᵉᵖ)ˣ` is not. -/
-- blueprint: def:cartier-dual-sha
noncomputable def cartierDualShaResIso (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A] :
    Field.absoluteGaloisGroup.resGalSep K (cartierDualSha K A) ≅
      cartierDual K (Field.absoluteGaloisGroup.resGalSep K A) :=
  haveI := Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepResHom K
    (Field.absoluteGaloisGroup.resGalSep K A)
  (Rep.resFunctor
      (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm.toMulEquiv.toMonoidHom).mapIso
      (toRepDiscreteModelIso _) ≪≫
    TateCohomology.resHomRepIso _ _ _ ≪≫
    (asIso ((Rep.ihom (Field.absoluteGaloisGroup.resGalSep K A)).map
      (Field.absoluteGaloisGroup.unitsRepResHom K))).symm

/-- `LocalField.cartierDualShaResIso` is composition with the inverse of the inclusion
`ι : (Kˢᵉᵖ)ˣ ⊆ K̄ˣ`: for `φ : A → K̄ˣ` and `a ∈ A`, `ι` of the image of `φ` at `a` is `φ(a)`. -/
-- blueprint: def:cartier-dual-sha
theorem cartierDualShaResIso_hom_apply (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    (φ : Field.absoluteGaloisGroup.resGalSep K (cartierDualSha K A)) (a : A) :
    Units.map (algebraMap (SeparableClosure K) (AlgebraicClosure K)).toMonoidHom
        (Additive.toMul (TateCohomology.homRepApply (Field.absoluteGaloisGroup.resGalSep K A)
          (SeparableClosure.unitsRep K) ((cartierDualShaResIso K A).hom.hom φ) a)) =
      Additive.toMul (TateCohomology.homRepApply (TopRep.toRep A)
        (Field.absoluteGaloisGroup.unitsRep K) φ a) := by
  have := Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepResHom K
    (Field.absoluteGaloisGroup.resGalSep K A)
  -- the image of `φ` is its preimage under postcomposition with `ι`, so `ι` after it is `φ`
  have h := congrArg (fun χ => TateCohomology.homRepApply _ _ χ a)
    (Rep.hom_inv_apply _ _ (asIso ((Rep.ihom (Field.absoluteGaloisGroup.resGalSep K A)).map
      (Field.absoluteGaloisGroup.unitsRepResHom K))) φ)
  rw [asIso_hom, TateCohomology.homRepApply_ihom_map_hom,
    Field.absoluteGaloisGroup.unitsRepResHom_hom_apply] at h
  rw [cartierDualShaResIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply, TateCohomology.resHomRepIso_hom_hom_apply,
    Rep.resMap_hom_apply, toRepDiscreteModelIso_hom_hom_apply,
    ← Field.absoluteGaloisGroup.toMul_unitsRepHom_apply, h]
  -- `φ` and its restriction to `G_K` have the same values
  rfl

/-- **Continuous cohomology of the Cartier dual is profinite Tate cohomology of the Cartier
dual**: for `K` a nonarchimedean local field and `A` a finite discrete `Aut(K̄/K)`-module,
`Hⁿ_cont(Aut(K̄/K), A') ≅ Ĥⁿ(G_K, A')`, the second `A'` the Cartier dual of the `G_K`-module `A`:
`LocalField.continuousCohomologyShaIso` for the Cartier dual of `A`, followed by
`LocalField.cartierDualShaResIso`. -/
-- blueprint: def:cartier-dual-sha
noncomputable def continuousCohomologyCartierDualShaIso [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] (hA : IsDiscrete (TopRep.toRep A)) (n : ℕ) :
    (forgetTopModuleCat ℤ).obj (continuousCohomology n (cartierDualSha K A)) ≅
      tateProfinite (cartierDual K (Field.absoluteGaloisGroup.resGalSep K A)) n :=
  continuousCohomologyShaIso K (cartierDualSha K A) (isDiscrete_cartierDualSha K A hA) n ≪≫
    ClassFieldTheory.tateProfiniteMapIso (cartierDualShaResIso K A) n

/-! ### The local Tate pairing and local Tate duality -/

/-- The **local Tate pairing in continuous cohomology**: for `K` a nonarchimedean local field,
`A` a finite discrete `Aut(K̄/K)`-module with Cartier dual `A'` and `0 ≤ i ≤ 2`, the
pairing `Hⁱ_cont(K, A') × H²⁻ⁱ_cont(K, A) → ℚ/ℤ`, `⟨x, y⟩ = inv_K(x ∪ y)`: the local Tate pairing
of `G_K` (`LocalField.localTatePairing`) read through the identifications of continuous
cohomology with profinite Tate cohomology (`LocalField.continuousCohomologyCartierDualShaIso`,
`LocalField.continuousCohomologyShaIso`). -/
-- blueprint: def:local-tate-pairing-sha
noncomputable def localTatePairingSha [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2) :
    continuousCohomology i (cartierDualSha K A) →+ continuousCohomology (2 - i) A →+
      ClassFieldTheory.QModZ :=
  ((localTatePairing K (Field.absoluteGaloisGroup.resGalSep K A) i).comp
      (continuousCohomologyCartierDualShaIso K A hA i).hom.hom.toAddMonoidHom).compl₂
    ((continuousCohomologyShaIso K A hA (2 - i)).hom ≫
      eqToHom (congrArg (tateProfinite (Field.absoluteGaloisGroup.resGalSep K A))
        (by omega))).hom.toAddMonoidHom

section LocalTatePairing

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The continuous cohomology of a finite discrete module is finite**: for `K` a
nonarchimedean local field and `A` a finite discrete `Aut(K̄/K)`-module whose order is nonzero in
`K`, `Hⁿ_cont(K, A)` is finite in every degree `n`. It is `Ĥⁿ(G_K, A)`
(`LocalField.continuousCohomologyShaIso`), which is finite
(`LocalField.finite_tateProfinite_of_finite`). -/
-- blueprint: thm:local-tate-duality-sha
theorem finite_continuousCohomology (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : K)] (n : ℕ) :
    Finite (continuousCohomology n A) :=
  have := finite_tateProfinite_of_finite K (Field.absoluteGaloisGroup.resGalSep K A)
    (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm hA) n
  Finite.of_equiv _ (continuousCohomologyShaIso K A hA n).toLinearEquiv.toEquiv.symm

/-- **Local Tate duality in continuous cohomology** (Neukirch–Schmidt–Wingberg VII 7.2.6): for
`K` a nonarchimedean local field, `A` a finite discrete `Aut(K̄/K)`-module whose order is
nonzero in `K`, with Cartier dual `A'`, and `0 ≤ i ≤ 2`, both adjoints of the local Tate pairing
`Hⁱ_cont(K, A') × H²⁻ⁱ_cont(K, A) → ℚ/ℤ` are bijective: every homomorphism
`H²⁻ⁱ_cont(K, A) → ℚ/ℤ` is `⟨x, -⟩` for exactly one `x`, and every homomorphism
`Hⁱ_cont(K, A') → ℚ/ℤ` is `⟨-, y⟩` for exactly one `y`.

The pairing is the local Tate pairing of `G_K` with its arguments read through the isomorphisms
`LocalField.continuousCohomologyCartierDualShaIso` and `LocalField.continuousCohomologyShaIso`
(the definition of `LocalField.localTatePairingSha`). Both adjoints of the pairing of `G_K` are
bijective (`LocalField.localTatePairing_perfect`, at the `G_K`-module
`Field.absoluteGaloisGroup.resGalSep K A`, finite, discrete and of the same order as `A`), and
bijections of the arguments keep them bijective (`AddMonoidHom.bijective_compl₂_comp`,
`AddMonoidHom.bijective_flip_compl₂_comp`). -/
-- blueprint: thm:local-tate-duality-sha
theorem localTatePairingSha_perfect (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : K)]
    (i : ℕ) (hi : i ≤ 2) :
    Function.Bijective (localTatePairingSha K A hA i hi) ∧
      Function.Bijective (localTatePairingSha K A hA i hi).flip := by
  obtain ⟨h, h'⟩ := localTatePairing_perfect K (Field.absoluteGaloisGroup.resGalSep K A)
    (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm hA) i
  -- the two identifications; the second ends with the cast `↑(2 - i) = 2 - ↑i` of the degree
  have e := (continuousCohomologyCartierDualShaIso K A hA i).toLinearEquiv.bijective
  have e' := (continuousCohomologyShaIso K A hA (2 - i) ≪≫
    eqToIso (congrArg (tateProfinite (Field.absoluteGaloisGroup.resGalSep K A))
      (by omega : ((2 - i : ℕ) : ℤ) = 2 - (i : ℤ)))).toLinearEquiv.bijective
  rw [localTatePairingSha]
  exact ⟨AddMonoidHom.bijective_compl₂_comp h e e', AddMonoidHom.bijective_flip_compl₂_comp h' e e'⟩

end LocalTatePairing

/-- **Local Tate duality in continuous cohomology, as an isomorphism**: for `K` a
nonarchimedean local field, `A` a finite discrete `Aut(K̄/K)`-module whose order is nonzero in
`K`, with Cartier dual `A'`, and `0 ≤ i ≤ 2`, a topological isomorphism
`Hⁱ_cont(K, A') ≅ H²⁻ⁱ_cont(K, A)^∨` onto the Pontryagin dual, for the topologies of continuous
cohomology. It is the adjoint of the local Tate pairing (`LocalField.localTateDualitySha_apply`).

As for `LocalField.localTateDuality`, it is the adjoint `x ↦ ⟨x, -⟩` of the local Tate pairing,
a bijection onto the characters `H²⁻ⁱ_cont(K, A) →+ ℚ/ℤ`
(`LocalField.localTatePairingSha_perfect`), followed by CFT_clean's identification of the
characters of a finite discrete group into `ℚ/ℤ` with its continuous characters into the circle
group (`TateCohomology.algDualPontryaginEquiv`). The group `H²⁻ⁱ_cont(K, A)` is finite
(`LocalField.finite_continuousCohomology`), and the groups of continuous cohomology are discrete
(`ContinuousCohomology.discreteTopology_continuousCohomology`); so the isomorphism is continuous,
and so is its inverse, the Pontryagin dual of a finite, hence compact, group being discrete
(Mathlib's instance for `PontryaginDual`). -/
-- blueprint: thm:local-tate-duality-sha
noncomputable def localTateDualitySha [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : K)] (i : ℕ)
    (hi : i ≤ 2) :
    continuousCohomology i (cartierDualSha K A) ≃ₜ+
      Additive (PontryaginDual (Multiplicative (continuousCohomology (2 - i) A))) :=
  haveI := discreteTopology_continuousCohomology (cartierDualSha K A) i
  haveI := discreteTopology_continuousCohomology A (2 - i)
  haveI := finite_continuousCohomology K A hA (2 - i)
  { toAddEquiv := (AddEquiv.ofBijective (localTatePairingSha K A hA i hi)
      (localTatePairingSha_perfect K A hA i hi).1).trans (TateCohomology.algDualPontryaginEquiv _)
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

section LocalTateDuality

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Local Tate duality in continuous cohomology is the adjoint of the local Tate pairing**:
`LocalField.localTateDualitySha` sends `x ∈ Hⁱ_cont(K, A')` to the character `y ↦ ⟨x, y⟩` of
`H²⁻ⁱ_cont(K, A)`, the local Tate pairing `LocalField.localTatePairingSha` read in the circle group
through `ℚ/ℤ ↪ Circle` (`ContinuousCohomology.qCircleHom`). -/
-- blueprint: thm:local-tate-duality-sha
theorem localTateDualitySha_apply (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : K)]
    (i : ℕ) (hi : i ≤ 2) (x : continuousCohomology i (cartierDualSha K A))
    (y : continuousCohomology (2 - i) A) :
    (localTateDualitySha K A hA i hi x).toMul (Multiplicative.ofAdd y) =
      qCircleHom (Multiplicative.ofAdd (localTatePairingSha K A hA i hi x y)) := by
  have := discreteTopology_continuousCohomology A (2 - i)
  have := finite_continuousCohomology K A hA (2 - i)
  have h : (TateCohomology.algDualPontryaginEquiv _).symm (localTateDualitySha K A hA i hi x) =
      localTatePairingSha K A hA i hi x := by
    rw [localTateDualitySha, AddEquiv.symm_apply_eq, ContinuousAddEquiv.coe_mk,
      AddEquiv.trans_apply, AddEquiv.ofBijective_apply]
  rw [← TateCohomology.qCircleHom_algDualPontryaginEquiv_symm_apply, h]

/-! ### The local Euler–Poincaré characteristic -/

/-- **Tate's local Euler–Poincaré formula in continuous cohomology** (Neukirch–Schmidt–Wingberg
VII 7.3.1): for `K` a nonarchimedean local field and `A` a finite discrete
`Aut(K̄/K)`-module whose order is nonzero in `K`,
`#H⁰_cont(K, A) · #H²_cont(K, A) / #H¹_cont(K, A) = ‖#A‖_K` (`LocalField.moduleNorm`). In each
degree `n`, `Hⁿ_cont(K, A)` and `Ĥⁿ(G_K, A)` have the same order
(`LocalField.continuousCohomologyShaIso`), so the left side is the Euler–Poincaré characteristic
`χ(G_K, A)` (`LocalField.tateEulerChar`) of the `G_K`-module `A`, which is finite, discrete
(`ContinuousCohomology.isDiscrete_res_continuousMulEquiv`) and of the same order, and Tate's
formula over `G_K` is `LocalField.localEulerPoincare`. -/
-- blueprint: thm:local-euler-poincare-sha
theorem localEulerPoincare_sha (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : K)] :
    (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) : ℚ) /
      Nat.card (continuousCohomology 1 A) = moduleNorm K A := by
  -- `Hⁿ_cont(K, A) ≅ Ĥⁿ(G_K, A)`: the same order in each degree
  have e (n : ℕ) : Nat.card (continuousCohomology n A) =
      Nat.card (tateProfinite (Field.absoluteGaloisGroup.resGalSep K A) n) :=
    Nat.card_congr (continuousCohomologyShaIso K A hA n).toLinearEquiv.toEquiv
  -- Tate's formula for the `G_K`-module `A`, which is discrete
  have h := localEulerPoincare K (Field.absoluteGaloisGroup.resGalSep K A)
    (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm hA)
  rw [tateEulerChar] at h
  rw [e 0, e 1, e 2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  exact h

end LocalTateDuality

/-! ### Local Tate duality at the objects of the Tate–Shafarevich group -/

/-- **Local Tate duality at the localisations of a Galois module**: for a field `F`, a family
`f : V → Type` of nonarchimedean local fields over `F` (the completions of a global field `F` at
its finite places) and a finite discrete `Aut(F̄/F)`-module `A` whose order is nonzero in `F`,
the local Tate pairing of the restriction of `A` to each `Aut(f v‾/f v)` along
`Field.absoluteGaloisGroup.map (algebraMap F (f v))` is perfect, in every degree `0 ≤ i ≤ 2`.
These restrictions are the modules whose continuous cohomology receives the
localisation maps `Hⁿ_cont(F, A) → Hⁿ_cont(f v, A)` whose kernels define
`ContinuousCohomology.tateShafarevich f A n`.

It is local Tate duality over `f v` (`LocalField.localTatePairingSha_perfect`) at the restriction
of `A`: the restriction is `A` itself, finite and with the discrete topology, `Aut(f v‾/f v)`
acting through the continuous homomorphism `Field.absoluteGaloisGroup.map (algebraMap F (f v))`, so
its stabilisers are open (`ContinuousCohomology.isDiscrete_toRep_res`); its order `#A` is nonzero
in `f v`, as `F → f v` is injective. -/
-- blueprint: cor:local-duality-sha-objects
theorem localTatePairingSha_res_perfect {F : Type} [Field F] {V : Type*} (f : V → Type)
    [∀ v, Field (f v)] [∀ v, Algebra F (f v)] [∀ v, ValuativeRel (f v)]
    [∀ v, TopologicalSpace (f v)] [∀ v, IsNonarchimedeanLocalField (f v)]
    (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite A] [DiscreteTopology A]
    (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : F)] (v : V) (i : ℕ) (hi : i ≤ 2) :
    Function.Bijective (localTatePairingSha (f v)
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap F (f v)) :
          Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup F) A)
        (isDiscrete_toRep_res (Field.absoluteGaloisGroup.map (algebraMap F (f v))) hA) i hi) ∧
      Function.Bijective (localTatePairingSha (f v)
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap F (f v)) :
          Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup F) A)
        (isDiscrete_toRep_res (Field.absoluteGaloisGroup.map (algebraMap F (f v))) hA) i hi).flip :=
  -- the restriction has the carrier of `A`, whose order is nonzero in `f v`: `F → f v` is injective
  have : NeZero (Nat.card A : f v) := NeZero.nat_of_injective (algebraMap F (f v)).injective
  localTatePairingSha_perfect (f v) _ _ i hi

end LocalField
