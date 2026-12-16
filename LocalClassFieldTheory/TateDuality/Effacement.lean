/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityNonpos
public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreePresentation

/-!
# Effacing a cohomology class of a finite module by a finite module

Let `G` be a profinite group and `A` a finite discrete `G`-module. A class `y ∈ Ĥᵏ(G, A)` of
positive degree `k` is inflated from a finite layer `G/V`, for an open normal subgroup `V` that
acts trivially on `A`. Embed `A` in the finite discrete `G`-module `B = Map(G/V, A)` of functions
on the finite quotient, with `G` acting by `(σ x)(τ) = σ · x(σ⁻¹ τ)`, through the constant
functions. Then `y` maps to zero in `Ĥᵏ(G, B)`: its image is inflated from
`Hᵏ(G/V, B^V)`, and `B^V = B` is an induced module of the finite group `G/V`, which has no
cohomology in positive degrees. So every class of `Ĥᵏ(G, A)`, `k ≥ 1`, is killed by an
embedding of `A` in a finite discrete module, which is killed by the exponent `#A` of `A`.

This is the effacement used to pass between the degrees of local Tate duality for finite modules:
with the long exact sequence of `0 → A → B → B/A → 0` (whose terms are finite, so its Tate
sequence is CFT_clean's in every degree), a statement in degree `k + 1` about all finite modules
gives one in degree `k`.

## Main statements

* `ContinuousCohomology.isInduced_quotientToInvariants_res_ind`: the invariants under `V` of the
  inflation to `G` of an induced `G/V`-module are induced over `G/V`.
* `ContinuousCohomology.exists_mono_tateProfiniteMap_eq_zero`: a class of positive degree of a
  finite discrete module is killed by an embedding into a finite discrete module.

## Implementation notes

The module `B` is the inflation `Rep.res (QuotientGroup.mk' V) (TateCohomology.ind Ā)` of
CFT_clean's induced module of `Ā = A.ofQuotient V`, the `G/V`-module structure of `A`, and the
embedding is the constant-function map. The layer `V` is CFT_clean's trivialising layer of `y`
(`TateCohomology.exists_trivializing_layer_rep_aSide`), and the vanishing of the image is the
naturality of the inflation coprojections (`ContinuousCohomology.tateProfiniteMap_comp_ι`) with
CFT_clean's acyclicity of induced modules
(`TateCohomology.isZero_groupCohomology_of_isInduced`).

The invariants lemma is stated for an arbitrary commutative ring of coefficients: over `ℤ`, the
`ℤ`-module structure of a submodule of invariants and the canonical `ℤ`-module structure of an
abelian group are not syntactically equal, and the isomorphism of representations is built over
the general ring.

This file realises the node `thm:finite-effacement` of blueprint chapter `chap:poitou-tate`, an
input of the Stage 4 node `thm:local-tate-duality`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter I, §2.2 and Chapter II, §5.2
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §3

## Tags

effacement, induced module, profinite group, Tate cohomology, finite module
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

/-- **Inflated induced modules have induced invariants**: for a normal subgroup `V` of a group `G`
and a `G/V`-module `M`, the `V`-invariants of the inflation to `G` of the induced module
`Ind_{G/V}(M)` (`TateCohomology.ind`) are, as a `G/V`-module, `Ind_{G/V}(M)` itself: `V` acts
trivially on the inflation. -/
-- blueprint: thm:finite-effacement
theorem isInduced_quotientToInvariants_res_ind {k G : Type} [CommRing k] [Group G]
    (V : Subgroup G) [V.Normal] (M : Rep k (G ⧸ V)) :
    TateCohomology.IsInduced
      (Rep.quotientToInvariants (Rep.res (QuotientGroup.mk' V) (TateCohomology.ind M)) V) := by
  let N := TateCohomology.ind M
  have htop : Representation.invariants
      ((Rep.res (QuotientGroup.mk' V) N).ρ.comp V.subtype) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun m => ?_
    rw [Representation.mem_invariants]
    rintro ⟨g, hg⟩
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, Rep.coe_res_obj_ρ',
      show QuotientGroup.mk' V g = 1 from (QuotientGroup.eq_one_iff g).2 hg, map_one]
    rfl
  refine TateCohomology.IsInduced.of_iso (TateCohomology.isInduced_ind M) (Rep.mkIso ?_)
  refine Representation.Equiv.mk ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)
    fun q => ?_
  induction q using QuotientGroup.induction_on with
  | _ g =>
    ext x
    rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Effacement by a finite module**: for a profinite group `G`, a finite discrete `G`-module `A`,
`k ≥ 1` and `y ∈ Ĥᵏ(G, A)`, there are a finite discrete `G`-module `B` killed by `#A` and a
monomorphism `ε : A ⟶ B` with `ε_* y = 0` in `Ĥᵏ(G, B)`.

The class `y` is inflated from a layer `G/V` with `V` acting trivially on `A`
(`TateCohomology.exists_trivializing_layer_rep_aSide`). Take for `B` the inflation of the induced
`G/V`-module `Map(G/V, A)` and for `ε` the constant functions. The image of `y` is inflated from
`Hᵏ(G/V, B^V)`, which vanishes, `B^V` being induced over `G/V`
(`ContinuousCohomology.isInduced_quotientToInvariants_res_ind`,
`TateCohomology.isZero_groupCohomology_of_isInduced`). -/
-- blueprint: thm:finite-effacement
theorem exists_mono_tateProfiniteMap_eq_zero (A : Rep ℤ G) [Finite A] (hA : IsDiscrete A)
    {k : ℤ} (hk : 1 ≤ k) (y : tateProfinite A k) :
    ∃ (B : Rep ℤ G) (ε : A ⟶ B), Mono ε ∧ Finite B ∧ IsDiscrete B ∧
      (∀ b : B, Nat.card A • b = 0) ∧ (tateProfiniteMap A B ε k).hom y = 0 := by
  have : Module.Finite ℤ A := Module.Finite.of_finite
  obtain ⟨V, yV, hyV⟩ := TateCohomology.exists_trivializing_layer_rep_aSide A hA k (by omega) y
  let V₀ : OpenNormalSubgroup G := (ClassFieldTheory.trivializingProperty A).ι.obj V
  have hfix : IsFixedBy A (V₀ : Subgroup G) := V.property
  have : Representation.IsTrivial (A.ρ.comp (V₀ : Subgroup G).subtype) :=
    ⟨fun g => by ext a; exact hfix a g.val g.property⟩
  let Abar : Rep ℤ (G ⧸ (V₀ : Subgroup G)) := A.ofQuotient (V₀ : Subgroup G)
  let B := Rep.res (QuotientGroup.mk' (V₀ : Subgroup G)) (TateCohomology.ind Abar)
  -- the constant functions
  let ε : A ⟶ B := ConcreteCategory.ofHom (C := Rep ℤ G)
    (LinearMap.intertwiningMap_of_isIntertwiningMap A.ρ B.ρ
      (LinearMap.pi fun _ : G ⧸ (V₀ : Subgroup G) => LinearMap.id) fun g a => funext fun _ => rfl)
  have hε (a : A) (q : G ⧸ (V₀ : Subgroup G)) : ε.hom a q = a := rfl
  have : Finite (G ⧸ (V₀ : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ V₀.isOpen
  refine ⟨B, ε, (Rep.mono_iff_injective ε).2 fun a a' h => ?_, ?_, ?_, fun b => ?_, ?_⟩
  · have := congrFun h 1
    rwa [hε, hε] at this
  · exact inferInstanceAs (Finite (G ⧸ (V₀ : Subgroup G) → A))
  · exact TateCohomology.isDiscrete_of_isFixedBy V₀.toOpenSubgroup
      (TateCohomology.isFixedBy_res_mk' V₀)
  · funext q
    exact card_nsmul_eq_zero'
  · -- the image of `y` is inflated from `Hᵏ(G/V, B^V) = 0`
    rw [← hyV, ← ModuleCat.comp_apply, tateProfiniteMap_comp_ι A B ε k (by omega)
      ((ClassFieldTheory.trivializingProperty A).ι.obj V), ModuleCat.comp_apply]
    have hQ := ContinuousCohomology.isInduced_quotientToInvariants_res_ind
      (V₀ : Subgroup G) Abar
    have hZ := TateCohomology.isZero_groupCohomology_of_isInduced hQ (k.toNat - 1)
    rw [Nat.sub_add_cancel (by omega)] at hZ
    have hsub := ModuleCat.isZero_iff_subsingleton.1 hZ
    have h0 : ∀ z : (groupCohomology.functor ℤ (G ⧸ (V₀ : Subgroup G)) k.toNat).obj
        (B.quotientToInvariants (V₀ : Subgroup G)), z = 0 := fun z => @Subsingleton.elim _ hsub z 0
    rw [h0 (ConcreteCategory.hom ((groupCohomology.functor ℤ (G ⧸ (V₀ : Subgroup G))
      k.toNat).map (fixedRepMap A B ε (V₀ : Subgroup G))) yV), map_zero]

end ContinuousCohomology
