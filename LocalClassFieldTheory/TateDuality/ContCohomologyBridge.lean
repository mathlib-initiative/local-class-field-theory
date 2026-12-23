/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.DegreeZero
public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosLayerCoproj
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing

/-!
# Profinite Tate cohomology and Mathlib's continuous cohomology

The cohomology of this development is CFT_clean's profinite Tate cohomology
`ContinuousCohomology.tateProfinite M n` of a discrete `G`-module `M : Rep k G`, graded by `ℤ` and
valued in `ModuleCat k`. Mathlib's `continuousCohomology n A` is the cohomology of the homogeneous
continuous cochains of a topological representation `A : TopRep k G`, graded by `ℕ` and valued in
`TopModuleCat k`; it is the cohomology `ContinuousCohomology.tateShafarevich` is built from. This
file identifies the two, for discrete modules, and moves continuous cohomology along an
isomorphism of topological groups:

* in degrees `n ≥ 1`, `Ĥⁿ(G, M) ≅ Hⁿ_cont(G, M)` for every discrete `M` over a profinite `G`
  (`ContinuousCohomology.tateProfiniteContinuousCohomologyIso`), natural in `M`
  (`ContinuousCohomology.tateProfiniteContinuousCohomologyIso_naturality`). It is the composite of
  CFT_clean's identifications of `Ĥⁿ` with the forgotten continuous cohomology
  (`ContinuousCohomology.tateProfiniteForgottenContIso`) and of the forgotten continuous cohomology
  with `continuousCohomology` of the discrete model
  (`ContinuousCohomology.forgottenContCohomologyObjIso`). On the finite layers it is the
  continuous inflation
  (`ContinuousCohomology.tateProfiniteι_comp_tateProfiniteContinuousCohomologyIso_hom`). CFT_clean
  assembles it in degree `2` only, as `TateCohomology.apexIso`, and the two agree there
  (`ContinuousCohomology.tateProfiniteContinuousCohomologyIso_two_eq_apexIso`);
* in degree `0`, `Ĥ⁰(G_K, M) ≅ H⁰_cont(G_K, M)` for `M` finite and discrete over a
  nonarchimedean local field `K` (`LocalField.tateProfiniteContinuousCohomologyZeroIso`), through
  the invariants `M^{G_K}`: the degree-zero Tate group of a finite module is its invariants
  (`LocalField.tateProfiniteZeroIso`), and so is `H⁰_cont`
  (`ContinuousCohomology.forgottenContCohomologyZeroIso`), natural in `M`
  (`LocalField.tateProfiniteContinuousCohomologyZeroIso_naturality`);
* along an isomorphism `φ : P ≃ₜ* Q` of topological groups, the continuous cohomology of a
  topological `P`-module `A` with the discrete topology is that of the discrete model of the
  `Q`-module `A ∘ φ⁻¹` (`ContinuousCohomology.continuousCohomologyTransportDiscreteModel`), by
  CFT_clean's group transport `ContinuousCohomology.continuousCohomologyTransport`, naturally in
  `A` (`ContinuousCohomology.continuousCohomologyTransportDiscreteModel_naturality`);
* the continuous cohomology of a topological module with the discrete topology over a compact
  group is discrete (`ContinuousCohomology.discreteTopology_continuousCohomology`).

This file is the Stage 6 scaffold of the cohomology bridges (blueprint chapter
`chap:poitou-tate`), with no hole left open: the isomorphisms are defined, both bridges (in
positive degree and in degree zero) and the transport are natural, and the continuous cohomology
of a discrete module over a compact group is discrete.

## Main definitions

* `TopRep.toRep A`: the representation underlying a topological representation.
* `TopRep.toRepFunctor`: the forgetful functor from topological representations to
  representations.
* `ContinuousCohomology.tateProfiniteContinuousCohomologyIso M hM n hn`:
  `Ĥⁿ(G, M) ≅ Hⁿ_cont(G, M)` for `n ≥ 1`.
* `LocalField.tateProfiniteContinuousCohomologyZeroIso K M hM`: `Ĥ⁰(G_K, M) ≅ H⁰_cont(G_K, M)`
  for `M` finite.
* `ContinuousCohomology.isoResDiscreteModel φ A`: the identity of `A`, from `A` to the
  restriction along `φ` of the discrete model of `A ∘ φ⁻¹`.
* `ContinuousCohomology.continuousCohomologyTransportDiscreteModel φ A n`:
  `Hⁿ_cont(P, A) ≅ Hⁿ_cont(Q, A ∘ φ⁻¹)`.
* `ContinuousCohomology.transportDiscreteModelMap φ f`: the morphism of the discrete models of
  `A ∘ φ⁻¹` and `B ∘ φ⁻¹` induced by `f : A ⟶ B`.

## Main statements

* `ContinuousCohomology.isDiscrete_toRep_res`: the restriction of a discrete module along a
  continuous homomorphism is discrete.
* `ContinuousCohomology.continuousCohomologyResNatIso_naturality`: CFT_clean's group transport
  `Hⁿ_cont(P, B ∘ φ) ≅ Hⁿ_cont(Q, B)` is natural in `B`.
* `ContinuousCohomology.continuousCohomologyTransportDiscreteModel_naturality`: the transport
  along an isomorphism of topological groups is natural in the module.
* `ContinuousCohomology.tateProfiniteContinuousCohomologyIso_naturality`: the positive-degree
  bridge is natural in the module.
* `ContinuousCohomology.tateProfiniteι_comp_tateProfiniteContinuousCohomologyIso_hom`: on a
  finite layer, the positive-degree bridge is the continuous inflation.
* `ContinuousCohomology.tateProfiniteContinuousCohomologyIso_two_eq_apexIso`: in degree `2`, the
  positive-degree bridge is CFT_clean's `TateCohomology.apexIso`.
* `ContinuousCohomology.discreteTopology_continuousCohomology`: continuous cohomology of a
  discrete module over a compact group is discrete.
* `LocalField.tateProfiniteContinuousCohomologyZeroIso_hom`: the degree-zero bridge is the
  identification of `Ĥ⁰` with the invariants followed by that of the invariants with `H⁰_cont`.
* `LocalField.tateProfiniteContinuousCohomologyZeroIso_naturality`: the degree-zero bridge is
  natural in the module.

## Implementation notes

The degree of the positive-degree bridge is read as CFT_clean reads it: `n : ℤ` with `1 ≤ n` on
the Tate side and `n.toNat` on the continuous side, the same degree. The bridge lands in Mathlib's
`continuousCohomology`, homogeneous cochains; CFT_clean's
`ContinuousCohomology.tateProfiniteContCohomologyIso`, which it is built on, lands in CFT_clean's
`ContinuousCohomology.contCohomology`, inhomogeneous cochains.

The bridges land in `(ContinuousCohomology.forgetTopModuleCat k).obj (continuousCohomology n _)`,
the continuous cohomology with its topology forgotten: `ContinuousCohomology.tateProfinite` is a
`ModuleCat`. The topology of `continuousCohomology n A` is its own, the subquotient topology of
the continuous cochains; it is discrete for a discrete module over a compact group.

The discrete model `ContinuousCohomology.discreteModel M` of a `G`-module `M` is `M` with the
discrete topology. A topological `G`-module `A` whose topology is discrete and whose underlying
module `TopRep.toRep A` is discrete in CFT_clean's sense (`ContinuousCohomology.IsDiscrete`: open
stabilisers) is a discrete Galois module; the transport compares it with the discrete model of its
underlying module.

This file formalises the Stage 6 nodes `def:tateprofinite-contcoh-iso`,
`def:tateprofinite-contcoh-iso-zero`, `def:contcoh-transport` and `thm:contcoh-discrete` of
blueprint chapter `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §2

## Tags

continuous cohomology, profinite Tate cohomology, discrete module, change of group
-/

@[expose] public section

open CategoryTheory

universe u

namespace TopRep

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Monoid G]

/-- The representation underlying a topological representation: the same module and action,
without the topology. -/
-- blueprint: def:contcoh-transport
abbrev toRep (A : TopRep k G) : Rep k G :=
  Rep.of A.ρ.toRepresentation

/-- The forgetful functor from topological representations to representations: on objects
`TopRep.toRep`, on a morphism its underlying equivariant linear map. -/
-- blueprint: def:contcoh-transport
abbrev toRepFunctor : TopRep k G ⥤ Rep k G where
  obj := toRep
  map f := Rep.ofHom f.hom.toIntertwiningMap

end TopRep

namespace ContinuousCohomology

section Transport

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup Q]

omit [DiscreteTopology k] [IsTopologicalGroup P] [IsTopologicalGroup Q] in
/-- The restriction of a discrete module along a continuous homomorphism is discrete: the
stabiliser of an element is the preimage of its stabiliser. -/
-- blueprint: def:contcoh-transport
theorem isDiscrete_toRep_res (φ : P →ₜ* Q) {A : TopRep.{u} k Q}
    (hA : IsDiscrete (TopRep.toRep A)) : IsDiscrete (TopRep.toRep (TopRep.res (φ : P →* Q) A)) :=
  fun a => (hA a).preimage φ.continuous

/-- The identity of a topological `P`-module `A` with the discrete topology, as an isomorphism
from `A` to the restriction along `φ : P ≃ₜ* Q` of the discrete model of the `Q`-module
`A ∘ φ⁻¹`: both carry the discrete topology, and `p` acts on the second as `φ⁻¹ (φ p) = p`. -/
-- blueprint: def:contcoh-transport
noncomputable def isoResDiscreteModel (φ : P ≃ₜ* Q) (A : TopRep.{u} k P) [DiscreteTopology A] :
    A ≅ TopRep.res (contHom φ : P →* Q)
      (discreteModel (Rep.res φ.symm.toMulEquiv.toMonoidHom (TopRep.toRep A))) where
  hom := ConcreteCategory.ofHom ⟨⟨LinearMap.id, continuous_of_discreteTopology⟩, fun p => by
    ext x
    simp [discreteModel_ρ_apply, ContRepresentation.toMonoidHom_apply]⟩
  inv := ConcreteCategory.ofHom ⟨⟨LinearMap.id, continuous_of_discreteTopology⟩, fun p => by
    ext x
    simp [discreteModel_ρ_apply, ContRepresentation.toMonoidHom_apply]⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The morphism of discrete models induced along `φ : P ≃ₜ* Q` by a morphism `f : A ⟶ B` of
topological `P`-modules: `f` itself, from the discrete model of the `Q`-module `A ∘ φ⁻¹` to that
of `B ∘ φ⁻¹` (`discreteModelFunctor` at the restriction along `φ⁻¹` of `f`, a morphism of
representations). -/
-- blueprint: def:contcoh-transport
noncomputable abbrev transportDiscreteModelMap (φ : P ≃ₜ* Q) {A B : TopRep.{u} k P}
    (f : A ⟶ B) :
    discreteModel (Rep.res φ.symm.toMulEquiv.toMonoidHom (TopRep.toRep A)) ⟶
      discreteModel (Rep.res φ.symm.toMulEquiv.toMonoidHom (TopRep.toRep B)) :=
  -- The type names the objects `discreteModel _`, as `isoResDiscreteModel` and
  -- `continuousCohomologyTransportDiscreteModel` do, not `discreteModelFunctor.obj _`, the type of
  -- the body: the two agree only up to unfolding `discreteModelFunctor`.
  discreteModelFunctor.map
    ((Rep.resFunctor φ.symm.toMulEquiv.toMonoidHom).map (TopRep.toRepFunctor.map f))

omit [IsTopologicalGroup P] [IsTopologicalGroup Q] in
/-- `ContinuousCohomology.isoResDiscreteModel` is natural in `A`: for a morphism `f : A ⟶ B` of
topological `P`-modules with the discrete topology, it carries `f` to the morphism `f` of the
discrete models of `A ∘ φ⁻¹` and `B ∘ φ⁻¹`, restricted along `φ`. Both isomorphisms are the
identity of the underlying modules. -/
-- blueprint: def:contcoh-transport
@[reassoc]
theorem isoResDiscreteModel_hom_naturality (φ : P ≃ₜ* Q) {A B : TopRep.{u} k P}
    [DiscreteTopology A] [DiscreteTopology B] (f : A ⟶ B) :
    f ≫ (isoResDiscreteModel φ B).hom =
      (isoResDiscreteModel φ A).hom ≫
        (TopRep.resFunctor (contHom φ : P →* Q)).map (transportDiscreteModelMap φ f) :=
  rfl

/-- **Continuous cohomology along an isomorphism of topological groups**: for `φ : P ≃ₜ* Q` and
a topological `P`-module `A` with the discrete topology,
`Hⁿ_cont(P, A) ≅ Hⁿ_cont(Q, A ∘ φ⁻¹)`, the second being the continuous cohomology of the discrete
model of the `Q`-module `A ∘ φ⁻¹`. It is CFT_clean's group transport
`ContinuousCohomology.continuousCohomologyTransport` at the identity of `A`
(`ContinuousCohomology.isoResDiscreteModel`). -/
-- blueprint: def:contcoh-transport
noncomputable def continuousCohomologyTransportDiscreteModel (φ : P ≃ₜ* Q) (A : TopRep.{u} k P)
    [DiscreteTopology A] (n : ℕ) :
    continuousCohomology n A ≅
      continuousCohomology n
        (discreteModel (Rep.res φ.symm.toMulEquiv.toMonoidHom (TopRep.toRep A))) :=
  continuousCohomologyTransport φ n (isoResDiscreteModel φ A)

/-- The transport `ContinuousCohomology.continuousCohomologyTransportDiscreteModel` is the map
induced on continuous cohomology by the identity of `A` (`ContinuousCohomology.isoResDiscreteModel`)
followed by CFT_clean's group transport `ContinuousCohomology.continuousCohomologyResNatIso`,
`Hⁿ_cont(P, B ∘ φ) ≅ Hⁿ_cont(Q, B)` for `B` the discrete model of `A ∘ φ⁻¹`. -/
-- blueprint: def:contcoh-transport
theorem continuousCohomologyTransportDiscreteModel_hom (φ : P ≃ₜ* Q) (A : TopRep.{u} k P)
    [DiscreteTopology A] (n : ℕ) :
    (continuousCohomologyTransportDiscreteModel φ A n).hom =
      (functor k P n).map (isoResDiscreteModel φ A).hom ≫
        (continuousCohomologyResNatIso φ n
          (discreteModel (Rep.res φ.symm.toMulEquiv.toMonoidHom (TopRep.toRep A)))).hom := by
  rw [continuousCohomologyTransportDiscreteModel, continuousCohomologyTransport_hom, functor_map]

omit [DiscreteTopology k] in
/-- CFT_clean's group transport `ContinuousCohomology.continuousCohomologyResNatIso` along
`φ : P ≃ₜ* Q`, `Hⁿ_cont(P, B ∘ φ) ≅ Hⁿ_cont(Q, B)`, is natural in the topological `Q`-module `B`:
for a morphism `g : B ⟶ B'` it carries the map induced by `g` on `Hⁿ_cont(P, - ∘ φ)` to the map
`Hⁿ_cont(Q, g)`. It is CFT_clean's naturality of the transport of the homogeneous cochains,
`ContinuousCohomology.continuousCohomologyHomogeneousCochainsPull_naturality`, on cohomology. -/
-- blueprint: def:contcoh-transport
@[reassoc]
theorem continuousCohomologyResNatIso_naturality (φ : P ≃ₜ* Q) {B B' : TopRep.{u} k Q}
    (g : B ⟶ B') (n : ℕ) :
    (functor k P n).map ((TopRep.resFunctor (contHom φ : P →* Q)).map g) ≫
        (continuousCohomologyResNatIso φ n B').hom =
      (continuousCohomologyResNatIso φ n B).hom ≫ (functor k Q n).map g := by
  rw [continuousCohomologyResNatIso, continuousCohomologyResNatIso, Functor.mapIso_hom,
    Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
    HomologicalComplex.homologyFunctor_map, functor_map, functor_map,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    continuousCohomologyHomogeneousCochainsPull_naturality]

/-- **The transport is natural**: for `φ : P ≃ₜ* Q` and a morphism `f : A ⟶ B` of topological
`P`-modules with the discrete topology,
`ContinuousCohomology.continuousCohomologyTransportDiscreteModel` carries the map `Hⁿ_cont(P, f)`
to the map `Hⁿ_cont(Q, f)` induced by `f` on the discrete models of the `Q`-modules `A ∘ φ⁻¹`
and `B ∘ φ⁻¹` (`ContinuousCohomology.transportDiscreteModelMap`). The identity of `A` commutes
with `f` (`ContinuousCohomology.isoResDiscreteModel_hom_naturality`), and CFT_clean's group
transport is natural in its coefficient
(`ContinuousCohomology.continuousCohomologyResNatIso_naturality`). -/
-- blueprint: def:contcoh-transport
@[reassoc]
theorem continuousCohomologyTransportDiscreteModel_naturality (φ : P ≃ₜ* Q)
    {A B : TopRep.{u} k P} [DiscreteTopology A] [DiscreteTopology B] (f : A ⟶ B) (n : ℕ) :
    (functor k P n).map f ≫ (continuousCohomologyTransportDiscreteModel φ B n).hom =
      (continuousCohomologyTransportDiscreteModel φ A n).hom ≫
        (functor k Q n).map (transportDiscreteModelMap φ f) := by
  rw [continuousCohomologyTransportDiscreteModel_hom,
    continuousCohomologyTransportDiscreteModel_hom, ← Functor.map_comp_assoc,
    isoResDiscreteModel_hom_naturality, Functor.map_comp_assoc,
    continuousCohomologyResNatIso_naturality, Category.assoc]

end Transport

section Bridge

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] {G : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Profinite Tate cohomology is continuous cohomology in positive degrees**: for `G`
profinite, `M` a discrete `G`-module and `n ≥ 1`, `Ĥⁿ(G, M) ≅ Hⁿ_cont(G, M)`, the latter
Mathlib's continuous cohomology of the discrete model of `M` with its topology forgotten. It is
CFT_clean's `Ĥⁿ(G, M) ≅ Hⁿ_cont(G, M)` for the forgotten continuous cochains
(`ContinuousCohomology.tateProfiniteForgottenContIso`) followed by the identification of their
cohomology with `continuousCohomology` (`ContinuousCohomology.forgottenContCohomologyObjIso`).
CFT_clean assembles it in degree `2` only, as `TateCohomology.apexIso`
(`ContinuousCohomology.tateProfiniteContinuousCohomologyIso_two_eq_apexIso`). -/
-- blueprint: def:tateprofinite-contcoh-iso
noncomputable def tateProfiniteContinuousCohomologyIso [CompactSpace G]
    [TotallyDisconnectedSpace G] (M : Rep.{u} k G) (hM : IsDiscrete M) (n : ℤ) (hn : 1 ≤ n) :
    tateProfinite M n ≅
      (forgetTopModuleCat k).obj (continuousCohomology n.toNat (discreteModel M)) :=
  tateProfiniteForgottenContIso M hM n hn ≪≫ forgottenContCohomologyObjIso n.toNat M

/-- **The positive-degree bridge is natural**: for a morphism `f : M ⟶ N` of discrete
`G`-modules and `n ≥ 1`, `ContinuousCohomology.tateProfiniteContinuousCohomologyIso` carries the
map `Ĥⁿ(G, f)` to the map `Hⁿ_cont(G, f)` induced by `f` on the discrete models. -/
-- blueprint: def:tateprofinite-contcoh-iso
theorem tateProfiniteContinuousCohomologyIso_naturality [CompactSpace G]
    [TotallyDisconnectedSpace G] (M N : Rep.{u} k G) (hM : IsDiscrete M) (hN : IsDiscrete N)
    (f : M ⟶ N) (n : ℤ) (hn : 1 ≤ n) :
    tateProfiniteMap M N f n ≫ (tateProfiniteContinuousCohomologyIso N hN n hn).hom =
      (tateProfiniteContinuousCohomologyIso M hM n hn).hom ≫
        (forgetTopModuleCat k).map ((functor k G n.toNat).map (discreteModelFunctor.map f)) := by
  rw [tateProfiniteContinuousCohomologyIso, tateProfiniteContinuousCohomologyIso, Iso.trans_hom,
    Iso.trans_hom, reassoc_of% tateProfiniteForgottenContIso_naturality M N hM hN f n hn,
    Category.assoc]
  exact congrArg _ ((forgottenContCohomologyNatIso n.toNat).hom.naturality f)

/-- **The positive-degree bridge on a finite layer**: for `n ≥ 1` and `U` an open normal
subgroup of `G`, the inflation `Hⁿ(G/U, M^U) → Ĥⁿ(G, M)` from the finite layer followed by
`ContinuousCohomology.tateProfiniteContinuousCohomologyIso` is the continuous inflation
`Hⁿ_cont(G/U, M^U) → Hⁿ_cont(G, M)` (`ContinuousCohomology.continuousInf`), after CFT_clean's
identification of the continuous cohomology of the finite group `G/U` with its group cohomology
(`ContinuousCohomology.layerContAgreementIso`). It is CFT_clean's
`ContinuousCohomology.tateProfiniteι_comp_forgottenContIso` read through
`ContinuousCohomology.forgottenContCohomologyObjIso`. -/
-- blueprint: def:tateprofinite-contcoh-iso
theorem tateProfiniteι_comp_tateProfiniteContinuousCohomologyIso_hom [CompactSpace G]
    [TotallyDisconnectedSpace G] (M : Rep.{u} k G) (hM : IsDiscrete M) (n : ℤ) (hn : 1 ≤ n)
    (U : OpenNormalSubgroup G) :
    tateProfiniteι M n (by omega) U ≫ (tateProfiniteContinuousCohomologyIso M hM n hn).hom =
      (layerContAgreementIso M U n.toNat).inv ≫
        (forgetTopModuleCat k).map (continuousInf (discreteModel M) n.toNat (U : Subgroup G)) := by
  rw [tateProfiniteContinuousCohomologyIso, Iso.trans_hom,
    reassoc_of% tateProfiniteι_comp_forgottenContIso M hM n hn (by omega) U, Iso.inv_hom_id,
    Category.comp_id]

end Bridge

section Apex

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

open Limits in
/-- **In degree `2` the positive-degree bridge is CFT_clean's `apexIso`**: for `G` profinite
and `C` a discrete `G`-module,
`ContinuousCohomology.tateProfiniteContinuousCohomologyIso C hC 2` is
`TateCohomology.apexIso C hC`, the identification `Ĥ²(G, C) ≅ H²_cont(G, C)` on which CFT_clean
builds the invariant map `TateCohomology.invG`. Both are maps out of the colimit
`Ĥ²(G, C) = colim_U H²(G/U, C^U)`, and on every finite layer both are the continuous inflation
(`ContinuousCohomology.tateProfiniteι_comp_tateProfiniteContinuousCohomologyIso_hom` and
`TateCohomology.apexIso_hom_tateProfiniteι`). -/
-- blueprint: def:tateprofinite-contcoh-iso
theorem tateProfiniteContinuousCohomologyIso_two_eq_apexIso (C : Rep ℤ G) (hC : IsDiscrete C) :
    tateProfiniteContinuousCohomologyIso C hC 2 (by norm_num) = TateCohomology.apexIso C hC := by
  ext1
  rw [← cancel_epi (eqToHom (tateProfinite_of_pos C 2 (by norm_num)).symm)]
  refine colimit.hom_ext fun U => ?_
  have h₁ :=
    tateProfiniteι_comp_tateProfiniteContinuousCohomologyIso_hom C hC 2 (by norm_num) U.unop
  have h₂ := TateCohomology.apexIso_hom_tateProfiniteι C hC U.unop
  rw [tateProfiniteι, Category.assoc] at h₁ h₂
  rw [h₁, h₂, layerContAgreementIso]
  rfl

end Apex

section Discrete

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- **Continuous cohomology of a discrete module over a compact group is discrete**: for `G`
compact and `X` a topological `G`-module with the discrete topology, `Hⁿ_cont(G, X)` is
discrete. The continuous maps from the compact group `G` to a discrete space form a discrete
space for the compact-open topology (CFT_clean's `ContinuousMap.discreteTopology_continuousMap`),
so the terms `C(G, C(G, …, X))` of the resolution are discrete, and so are their invariants, the
homogeneous cochains, and the cohomology, a subquotient of the cochains in `TopModuleCat`
(CFT_clean's `ContinuousCohomology.discreteTopology_homology_of_discrete`). It generalises
CFT_clean's `ContinuousCohomology.discreteTopology_continuousCohomology_of_discrete`, stated for
`k` commutative and `k`, `G` and `X` in one universe, and is proved the same way. -/
-- blueprint: thm:contcoh-discrete
theorem discreteTopology_continuousCohomology [CompactSpace G] (X : TopRep k G)
    [DiscreteTopology X] (n : ℕ) : DiscreteTopology (continuousCohomology n X) := by
  -- The terms `C(G, C(G, …, X))` of the resolution are discrete, `G` being compact.
  have hres (m : ℕ) : DiscreteTopology (TopRep.resolutionX X m) := by
    induction m with
    | zero => assumption
    | succ m ih => exact ContinuousMap.discreteTopology_continuousMap
  -- So are the homogeneous cochains, their invariants with the subspace topology.
  have : DiscreteTopology ((TopRep.homogeneousCochains X).X n) :=
    inferInstanceAs (DiscreteTopology (TopRep.resolutionX X (n + 1)).ρ.invariants)
  -- So is the cohomology, a subquotient of the cochains in `TopModuleCat`.
  exact discreteTopology_homology_of_discrete _ n

end Discrete

end ContinuousCohomology

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

open ContinuousCohomology

/-- **Profinite Tate cohomology is continuous cohomology in degree zero, for a finite module**:
for `K` a nonarchimedean local field and `M` a finite discrete `G_K`-module,
`Ĥ⁰(G_K, M) ≅ H⁰_cont(G_K, M)`, the latter Mathlib's continuous cohomology of the discrete model
of `M` with its topology forgotten. Both are the invariants `M^{G_K}`: the degree-zero Tate group
of a finite module through `LocalField.tateProfiniteZeroIso`, and `H⁰_cont` through CFT_clean's
`ContinuousCohomology.forgottenContCohomologyZeroIso` and
`ContinuousCohomology.forgottenContCohomologyObjIso`
(`LocalField.tateProfiniteContinuousCohomologyZeroIso_hom`). It is natural in `M`
(`LocalField.tateProfiniteContinuousCohomologyZeroIso_naturality`). -/
-- blueprint: def:tateprofinite-contcoh-iso-zero
noncomputable def tateProfiniteContinuousCohomologyZeroIso [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (M : Rep ℤ G_K) [Finite M] (hM : IsDiscrete M) :
    tateProfinite M 0 ≅ (forgetTopModuleCat ℤ).obj (continuousCohomology 0 (discreteModel M)) :=
  tateProfiniteZeroIso K M hM ≪≫ (forgottenContCohomologyZeroIso.app M).symm ≪≫
    forgottenContCohomologyObjIso 0 M

section ZeroIsoAPI

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The forward map of `LocalField.tateProfiniteContinuousCohomologyZeroIso` is
`LocalField.tateProfiniteZeroIso` onto the ordinary invariants `M^{G_K}`, followed by the inverse
of CFT_clean's `H⁰_cont(G_K, -) ≅ (-)^{G_K}` (`ContinuousCohomology.forgottenContCohomologyZeroIso`)
and by `ContinuousCohomology.forgottenContCohomologyObjIso` (API lemma: consumers rewrite with it
instead of unfolding the definition). -/
-- blueprint: def:tateprofinite-contcoh-iso-zero
theorem tateProfiniteContinuousCohomologyZeroIso_hom (M : Rep ℤ G_K) [Finite M]
    (hM : IsDiscrete M) :
    (tateProfiniteContinuousCohomologyZeroIso K M hM).hom = (tateProfiniteZeroIso K M hM).hom ≫
      (forgottenContCohomologyZeroIso.app M).inv ≫ (forgottenContCohomologyObjIso 0 M).hom := by
  rw [tateProfiniteContinuousCohomologyZeroIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]

/-- **The degree-zero bridge is natural**: for a morphism `f : M ⟶ N` of finite discrete
`G_K`-modules, `LocalField.tateProfiniteContinuousCohomologyZeroIso` carries the map
`Ĥ⁰(G_K, f)` to the map `H⁰_cont(G_K, f)` induced by `f` on the discrete models. Each factor is
natural: `LocalField.tateProfiniteZeroIso` (`LocalField.tateProfiniteZeroIso_hom_naturality`),
and CFT_clean's natural isomorphisms `ContinuousCohomology.forgottenContCohomologyZeroIso` and
`ContinuousCohomology.forgottenContCohomologyNatIso`, the components of the latter being
`ContinuousCohomology.forgottenContCohomologyObjIso`. -/
-- blueprint: def:tateprofinite-contcoh-iso-zero
@[reassoc]
theorem tateProfiniteContinuousCohomologyZeroIso_naturality (M N : Rep ℤ G_K) [Finite M]
    [Finite N] (hM : IsDiscrete M) (hN : IsDiscrete N) (f : M ⟶ N) :
    tateProfiniteMap M N f 0 ≫ (tateProfiniteContinuousCohomologyZeroIso K N hN).hom =
      (tateProfiniteContinuousCohomologyZeroIso K M hM).hom ≫
        (forgetTopModuleCat ℤ).map ((functor ℤ G_K 0).map (discreteModelFunctor.map f)) := by
  have hsq : (Rep.invariantsFunctor ℤ G_K).map f ≫ (forgottenContCohomologyZeroIso.app N).inv ≫
        (forgottenContCohomologyObjIso 0 N).hom =
      (forgottenContCohomologyZeroIso.app M).inv ≫ (forgottenContCohomologyObjIso 0 M).hom ≫
        (forgetTopModuleCat ℤ).map ((functor ℤ G_K 0).map (discreteModelFunctor.map f)) := by
    rw [Iso.app_inv, Iso.app_inv, NatTrans.naturality_assoc, forgottenContCohomologyObjIso,
      forgottenContCohomologyObjIso, Iso.app_hom, Iso.app_hom, NatTrans.naturality,
      Functor.comp_map, Functor.comp_map]
  rw [tateProfiniteContinuousCohomologyZeroIso_hom, tateProfiniteContinuousCohomologyZeroIso_hom,
    Category.assoc, tateProfiniteZeroIso_hom_naturality_assoc K hM hN f, hsq, Category.assoc]

end ZeroIsoAPI

end LocalField
