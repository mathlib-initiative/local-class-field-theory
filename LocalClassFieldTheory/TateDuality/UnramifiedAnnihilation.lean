/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat
public import CFT.RepresentationTheory.Homological.ContCohomology.JointSurjectivity
public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem
public import LocalClassFieldTheory.InvariantMap.Basic
public import LocalClassFieldTheory.TateDuality.AbsoluteGaloisGroupDuality
public import LocalClassFieldTheory.Unramified.MaximalUnramified
public import LocalClassFieldTheory.UnitsCohomology.PowerQuotient
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Unramified classes annihilate each other under local Tate duality

For a nonarchimedean local field `F` with absolute Galois group `G_F = Aut(F̄/F)`, inertia subgroup
`I ≤ G_F` and a finite discrete `G_F`-module `A` with Cartier dual `A'`, the unramified classes
`H^i_nr(F, A') = im(H^i(G_F ⧸ I, A'^I) → H^i(G_F, A'))` and `H^{2-i}_nr(F, A)` annihilate each
other under local-cft's local Tate pairing `LocalField.localTatePairingSha`, for `0 ≤ i ≤ 2`
(`LocalField.localTatePairingSha_unramified_eq_zero`): the annihilation half of
Neukirch–Schmidt–Wingberg (7.2.15). Here `I` is the inertia subgroup
(`Field.absoluteGaloisGroup.inertiaSubgroup`), the preimage of the fixing subgroup of the maximal
unramified extension `Fⁿʳ`, and the unramified classes are those of NSW (7.2.14). It is what makes
the sum of the local pairings in the global Tate pairing of Poitou–Tate duality finite
(Neukirch–Schmidt–Wingberg VIII §6).

The proof is NSW's, read on the finite layers of the profinite Tate cohomology over
`G'_F = Gal(Fˢᵉᵖ/F)` through which local-cft defines the pairing:

* **the unramified classes come from finite unramified layers**: a class inflated from
  `G_F ⧸ I` is inflated from a finite layer of the profinite group `G_F ⧸ I`
  (`QuotientGroup.totallyDisconnectedSpace_of_isClosed`,
  `Field.absoluteGaloisGroup.isClosed_inertiaSubgroup`,
  `ContinuousCohomology.isDiscrete_toRep_relInvariants`,
  `ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology`), hence
  from the finite layer `G_F ⧸ V` of `G_F` for an open normal `V ⊇ I`
  (`ContinuousCohomology.continuousInf_comp_continuousInf`); local-cft's comparison of continuous
  cohomology over `G_F` with profinite Tate cohomology over `G'_F`
  (`LocalField.continuousCohomologyShaIso`) carries it to the image of the layer
  `H^n(G'_F ⧸ U, A^U)` for the corresponding `U ⊇ I'_F`
  (`ContinuousCohomology.continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom`,
  `LocalField.exists_continuousCohomologyShaIso_continuousInf_eq`,
  `LocalField.exists_continuousCohomologyCartierDualShaIso_continuousInf_eq`); the layer may be
  shrunk to one whose fixed field is the unramified extension `F_m` of some degree `m`
  (`LocalField.exists_le_fixedField_eq_unramifiedOfDegree`,
  `ContinuousCohomology.tateProfiniteι_hom_eq_of_le`);
* **on such a layer the pairing is the invariant of the finite-layer cup product** (CFT_clean's
  reflections `TateCohomology.dualityPairing_reflection`,
  `TateCohomology.dualityPairing₁_reflection`, `TateCohomology.dualityPairing₂_reflection`), and
  the finite-layer cup product factors through the map induced on Tate cohomology by the
  coefficient pairing `(A' ⊗ A)^U → C^U = F_Uˣ` (`ContinuousCohomology.profiniteLayerCup_eq_map`),
  whose values are roots of unity;
* **this map vanishes for an unramified layer**: a morphism into `F_Uˣ` with torsion values
  factors through the units `𝒪_{F_U}ˣ`
  (`LocalField.exists_integerUnitsRepIncl_eq_of_nsmul_eq_zero`, `Rep.exists_comp_eq_of_injective`),
  which are cohomologically trivial for `F_U / F` unramified (NSW (7.1.2)(i), local-cft's
  `LocalField.IsUnramified.tateTrivial_integerUnits`)
  (`LocalField.tateCohomologyFunctor_map_eq_zero_of_isUnramified`,
  `LocalField.profiniteLayerCup_eq_zero_of_isUnramified`).

## Main definitions

* `Field.absoluteGaloisGroup.inertiaSubgroup`: the inertia subgroup `I_F = Aut(F̄/Fⁿʳ)`.
* `OpenNormalSubgroup.comap`: the preimage of an open normal subgroup under a continuous
  homomorphism.
* `ContinuousCohomology.coeffInfInf`, `ContinuousCohomology.coeffInfTransport`: the coefficient
  maps comparing two inflations, along `G ↠ G ⧸ N ↠ (G ⧸ N) ⧸ W` and along an isomorphism of
  topological groups.
* `LocalField.integerUnitsRepHom`: the inclusion `𝒪_Lˣ ⊆ Lˣ` as a morphism of
  `Gal(L/K)`-representations.

## Main statements

* `ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology`: with discrete
  coefficients every class is inflated from a finite layer.
* `QuotientGroup.totallyDisconnectedSpace_of_isClosed`: the quotient of a profinite group by a
  closed normal subgroup is totally disconnected.
* `ContinuousCohomology.continuousInf_comp_continuousInf`: inflation from `(G ⧸ N) ⧸ W` through
  `G ⧸ N` is inflation from `G ⧸ V`, `V` the preimage of `W`.
* `ContinuousCohomology.continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom`: the
  transport of continuous cohomology along an isomorphism of topological groups carries inflation
  to inflation.
* `LocalField.tateCohomologyFunctor_map_eq_zero_of_isUnramified`: for a finite unramified layer, a
  morphism into the layer units with torsion values is zero on Tate cohomology.
* `LocalField.localTatePairingSha_unramified_eq_zero`: unramified classes annihilate each other
  under local Tate duality (NSW (7.2.15)).

## Implementation notes

The unramified subgroups are defined on Mathlib's continuous cohomology over `G_F = Aut(F̄/F)`,
while local-cft's pairing is CFT_clean's profinite duality pairing over `G'_F = Gal(Fˢᵉᵖ/F)`
read through `LocalField.continuousCohomologyShaIso`, which is the transport along
`Field.absoluteGaloisGroupEquivGalSepGeneral` followed by local-cft's comparison
`ContinuousCohomology.tateProfiniteContinuousCohomologyIso`. Both steps are single
`ContinuousCohomology.map`s, so their compatibility with inflation is `map_comp` and CFT_clean's
`map_congr` (as in CFT_clean's
`ContinuousCohomology.continuousInf_comp_continuousCohomologyTransport` for automorphisms), and the
comparison is CFT_clean's colimit coprojection
`ContinuousCohomology.tateProfiniteι` on finite layers
(`ContinuousCohomology.tateProfiniteι_comp_tateProfiniteContinuousCohomologyIso_hom`).

The inertia subgroup, its two lemmas and
`ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology` come verbatim from
global-class-field-theory (tasks gcft-402, gcft-404), where they are the inertia datum of the
unramified subgroups and the proof that a global class is unramified almost everywhere.

The statement is NSW's annihilation half of (7.2.15) without NSW's hypotheses (`A` unramified,
`#A` prime to the residue characteristic), which only the orthogonal-complement half needs: the
proof uses only that the coefficient pairing `A' ⊗ A → F̄ˣ` takes values in roots of unity. The
unconditional form is needed for global function fields of characteristic `p` with `p ∣ #A`, where
NSW's form applies at no place.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I §1
  (profinite groups), §2 (discrete modules, (1.2.5)), §5 (compatible pairs, inflation), Chapter VII
  §1 ((7.1.2): units of unramified extensions are cohomologically trivial) and §2 ((7.2.14),
  (7.2.15): unramified cohomology and its annihilation under local duality)

## Tags

local Tate duality, unramified cohomology, inertia group, inflation, cup product, units,
cohomologically trivial
-/

@[expose] public noncomputable section

open CategoryTheory IntermediateField MonoidalCategory Limits ContinuousCohomology

namespace QuotientGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G]

/-- **The quotient of a profinite group by a closed normal subgroup is totally disconnected**: for
`g ∉ N` there is an open normal subgroup `H` with `gH ∩ N = ∅`
(`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`), whose image in `G ⧸ N` is an open,
hence clopen, subgroup containing `1` but not the class of `g`; so the connected component of `1`
is `{1}`. With Mathlib's `CompactSpace (G ⧸ N)` it makes `G ⧸ N` profinite
(Neukirch–Schmidt–Wingberg I §1). -/
-- blueprint: thm:unramified-annihilation-sha
theorem totallyDisconnectedSpace_of_isClosed (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) : TotallyDisconnectedSpace (G ⧸ N) := by
  refine totallyDisconnectedSpace_iff_connectedComponent_one.2 ?_
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x hx => ?_⟩
  induction x using QuotientGroup.induction_on with | H g => ?_
  by_contra hg
  have hgN : g ∉ N := fun h => hg ((QuotientGroup.eq_one_iff g).2 h)
  -- an open normal subgroup `H` with `g H ∩ N = ∅`
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hN.isOpen_compl.preimage (continuous_const.mul continuous_id : Continuous fun h : G => g * h))
    (by simpa using hgN)
  -- the image of `H` in `G ⧸ N`, an open hence clopen subgroup containing `1`
  let H' : Subgroup (G ⧸ N) := (H : Subgroup G).map (QuotientGroup.mk' N)
  have hH'o : IsOpen (H' : Set (G ⧸ N)) := QuotientGroup.isOpenMap_coe _ H.isOpen
  obtain ⟨h, hh, he⟩ := Subgroup.mem_map.1 ((IsClopen.connectedComponent_subset
    ⟨H'.isClosed_of_isOpen hH'o, hH'o⟩ (Subgroup.one_mem H')) hx)
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq] at he
  have := hH (H.inv_mem hh)
  simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe] at this
  exact this (by simpa [mul_assoc] using ‹N.Normal›.conj_mem _ he h)

end QuotientGroup

namespace OpenNormalSubgroup

variable {G N : Type*} [Group G] [TopologicalSpace G] [Group N] [TopologicalSpace N]

/-- The preimage of an open normal subgroup `H ≤ N` under a continuous homomorphism `f : G → N`,
an open normal subgroup of `G` (`OpenSubgroup.comap` and `Subgroup.normal_comap`). -/
-- blueprint: thm:unramified-annihilation-sha
def comap (f : G →* N) (hf : Continuous f) (H : OpenNormalSubgroup N) : OpenNormalSubgroup G where
  toOpenSubgroup := H.toOpenSubgroup.comap f hf
  isNormal' := Subgroup.normal_comap (H := (H : Subgroup N)) f

/-- `g ∈ H.comap f hf` if and only if `f g ∈ H`. -/
-- blueprint: thm:unramified-annihilation-sha
@[simp]
theorem mem_comap {f : G →* N} {hf : Continuous f} {H : OpenNormalSubgroup N} {g : G} :
    g ∈ H.comap f hf ↔ f g ∈ H :=
  Iff.rfl

end OpenNormalSubgroup

namespace Rep

variable {k G : Type} [CommRing k] [Group G]

/-- **A morphism landing in the image of an injective morphism factors through it**: for
`ι : P ⟶ Q` injective and `f : X ⟶ Q` with `f(x) ∈ ι(P)` for every `x`, there is `g : X ⟶ P` with
`g ≫ ι = f` (the inverse of `P ≃ ι(P)` after the corestriction of `f`; it is equivariant as `ι`
is injective). -/
-- blueprint: thm:unramified-annihilation-sha
theorem exists_comp_eq_of_injective {X P Q : Rep k G} (ι : P ⟶ Q) (hι : Function.Injective ι.hom)
    (f : X ⟶ Q) (hf : ∀ x, f.hom x ∈ Set.range ι.hom) : ∃ g : X ⟶ P, g ≫ ι = f := by
  let i := ι.hom.toLinearMap
  have hmem (x : X) : f.hom x ∈ LinearMap.range i := hf x
  let e := LinearEquiv.ofInjective i hι
  have he (x : X) : ι.hom (e.symm ⟨f.hom x, hmem x⟩) = f.hom x :=
    LinearEquiv.ofInjective_symm_apply (f := i) (h := hι) ⟨f.hom x, hmem x⟩
  refine ⟨Rep.ofHom ⟨e.symm.toLinearMap ∘ₗ f.hom.toLinearMap.codRestrict _ hmem,
    fun g => LinearMap.ext fun x => hι ?_⟩, ?_⟩
  · exact (he _).trans ((Rep.hom_comm_apply f g x).trans
      ((congrArg (Q.ρ g) (he x)).symm.trans (Rep.hom_comm_apply ι g _).symm))
  · ext x
    exact he x

/-- If `n` kills the second factor `B`, it kills the tensor product `A ⊗ B` of representations
(`n • (a ⊗ b) = a ⊗ n • b`). -/
-- blueprint: thm:unramified-annihilation-sha
theorem tensor_nsmul_eq_zero_of_right {A B : Rep ℤ G} {n : ℕ} (hB : ∀ b : B, n • b = 0)
    (t : (A ⊗ B : Rep ℤ G)) : n • t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [← TensorProduct.tmul_smul, hB, TensorProduct.tmul_zero]
  | add s t hs ht => rw [smul_add, hs, ht, add_zero]

/-- If `n` kills the first factor `A`, it kills the tensor product `A ⊗ B` of representations
(`n • (a ⊗ b) = n • a ⊗ b`). -/
-- blueprint: thm:unramified-annihilation-sha
theorem tensor_nsmul_eq_zero_of_left {A B : Rep ℤ G} {n : ℕ} (hA : ∀ a : A, n • a = 0)
    (t : (A ⊗ B : Rep ℤ G)) : n • t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [TensorProduct.smul_tmul', hA, TensorProduct.zero_tmul]
  | add s t hs ht => rw [smul_add, hs, ht, add_zero]

end Rep

namespace ContinuousCohomology

section Invariants

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G] [TopologicalSpace G]

/-- **The invariants of a discrete module are discrete**: for a normal subgroup `N` and a
topological `G`-module `X` with open stabilisers, the `G ⧸ N`-module `X^N` has open stabilisers:
the preimage in `G` of the stabiliser of `x ∈ X^N` is the stabiliser of `x` in `X`, and
`G → G ⧸ N` is a quotient map (Neukirch–Schmidt–Wingberg I §2). -/
-- blueprint: thm:unramified-annihilation-sha
theorem isDiscrete_toRep_relInvariants (X : TopRep.{u} k G) (hX : IsDiscrete (TopRep.toRep X))
    (N : Subgroup G) [N.Normal] :
    IsDiscrete (TopRep.toRep ((TopRep.relInvariantsFunctor k N).obj X)) := by
  intro x
  refine (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.1 ?_
  have h : (QuotientGroup.mk : G → G ⧸ N) ⁻¹'
      {q | (TopRep.toRep ((TopRep.relInvariantsFunctor k N).obj X)).ρ q x = x} =
      {g | (TopRep.toRep X).ρ g x.val = x.val} :=
    Set.ext fun _ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [h]
  exact hX x.val

/-- The coefficient map comparing the inflation from `(G ⧸ N) ⧸ W` through `G ⧸ N` with the
inflation from `G ⧸ V`, `V ≤ G` the preimage of the normal subgroup `W ≤ G ⧸ N`: the inclusion
`(X^N)^W ⊆ X^V`, a morphism of `G ⧸ V`-representations from the restriction of `(X^N)^W` along
`G ⧸ V → (G ⧸ N) ⧸ W` (the identity on elements). -/
-- blueprint: thm:unramified-annihilation-sha
def coeffInfInf (X : TopRep.{u} k G) (N : Subgroup G) [N.Normal] (W : Subgroup (G ⧸ N))
    [W.Normal] :
    TopRep.res (QuotientTopGroup.map (W.comap (QuotientGroup.mk' N)) W (QuotientTopGroup.mk N)
        le_rfl)
      ((TopRep.relInvariantsFunctor k W).obj ((TopRep.relInvariantsFunctor k N).obj X)) ⟶
      (TopRep.relInvariantsFunctor k (W.comap (QuotientGroup.mk' N))).obj X :=
  TopRep.ofHom ⟨((Submodule.subtypeL _).comp (Submodule.subtypeL _)).codRestrict _
      fun x g hg => congrArg Subtype.val (x.property (QuotientGroup.mk' N g) hg),
    fun g => QuotientGroup.induction_on g fun _ => rfl⟩

variable [IsTopologicalGroup G]

/-- **Inflation is transitive**: for a normal subgroup `N ≤ G` and a normal subgroup `W ≤ G ⧸ N`
with preimage `V ≤ G`, the inflation from `(G ⧸ N) ⧸ W` to `G ⧸ N` followed by the inflation from
`G ⧸ N` to `G` is the map along `G ⧸ V → (G ⧸ N) ⧸ W` (with `(X^N)^W ⊆ X^V`,
`ContinuousCohomology.coeffInfInf`) followed by the inflation from `G ⧸ V`: both are the map on
continuous cohomology of `G → (G ⧸ N) ⧸ W` with `(X^N)^W ⊆ X` (`map_comp`, CFT_clean's
`map_congr`). (Neukirch–Schmidt–Wingberg I §5: functoriality of compatible pairs.) -/
-- blueprint: thm:unramified-annihilation-sha
theorem continuousInf_comp_continuousInf (X : TopRep.{u} k G) (N : Subgroup G) [N.Normal]
    (W : Subgroup (G ⧸ N)) [W.Normal] (n : ℕ) :
    continuousInf ((TopRep.relInvariantsFunctor k N).obj X) n W ≫ continuousInf X n N =
      map (QuotientTopGroup.map (W.comap (QuotientGroup.mk' N)) W (QuotientTopGroup.mk N) le_rfl)
          (coeffInfInf X N W) n ≫
        continuousInf X n (W.comap (QuotientGroup.mk' N)) :=
  (map_comp _ _ _ _ n).symm.trans
    ((map_congr (by ext; rfl) (by ext; rfl) n).trans (map_comp _ _ _ _ n))

end Invariants

section Discrete

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **With discrete coefficients every class is inflated from a finite layer** (NSW (1.2.5),
elementwise): for a profinite group `G` and a topological `G`-representation `X` with the discrete
topology and open stabilisers (`ContinuousCohomology.IsDiscrete`), every `ξ ∈ Hⁿ_cont(G, X)` is the
inflation `continuousInf X n U ξ_U` of a class `ξ_U ∈ Hⁿ_cont(G ⧸ U, X^U)` for an open normal
subgroup `U`. This is CFT_clean's `ContinuousCohomology.exists_layer_continuousInf_eq`, stated for
the discrete model of the underlying representation, transported along the identity of the carrier
(continuous both ways, both topologies being discrete) by the naturality of inflation. -/
-- blueprint: thm:unramified-annihilation-sha
theorem exists_layer_continuousInf_eq_of_discreteTopology (X : TopRep.{u} k G)
    [DiscreteTopology X] (hX : IsDiscrete (TopRep.toRep X)) (n : ℕ)
    (ξ : continuousCohomology n X) :
    ∃ (U : OpenNormalSubgroup G) (ξU : continuousCohomology n
      ((TopRep.relInvariantsFunctor k (U : Subgroup G)).obj X)),
        (continuousInf X n (U : Subgroup G)).hom ξU = ξ := by
  -- `X` and the discrete model `B` of its underlying representation, through the identity
  let B := discreteModel (TopRep.toRep X)
  let e : X ⟶ B := ConcreteCategory.ofHom ⟨⟨LinearMap.id, continuous_of_discreteTopology⟩,
    fun _ => rfl⟩
  let e' : B ⟶ X := ConcreteCategory.ofHom ⟨⟨LinearMap.id, continuous_of_discreteTopology⟩,
    fun _ => rfl⟩
  have hee : map (X := X) (ContinuousMonoidHom.id G) e n ≫
      map (X := B) (ContinuousMonoidHom.id G) e' n = 𝟙 _ := by
    rw [← map_id X n]
    exact (map_comp _ _ _ _ n).symm.trans (map_congr (by ext; rfl) (by ext; rfl) n)
  -- CFT_clean's joint surjectivity of the inflations for the discrete model
  obtain ⟨U, ξU, hξU⟩ := exists_layer_continuousInf_eq (TopRep.toRep X) hX n
    ((map (X := X) (ContinuousMonoidHom.id G) e n).hom ξ)
  let f : (TopRep.relInvariantsFunctor k (U : Subgroup G)).obj B ⟶
      (TopRep.relInvariantsFunctor k (U : Subgroup G)).obj X :=
    (TopRep.relInvariantsFunctor k (U : Subgroup G)).map e'
  have hnat : map (X := (TopRep.relInvariantsFunctor k (U : Subgroup G)).obj B)
      (ContinuousMonoidHom.id (G ⧸ (U : Subgroup G))) f n ≫ continuousInf X n (U : Subgroup G) =
      continuousInf B n (U : Subgroup G) ≫ map (X := B) (ContinuousMonoidHom.id G) e' n :=
    (map_comp _ _ _ _ n).symm.trans
      ((map_congr (by ext; rfl) (by ext; rfl) n).trans (map_comp _ _ _ _ n))
  refine ⟨U, (map (X := (TopRep.relInvariantsFunctor k (U : Subgroup G)).obj B)
    (ContinuousMonoidHom.id (G ⧸ (U : Subgroup G))) f n).hom ξU, ?_⟩
  have h1 := congr($hnat |>.hom ξU)
  have h2 := congr($hee |>.hom ξ)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, TopModuleCat.hom_id,
    ContinuousLinearMap.id_apply] at h1 h2
  rw [h1, hξU, h2]

end Discrete

section Transport

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup Q]

/-- The coefficient map comparing inflation with the transport of continuous cohomology along an
isomorphism of topological groups `φ : P ≃ₜ* Q`: for normal subgroups `V ≤ P`, `U ≤ Q` with
`φ⁻¹(U) ⊆ V`, the inclusion `A^V ⊆ B^U` of the `V`-invariants of the topological `P`-module `A`
(with the discrete topology) into the `U`-invariants of the discrete model `B` of the `Q`-module
`A ∘ φ⁻¹`, a morphism of `Q ⧸ U`-representations along `Q ⧸ U → P ⧸ V` (the identity on
elements). -/
-- blueprint: thm:unramified-annihilation-sha
def coeffInfTransport (φ : P ≃ₜ* Q) (A : TopRep.{u} k P) [DiscreteTopology A] (V : Subgroup P)
    [V.Normal] (U : Subgroup Q) [U.Normal] (h : U ≤ V.comap (contHom φ.symm)) :
    TopRep.res (QuotientTopGroup.map U V (contHom φ.symm) h)
        ((TopRep.relInvariantsFunctor k V).obj A) ⟶
      (TopRep.relInvariantsFunctor k U).obj
        (discreteModel (Rep.res φ.symm.toMulEquiv.toMonoidHom (TopRep.toRep A))) :=
  TopRep.ofHom ⟨⟨LinearMap.codRestrict _ (Submodule.subtype _) fun x _ hu => x.property _ (h hu),
      continuous_of_discreteTopology⟩,
    fun g => QuotientGroup.induction_on g fun _ => rfl⟩

/-- Local-cft's transport `ContinuousCohomology.continuousCohomologyTransportDiscreteModel` along
`φ : P ≃ₜ* Q` is a single map on continuous cohomology, along `φ⁻¹` (the definition of CFT_clean's
`ContinuousCohomology.continuousCohomologyTransport`, by `rfl`). -/
-- blueprint: thm:unramified-annihilation-sha
theorem continuousCohomologyTransportDiscreteModel_hom_eq_map (φ : P ≃ₜ* Q) (A : TopRep.{u} k P)
    [DiscreteTopology A] (n : ℕ) :
    (continuousCohomologyTransportDiscreteModel φ A n).hom =
      map (contHom φ.symm) ((TopRep.resFunctor ((contHom φ.symm : Q →ₜ* P) : Q →* P)).map
          (isoResDiscreteModel φ A).hom ≫ (continuousCohomologyResRoundTrip φ _).hom) n :=
  rfl

/-- **The transport along an isomorphism of topological groups carries inflation to inflation**:
for `φ : P ≃ₜ* Q`, normal subgroups `V ≤ P`, `U ≤ Q` with `φ⁻¹(U) ⊆ V` and a topological `P`-module
`A` with the discrete topology, the inflation from `P ⧸ V` followed by local-cft's transport
`ContinuousCohomology.continuousCohomologyTransportDiscreteModel` is the map along
`Q ⧸ U → P ⧸ V` (with `A^V ⊆ B^U`, `ContinuousCohomology.coeffInfTransport`) followed by the
inflation from `Q ⧸ U` of the discrete model `B` of `A ∘ φ⁻¹`: both are single maps on continuous
cohomology (`ContinuousCohomology.continuousCohomologyTransportDiscreteModel_hom_eq_map`), merged
by `map_comp` and compared by CFT_clean's `map_congr`. CFT_clean's
`ContinuousCohomology.continuousInf_comp_continuousCohomologyTransport` is the case of an
automorphism. (Neukirch–Schmidt–Wingberg I §5.) -/
-- blueprint: thm:unramified-annihilation-sha
theorem continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom (φ : P ≃ₜ* Q)
    (A : TopRep.{u} k P) [DiscreteTopology A] (V : Subgroup P) [V.Normal] (U : Subgroup Q)
    [U.Normal] (h : U ≤ V.comap (contHom φ.symm)) (n : ℕ) :
    continuousInf A n V ≫ (continuousCohomologyTransportDiscreteModel φ A n).hom =
      map (QuotientTopGroup.map U V (contHom φ.symm) h) (coeffInfTransport φ A V U h) n ≫
        continuousInf (discreteModel (Rep.res φ.symm.toMulEquiv.toMonoidHom (TopRep.toRep A)))
          n U := by
  rw [continuousCohomologyTransportDiscreteModel_hom_eq_map]
  exact (map_comp _ _ _ _ n).symm.trans
    ((map_congr (by ext; rfl) (by ext; rfl) n).trans (map_comp _ _ _ _ n))

end Transport

section Layers

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- **A class on a finite layer is the class of its inflation to a smaller layer**: for open
normal subgroups `V ≤ U` of a compact group `G` and `n ≥ 1`, CFT_clean's coprojection
`ContinuousCohomology.tateProfiniteι` of `ζ ∈ Hⁿ(G ⧸ U, A^U)` into `Ĥⁿ(G, A)` is that of its
inflation to `Hⁿ(G ⧸ V, A^V)` (the cocone condition `colimit.w` of the finite-layer system).
(Neukirch–Schmidt–Wingberg I §2.) -/
-- blueprint: thm:unramified-annihilation-sha
theorem tateProfiniteι_hom_eq_of_le (A : Rep k G) (n : ℤ) (hn : ¬ n ≤ 0)
    {U V : OpenNormalSubgroup G} (h : V ≤ U)
    (ζ : groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n.toNat) :
    (tateProfiniteι A n hn U).hom ζ = (tateProfiniteι A n hn V).hom
      ((inflationMap (A := A) (show (V : Subgroup G) ≤ U from h) n.toNat).hom ζ) := by
  have hw := colimit.w_assoc (finiteLayerSystem A n.toNat) (homOfLE h).op
    (eqToHom (tateProfinite_of_pos A n hn).symm)
  have h2 := congr($hw |>.hom ζ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2.symm

/-- The degree cast `Ĥᵃ(G, A) = Ĥᵇ(G, A)` along `a = b` carries the class of a finite-layer class
`ζ ∈ Hᵃ(G ⧸ V, A^V)` to the class of `ζ` cast to degree `b`. -/
-- blueprint: thm:unramified-annihilation-sha
theorem eqToHom_tateProfiniteι (N : Rep k G) {a b : ℤ} (h : a = b) (ha : ¬ a ≤ 0)
    (hb : ¬ b ≤ 0) (V : OpenNormalSubgroup G)
    (ζ : groupCohomology (Rep.quotientToInvariants N (V : Subgroup G)) a.toNat) :
    (eqToHom (congrArg (tateProfinite N) h)).hom ((tateProfiniteι N a ha V).hom ζ) =
      (tateProfiniteι N b hb V).hom
        ((eqToHom (congrArg (fun d : ℤ =>
          groupCohomology (Rep.quotientToInvariants N (V : Subgroup G)) d.toNat) h)).hom ζ) := by
  subst h
  rfl

end Layers

end ContinuousCohomology

namespace Field.absoluteGaloisGroup

section Inertia

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The **inertia subgroup** `I_K = Aut(K̄/Kⁿʳ)` of the absolute Galois group `G_K = Aut(K̄/K)` of a
nonarchimedean local field `K`: the automorphisms of `K̄` over `K` fixing the maximal unramified
extension `Kⁿʳ` of `K` pointwise (`Field.absoluteGaloisGroup.mem_inertiaSubgroup_iff`). This is the
inertia group `T = G(K̄|Kⁿʳ)` of Neukirch–Schmidt–Wingberg (Chapter VII), and `G_K ⧸ I_K`, the
Galois group of `Kⁿʳ / K`, is the unramified quotient. It is defined as the preimage, under
local-cft's restriction isomorphism `Aut(K̄/K) → Gal(Kˢᵉᵖ/K)`
(`Field.absoluteGaloisGroup.restrictSeparableClosure`), of the fixing subgroup of local-cft's
maximal unramified extension `Kⁿʳ = LocalField.maximalUnramified K Kˢᵉᵖ`. Deviation from NSW: `K̄`
is Mathlib's algebraic closure, not the separable closure; the restriction isomorphism identifies
the two absolute Galois groups. -/
-- blueprint: def:inertia-subgroup-sha
def inertiaSubgroup : Subgroup (absoluteGaloisGroup K) :=
  (LocalField.maximalUnramified K (SeparableClosure K)).fixingSubgroup.comap
    (restrictSeparableClosure K : absoluteGaloisGroup K →* Gal(SeparableClosure K/K))

/-- An automorphism `σ` of `K̄` over `K` lies in the inertia subgroup if and only if it fixes the
maximal unramified extension `Kⁿʳ ⊆ Kˢᵉᵖ ⊆ K̄` pointwise. -/
-- blueprint: def:inertia-subgroup-sha
theorem mem_inertiaSubgroup_iff (σ : Gal(AlgebraicClosure K/K)) :
    σ ∈ inertiaSubgroup K ↔ ∀ x ∈ LocalField.maximalUnramified K (SeparableClosure K),
      σ (x : AlgebraicClosure K) = x := by
  refine Subgroup.mem_comap.trans <|
    (IntermediateField.mem_fixingSubgroup_iff _ _).trans <| forall₂_congr fun x _ => ?_
  rw [Subtype.ext_iff]
  exact Eq.congr_left (AlgEquiv.restrictNormalHom_apply _ σ x)

/-- The inertia subgroup is normal: `Kⁿʳ / K` is Galois (`LocalField.isGalois_maximalUnramified`),
so its fixing subgroup is normal in `Gal(Kˢᵉᵖ/K)` (`InfiniteGalois.normal_iff_isGalois`), and so is
its preimage in `Aut(K̄/K)`. -/
-- blueprint: def:inertia-subgroup-sha
instance instNormalInertiaSubgroup : (inertiaSubgroup K).Normal :=
  haveI := (InfiniteGalois.normal_iff_isGalois _).2
    (LocalField.isGalois_maximalUnramified K (SeparableClosure K))
  Subgroup.normal_comap _

end Inertia

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The inertia subgroup is closed**: it is the preimage, under the isomorphism of topological
groups `Aut(F̄/F) ≃ₜ* Gal(Fˢᵉᵖ/F)` (`Field.absoluteGaloisGroupEquivGalSepGeneral`), of the fixing
subgroup of the maximal unramified extension, which is closed in the Krull topology
(`InfiniteGalois.fixingSubgroup_isClosed`). So `G_F ⧸ I_F` is a profinite group
(Neukirch–Schmidt–Wingberg Chapter VII, the Galois group of `Fⁿʳ / F`). -/
-- blueprint: def:inertia-subgroup-sha
theorem isClosed_inertiaSubgroup :
    IsClosed (inertiaSubgroup F : Set (absoluteGaloisGroup F)) := by
  have h : (inertiaSubgroup F : Set (absoluteGaloisGroup F)) =
      absoluteGaloisGroupEquivGalSepGeneral F ⁻¹'
        ((LocalField.maximalUnramified F (SeparableClosure F)).fixingSubgroup :
          Set Gal(SeparableClosure F/F)) := by
    ext σ
    simp only [SetLike.mem_coe, Set.mem_preimage, absoluteGaloisGroupEquivGalSepGeneral_apply]
    rfl
  rw [h]
  exact (InfiniteGalois.fixingSubgroup_isClosed _).preimage
    (absoluteGaloisGroupEquivGalSepGeneral F).continuous

end Field.absoluteGaloisGroup

namespace LocalField

section IntegerUnits

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- The inclusion `𝒪_Lˣ ⊆ Lˣ` of local-cft's `LocalField.integerUnitsRepIncl`, as a morphism of
`Gal(L/K)`-representations from `LocalField.integerUnitsRep` to `Lˣ`
(`LocalField.integerUnitsRepIncl_ρ_apply`). -/
-- blueprint: thm:unramified-annihilation-sha
def integerUnitsRepHom : integerUnitsRep K L ⟶ Rep.ofAlgebraAutOnUnits K L :=
  ConcreteCategory.ofHom (C := Rep ℤ Gal(L/K))
    ⟨(integerUnitsRepIncl K L).toIntLinearMap, fun σ => LinearMap.ext fun u =>
      integerUnitsRepIncl_ρ_apply K L σ u⟩

/-- `LocalField.integerUnitsRepHom` is local-cft's `LocalField.integerUnitsRepIncl` on
elements. -/
-- blueprint: thm:unramified-annihilation-sha
theorem integerUnitsRepHom_hom_apply (u : integerUnitsRep K L) :
    (integerUnitsRepHom K L).hom u = integerUnitsRepIncl K L u :=
  rfl

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- **Roots of unity are units**: an element of `Lˣ` killed by some `n ≠ 0` (a root of unity) is a
unit of `𝒪_L`: its valuation is killed by `n` in `ℤ`, so it is `0`
(`LocalField.exists_integerUnitsRepIncl_eq`). -/
-- blueprint: thm:unramified-annihilation-sha
theorem exists_integerUnitsRepIncl_eq_of_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0)
    {x : Rep.ofAlgebraAutOnUnits K L} (hx : n • x = 0) :
    ∃ u, integerUnitsRepIncl K L u = x := by
  refine exists_integerUnitsRepIncl_eq K L ?_
  have h : n • unitsAutRepVal K L x = 0 := by rw [← map_nsmul, hx, map_zero]
  exact (smul_eq_zero.1 h).resolve_left hn

end IntegerUnits

section Vanishing

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **On an unramified layer, a morphism into the units with torsion values is zero on Tate
cohomology**: for an open normal subgroup `U ≤ Gal(Fˢᵉᵖ/F)` whose fixed field `F_U` is unramified
over `F` (for its local-field structure), a `G ⧸ U`-module `X` killed by some `n ≠ 0` and a
morphism `f : X ⟶ C^U` into the layer coefficients `C^U = F_Uˣ`, the map
`Ĥᵈ(G ⧸ U, X) → Ĥᵈ(G ⧸ U, C^U)` is zero in every degree `d`. The values of `f` are roots of unity,
which are units of `𝒪_{F_U}` (`LocalField.exists_integerUnitsRepIncl_eq_of_nsmul_eq_zero`), so `f`
factors through the units `𝒪_{F_U}ˣ ⊆ F_Uˣ = C^U` (local-cft's `SeparableClosure.quotientUnitsHom`,
`Rep.exists_comp_eq_of_injective`), which are cohomologically trivial for `F_U / F` unramified
(Neukirch–Schmidt–Wingberg (7.1.2)(i), local-cft's
`LocalField.IsUnramified.tateTrivial_integerUnits`, transported along `G ⧸ U ≃* Gal(F_U/F)`). -/
-- blueprint: thm:unramified-annihilation-sha
theorem tateCohomologyFunctor_map_eq_zero_of_isUnramified
    (U : OpenNormalSubgroup Gal(SeparableClosure F/F))
    [ValuativeRel (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
    [TopologicalSpace (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
    [IsNonarchimedeanLocalField (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
    [ValuativeExtension F (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
    (hU : IsUnramified F (fixedField (U : Subgroup Gal(SeparableClosure F/F))))
    {X : Rep ℤ (Gal(SeparableClosure F/F) ⧸ (U : Subgroup Gal(SeparableClosure F/F)))}
    {n : ℕ} (hn : n ≠ 0) (hX : ∀ x : X, n • x = 0)
    (f : X ⟶ Rep.quotientToInvariants (SeparableClosure.unitsRep F)
      (U : Subgroup Gal(SeparableClosure F/F))) (d : ℤ) :
    (tateCohomologyFunctor d).map f = 0 := by
  have := SeparableClosure.finiteDimensional_fixedField F U.toOpenSubgroup
  have := SeparableClosure.isGalois_fixedField F U
  let φU := InfiniteGalois.normalAutEquivQuotient
    (⟨(U : Subgroup Gal(SeparableClosure F/F)), U.toOpenSubgroup.isClosed⟩ :
      ClosedSubgroup Gal(SeparableClosure F/F))
  -- the units `𝒪_{F_U}ˣ ⊆ F_Uˣ = C^U`
  let ι := (Rep.resFunctor φU.toMonoidHom).map (integerUnitsRepHom F
      (fixedField (U : Subgroup Gal(SeparableClosure F/F)))) ≫
    SeparableClosure.quotientUnitsHom F U
  have hι : Function.Injective ι.hom := fun u v h =>
    integerUnitsRepIncl_injective F _ ((SeparableClosure.bijective_quotientUnitsHom F U).1 h)
  -- the values of `f` are roots of unity, hence units
  have hrange (x : X) : f.hom x ∈ Set.range ι.hom := by
    obtain ⟨w, hw⟩ := (SeparableClosure.bijective_quotientUnitsHom F U).2 (f.hom x)
    have hw0 : n • w = 0 := (SeparableClosure.bijective_quotientUnitsHom F U).1 (by
      rw [map_nsmul, hw, ← map_nsmul, hX, map_zero, map_zero])
    obtain ⟨u, hu⟩ := exists_integerUnitsRepIncl_eq_of_nsmul_eq_zero F _ hn hw0
    exact ⟨u, (congrArg (SeparableClosure.quotientUnitsHom F U).hom hu).trans hw⟩
  obtain ⟨g, rfl⟩ := Rep.exists_comp_eq_of_injective ι hι f hrange
  -- the units are cohomologically trivial
  have hZ := TateCohomology.isZero_tateCohomology_of_tateTrivial
    ((IsUnramified.tateTrivial_integerUnits F _ hU).of_iso_res φU.toMonoidHom φU.injective
      (Iso.refl _)) d
  rw [Functor.map_comp, hZ.eq_zero_of_tgt ((tateCohomologyFunctor d).map g), zero_comp]

/-- **On an unramified layer the finite-layer cup product into the units vanishes**: for an open
normal subgroup `U ≤ Gal(Fˢᵉᵖ/F)` with `F_U / F` unramified and a pairing `φ : A ⊗ B ⟶ C_F` of
`Gal(Fˢᵉᵖ/F)`-modules with `A ⊗ B` killed by some `n ≠ 0`, CFT_clean's finite-layer cup product
`ContinuousCohomology.profiniteLayerCup` at `U` is zero. It factors through the map induced on
Tate cohomology by the coefficient map `(A ⊗ B)^U → C^U` of `φ`
(`ContinuousCohomology.profiniteLayerCup_eq_map`), which is zero
(`LocalField.tateCohomologyFunctor_map_eq_zero_of_isUnramified`). This is the vanishing
`H²(Γ, Õˣ) = 0` in the proof of Neukirch–Schmidt–Wingberg (7.2.15), on a finite layer. -/
-- blueprint: thm:unramified-annihilation-sha
theorem profiniteLayerCup_eq_zero_of_isUnramified
    (U : OpenNormalSubgroup Gal(SeparableClosure F/F))
    [ValuativeRel (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
    [TopologicalSpace (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
    [IsNonarchimedeanLocalField (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
    [ValuativeExtension F (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
    (hU : IsUnramified F (fixedField (U : Subgroup Gal(SeparableClosure F/F))))
    (A B : Rep ℤ Gal(SeparableClosure F/F)) (φ : A ⊗ B ⟶ SeparableClosure.unitsRep F)
    {n : ℕ} (hn : n ≠ 0) (hAB : ∀ t : (A ⊗ B : Rep ℤ Gal(SeparableClosure F/F)), n • t = 0)
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) :
    profiniteLayerCup A B (SeparableClosure.unitsRep F) φ i m hm hq U = 0 := by
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  rw [profiniteLayerCup_eq_map, tateCohomologyFunctor_map_eq_zero_of_isUnramified U hU
    (X := Rep.quotientToInvariants (A ⊗ B) (U : Subgroup Gal(SeparableClosure F/F))) hn
    (fun t => Subtype.ext (hAB t.val)) _ (i + m)]
  simp only [zero_comp, comp_zero]

variable (U : OpenNormalSubgroup Gal(SeparableClosure F/F))
  [ValuativeRel (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
  [TopologicalSpace (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
  [IsNonarchimedeanLocalField (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
  [ValuativeExtension F (fixedField (U : Subgroup Gal(SeparableClosure F/F)))]
  (B : Rep ℤ Gal(SeparableClosure F/F)) [Finite B]

/-- **The local Tate pairing kills an unramified class of degree `2 - i ≥ 2`**: for `i ≤ 0`, an open
normal subgroup `U ≤ Gal(Fˢᵉᵖ/F)` with `F_U / F` unramified and a finite `Gal(Fˢᵉᵖ/F)`-module `B`,
local-cft's local Tate pairing `LocalField.localTatePairing` vanishes on `Ĥⁱ(G, B') × ` the image of
`H^{2-i}(G ⧸ U, B^U)`. It is CFT_clean's `TateCohomology.dualityPairing`, which on such a class is
the invariant of the finite-layer cup product (`TateCohomology.dualityPairing_reflection`), zero
by `LocalField.profiniteLayerCup_eq_zero_of_isUnramified`, `B' ⊗ B` being killed by `#B`
(Neukirch–Schmidt–Wingberg (7.2.15)). -/
-- blueprint: thm:unramified-annihilation-sha
theorem localTatePairing_eq_zero_of_isUnramified_of_nonpos
    (hU : IsUnramified F (fixedField (U : Subgroup Gal(SeparableClosure F/F))))
    {i : ℤ} (hi : i ≤ 0) (x : tateProfinite (cartierDual F B) i)
    (yU : groupCohomology (Rep.quotientToInvariants B (U : Subgroup Gal(SeparableClosure F/F)))
      (2 - i).toNat) :
    localTatePairing F B i x ((tateProfiniteι B (2 - i) (by omega) U).hom yU) = 0 := by
  rw [localTatePairing_of_nonpos F B hi, TateCohomology.dualityPairing_reflection,
    TateCohomology.finiteLayerDualityPairing_apply,
    profiniteLayerCup_eq_zero_of_isUnramified U hU
      (TateCohomology.homRep B (SeparableClosure.unitsRep F)) B
      (groupCohomology.evalPairing B (SeparableClosure.unitsRep F)) Nat.card_pos.ne'
      (Rep.tensor_nsmul_eq_zero_of_right fun b : B => card_nsmul_eq_zero')]
  simp

/-- **The local Tate pairing kills an unramified class of degree `i ≥ 2`**: for `2 ≤ i`, an open
normal subgroup `U ≤ Gal(Fˢᵉᵖ/F)` with `F_U / F` unramified and a finite `Gal(Fˢᵉᵖ/F)`-module `B`,
local-cft's local Tate pairing vanishes on the image of `Hⁱ(G ⧸ U, B'^U)` `× Ĥ^{2-i}(G, B)`. It is
CFT_clean's `TateCohomology.dualityPairing₂`, which on such a class is (up to sign) the invariant
of the finite-layer cup product (`TateCohomology.dualityPairing₂_reflection`), zero by
`LocalField.profiniteLayerCup_eq_zero_of_isUnramified` (Neukirch–Schmidt–Wingberg (7.2.15)). -/
-- blueprint: thm:unramified-annihilation-sha
theorem localTatePairing_eq_zero_of_isUnramified_of_two_le
    (hU : IsUnramified F (fixedField (U : Subgroup Gal(SeparableClosure F/F))))
    {i : ℤ} (hi : 2 ≤ i)
    (xU : groupCohomology (Rep.quotientToInvariants (cartierDual F B)
      (U : Subgroup Gal(SeparableClosure F/F))) i.toNat)
    (y : tateProfinite B (2 - i)) :
    localTatePairing F B i ((tateProfiniteι (cartierDual F B) i (by omega) U).hom xU) y = 0 := by
  rw [localTatePairing_of_two_le F B hi, TateCohomology.dualityPairing₂_reflection,
    TateCohomology.finiteLayerDualityPairing₂_apply,
    profiniteLayerCup_eq_zero_of_isUnramified U hU _ _ _ Nat.card_pos.ne'
      (Rep.tensor_nsmul_eq_zero_of_left fun b : B => card_nsmul_eq_zero')]
  simp

/-- **The local Tate pairing kills two unramified classes of degree `1`**: for an open normal
subgroup `U ≤ Gal(Fˢᵉᵖ/F)` with `F_U / F` unramified and a finite `Gal(Fˢᵉᵖ/F)`-module `B`,
local-cft's local Tate pairing in degree `1` vanishes on the images of `H¹(G ⧸ U, B'^U)` and
`H¹(G ⧸ U, B^U)`. It is CFT_clean's `TateCohomology.dualityPairing₁`, which on such classes is the
invariant of the finite-layer cup product (`TateCohomology.dualityPairing₁_reflection`), zero by
`LocalField.profiniteLayerCup_eq_zero_of_isUnramified` (Neukirch–Schmidt–Wingberg (7.2.15)). -/
-- blueprint: thm:unramified-annihilation-sha
theorem localTatePairing_eq_zero_of_isUnramified_of_eq_one
    (hU : IsUnramified F (fixedField (U : Subgroup Gal(SeparableClosure F/F))))
    {i : ℤ} (hi : i = 1)
    (xU : groupCohomology (Rep.quotientToInvariants (cartierDual F B)
      (U : Subgroup Gal(SeparableClosure F/F))) i.toNat)
    (yU : groupCohomology (Rep.quotientToInvariants B (U : Subgroup Gal(SeparableClosure F/F)))
      (2 - i).toNat) :
    localTatePairing F B i ((tateProfiniteι (cartierDual F B) i (by omega) U).hom xU)
      ((tateProfiniteι B (2 - i) (by omega) U).hom yU) = 0 := by
  rw [localTatePairing_of_eq_one F B hi, eqToHom_tateProfiniteι _ hi _ (by omega),
    eqToHom_tateProfiniteι _ (show 2 - i = 1 by omega) _ (by omega),
    TateCohomology.dualityPairing₁_reflection, TateCohomology.finiteLayerDualityPairing₁_apply]
  unfold profiniteLayerCupPos
  rw [profiniteLayerCup_eq_zero_of_isUnramified U hU
      (TateCohomology.homRep B (SeparableClosure.unitsRep F)) B
      (groupCohomology.evalPairing B (SeparableClosure.unitsRep F)) Nat.card_pos.ne'
      (Rep.tensor_nsmul_eq_zero_of_right fun b : B => card_nsmul_eq_zero')]
  simp

end Vanishing

section Unramified

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Local-cft's `LocalField.continuousCohomologyShaIso` in degree `n + 1` is the transport along
`Aut(F̄/F) ≃ₜ* Gal(Fˢᵉᵖ/F)` followed by the inverse of local-cft's comparison
`ContinuousCohomology.tateProfiniteContinuousCohomologyIso` (its definition, by `rfl`). -/
-- blueprint: thm:unramified-annihilation-sha
theorem continuousCohomologyShaIso_succ_hom (M : TopRep ℤ (Field.absoluteGaloisGroup F))
    [Finite M] [DiscreteTopology M] (hM : IsDiscrete (TopRep.toRep M)) (n : ℕ) :
    (continuousCohomologyShaIso F M hM (n + 1)).hom =
      (forgetTopModuleCat ℤ).map (continuousCohomologyTransportDiscreteModel
          (Field.absoluteGaloisGroupEquivGalSepGeneral F) M (n + 1)).hom ≫
        (tateProfiniteContinuousCohomologyIso (Field.absoluteGaloisGroup.resGalSep F M)
          (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral F).symm
            hM) ((n + 1 : ℕ) : ℤ) (by omega)).inv :=
  rfl

/-- **Unramified classes come from finite unramified layers**: for a finite discrete
`Aut(F̄/F)`-module `M`, `n ≥ 1` and a class `x` of `Hⁿ(G_F ⧸ I_F, M^{I_F})`, local-cft's
comparison `LocalField.continuousCohomologyShaIso` sends the inflation of `x` to the class of a
finite-layer class `ζ ∈ Hⁿ(G'_F ⧸ U, M^U)`, for an open normal subgroup `U` of
`G'_F = Gal(Fˢᵉᵖ/F)` containing the inertia subgroup `I'_F` (the fixing subgroup of `Fⁿʳ`).

The quotient `G_F ⧸ I_F` is profinite (`Field.absoluteGaloisGroup.isClosed_inertiaSubgroup`,
`QuotientGroup.totallyDisconnectedSpace_of_isClosed`) and `M^{I_F}` is discrete
(`ContinuousCohomology.isDiscrete_toRep_relInvariants`), so `x` is inflated from a finite layer
`W` of `G_F ⧸ I_F` (`ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology`,
NSW (1.2.5)); the two inflations are the inflation from `G_F ⧸ V`, `V ⊇ I_F` the preimage of `W`
(`ContinuousCohomology.continuousInf_comp_continuousInf`); the transport to `G'_F` carries it to
the inflation from `G'_F ⧸ U`, `U` the image of `V`
(`ContinuousCohomology.continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom`), which
local-cft's comparison identifies with the coprojection of the layer
(`ContinuousCohomology.tateProfiniteι_comp_tateProfiniteContinuousCohomologyIso_hom`).
(Neukirch–Schmidt–Wingberg I §2, I §5, (7.2.14).) -/
-- blueprint: thm:unramified-annihilation-sha
theorem exists_continuousCohomologyShaIso_continuousInf_eq
    (M : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite M] [DiscreteTopology M]
    (hM : IsDiscrete (TopRep.toRep M)) (n : ℕ) (hn : n ≠ 0)
    (x : continuousCohomology n ((TopRep.relInvariantsFunctor ℤ
      (Field.absoluteGaloisGroup.inertiaSubgroup F)).obj M)) :
    ∃ U : OpenNormalSubgroup Gal(SeparableClosure F/F),
      (maximalUnramified F (SeparableClosure F)).fixingSubgroup ≤ U ∧
      ∃ ζ, (continuousCohomologyShaIso F M hM n).hom.hom
          ((continuousInf M n (Field.absoluteGaloisGroup.inertiaSubgroup F)).hom x) =
        (tateProfiniteι (Field.absoluteGaloisGroup.resGalSep F M) n (by omega) U).hom ζ := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := QuotientGroup.totallyDisconnectedSpace_of_isClosed
    (Field.absoluteGaloisGroup.inertiaSubgroup F)
    (Field.absoluteGaloisGroup.isClosed_inertiaSubgroup F)
  -- the class is inflated from a finite layer `W` of `G_F ⧸ I_F`
  obtain ⟨W, xW, rfl⟩ := exists_layer_continuousInf_eq_of_discreteTopology
    ((TopRep.relInvariantsFunctor ℤ (Field.absoluteGaloisGroup.inertiaSubgroup F)).obj M)
    (isDiscrete_toRep_relInvariants M hM (Field.absoluteGaloisGroup.inertiaSubgroup F)) (n + 1) x
  -- the corresponding layers `V ≤ G_F` and `U ≤ G'_F`
  let V : Subgroup (Field.absoluteGaloisGroup F) := (W : Subgroup _).comap
    (QuotientGroup.mk' (Field.absoluteGaloisGroup.inertiaSubgroup F))
  let U : OpenNormalSubgroup Gal(SeparableClosure F/F) := W.comap
    ((QuotientTopGroup.mk (Field.absoluteGaloisGroup.inertiaSubgroup F)).comp
      (contHom (Field.absoluteGaloisGroupEquivGalSepGeneral F).symm) :
        Gal(SeparableClosure F/F) →* _)
    ((QuotientTopGroup.mk (Field.absoluteGaloisGroup.inertiaSubgroup F)).comp
      (contHom (Field.absoluteGaloisGroupEquivGalSepGeneral F).symm)).continuous
  have hUV : (U : Subgroup Gal(SeparableClosure F/F)) ≤
      V.comap (contHom (Field.absoluteGaloisGroupEquivGalSepGeneral F).symm) := fun _ h => h
  refine ⟨U, fun σ hσ => ?_, ?_⟩
  · -- the inertia subgroup of `G'_F` maps into `I_F`, hence into `W`
    have he := (Field.absoluteGaloisGroupEquivGalSepGeneral_apply F
      ((Field.absoluteGaloisGroupEquivGalSepGeneral F).symm σ)).symm.trans
      ((Field.absoluteGaloisGroupEquivGalSepGeneral F).apply_symm_apply σ)
    have hI : (Field.absoluteGaloisGroupEquivGalSepGeneral F).symm σ ∈
        Field.absoluteGaloisGroup.inertiaSubgroup F :=
      Subgroup.mem_comap.2 ((congrArg (· ∈ _) he).mpr hσ)
    have h1 : (QuotientGroup.mk' (Field.absoluteGaloisGroup.inertiaSubgroup F))
        ((Field.absoluteGaloisGroupEquivGalSepGeneral F).symm σ) = 1 :=
      (QuotientGroup.eq_one_iff _).2 hI
    exact OpenNormalSubgroup.mem_comap.2 ((congrArg (· ∈ W) h1).mpr W.one_mem)
  · -- the two inflations, then the transport, then local-cft's comparison
    have h2 := congr($(continuousInf_comp_continuousInf M
      (Field.absoluteGaloisGroup.inertiaSubgroup F) (W : Subgroup _) (n + 1)) |>.hom xW)
    have h3 := congr($(continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom
      (Field.absoluteGaloisGroupEquivGalSepGeneral F) M V U hUV (n + 1)) |>.hom
      ((map _ (coeffInfInf M (Field.absoluteGaloisGroup.inertiaSubgroup F) W) (n + 1)).hom xW))
    simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at h2 h3
    have h4 := (Iso.eq_comp_inv _).2 (tateProfiniteι_comp_tateProfiniteContinuousCohomologyIso_hom
      (Field.absoluteGaloisGroup.resGalSep F M)
      (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral F).symm hM)
      ((n + 1 : ℕ) : ℤ) (by omega) U)
    refine ⟨(layerContAgreementIso (Field.absoluteGaloisGroup.resGalSep F M) U
      ((n + 1 : ℕ) : ℤ).toNat).hom ((map (QuotientTopGroup.map
        (U : Subgroup Gal(SeparableClosure F/F)) V
        (contHom (Field.absoluteGaloisGroupEquivGalSepGeneral F).symm) hUV)
          (coeffInfTransport (Field.absoluteGaloisGroupEquivGalSepGeneral F) M V U hUV)
          (n + 1)).hom
          ((map _ (coeffInfInf M (Field.absoluteGaloisGroup.inertiaSubgroup F) W) (n + 1)).hom
            xW)), ?_⟩
    rw [h4, continuousCohomologyShaIso_succ_hom]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.hom_inv_id_apply]
    refine congrArg (tateProfiniteContinuousCohomologyIso _ _ _ _).inv.hom ?_
    exact (congrArg (continuousCohomologyTransportDiscreteModel
      (Field.absoluteGaloisGroupEquivGalSepGeneral F) M (n + 1)).hom.hom h2).trans h3

/-- **Unramified classes of the Cartier dual come from finite unramified layers**: for a finite
discrete `Aut(F̄/F)`-module `A`, `n ≥ 1` and a class `x` of `Hⁿ(G_F ⧸ I_F, A'^{I_F})`, local-cft's
comparison `LocalField.continuousCohomologyCartierDualShaIso` sends the inflation of `x` to the
class of a finite-layer class of the Cartier dual of the `Gal(Fˢᵉᵖ/F)`-module `A`, on a layer
`U ⊇ I'_F`: `LocalField.exists_continuousCohomologyShaIso_continuousInf_eq` for the Cartier dual,
then local-cft's `LocalField.cartierDualShaResIso` on the layer (CFT_clean's
`ContinuousCohomology.tateProfiniteMap_comp_ι`). (Neukirch–Schmidt–Wingberg (7.2.14).) -/
-- blueprint: thm:unramified-annihilation-sha
theorem exists_continuousCohomologyCartierDualShaIso_continuousInf_eq
    (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite A] (hA : IsDiscrete (TopRep.toRep A))
    (n : ℕ) (hn : n ≠ 0)
    (x : continuousCohomology n ((TopRep.relInvariantsFunctor ℤ
      (Field.absoluteGaloisGroup.inertiaSubgroup F)).obj (cartierDualSha F A))) :
    ∃ U : OpenNormalSubgroup Gal(SeparableClosure F/F),
      (maximalUnramified F (SeparableClosure F)).fixingSubgroup ≤ U ∧
      ∃ ζ, (continuousCohomologyCartierDualShaIso F A hA n).hom.hom
          ((continuousInf (cartierDualSha F A) n
            (Field.absoluteGaloisGroup.inertiaSubgroup F)).hom x) =
        (tateProfiniteι (cartierDual F (Field.absoluteGaloisGroup.resGalSep F A)) n (by omega)
          U).hom ζ := by
  obtain ⟨U, hU, ζ, hζ⟩ := exists_continuousCohomologyShaIso_continuousInf_eq F
    (cartierDualSha F A) (isDiscrete_cartierDualSha F A hA) n hn x
  refine ⟨U, hU, ((groupCohomology.functor ℤ (Gal(SeparableClosure F/F) ⧸
    (U : Subgroup Gal(SeparableClosure F/F))) (n : ℤ).toNat).map (fixedRepMap _ _
      (cartierDualShaResIso F A).hom (U : Subgroup Gal(SeparableClosure F/F)))).hom ζ, ?_⟩
  have h := congr($(tateProfiniteMap_comp_ι _ _ (cartierDualShaResIso F A).hom (n : ℤ)
    (by omega) U) |>.hom ζ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact (congrArg (tateProfiniteMap _ _ (cartierDualShaResIso F A).hom n).hom hζ).trans h

/-- **Every layer containing the inertia subgroup contains an unramified layer `F_m`**: an open
normal subgroup `U ≤ Gal(Fˢᵉᵖ/F)` containing the fixing subgroup of `Fⁿʳ` contains the fixing
subgroup `U'` of the unramified extension `F_m = LocalField.unramifiedOfDegree F Fˢᵉᵖ m` for some
`m ≠ 0`, whose fixed field is `F_m`: the fixed field of `U` is a finite subextension of `Fⁿʳ`
(the infinite Galois correspondence), hence lies in some `F_m`
(`LocalField.exists_le_unramifiedOfDegree`). (Neukirch–Schmidt–Wingberg Chapter VII.) -/
-- blueprint: thm:unramified-annihilation-sha
theorem exists_le_fixedField_eq_unramifiedOfDegree
    (U : OpenNormalSubgroup Gal(SeparableClosure F/F))
    (hU : (maximalUnramified F (SeparableClosure F)).fixingSubgroup ≤ U) :
    ∃ m ≠ 0, ∃ U' : OpenNormalSubgroup Gal(SeparableClosure F/F), U' ≤ U ∧
      fixedField (U' : Subgroup Gal(SeparableClosure F/F)) =
        unramifiedOfDegree F (SeparableClosure F) m := by
  have := SeparableClosure.finiteDimensional_fixedField F U.toOpenSubgroup
  -- `F_U ⊆ Fⁿʳ`
  have hle : fixedField (U : Subgroup Gal(SeparableClosure F/F)) ≤
      maximalUnramified F (SeparableClosure F) :=
    (fixedField_antitone hU).trans_eq (InfiniteGalois.fixedField_fixingSubgroup _)
  -- so `F_U ⊆ Fₘ` for some `m ≠ 0`
  have : FiniteDimensional F (restrict hle) :=
    (restrictAlgEquiv hle).toLinearEquiv.finiteDimensional
  obtain ⟨m, hm, hmle⟩ := exists_le_unramifiedOfDegree F (SeparableClosure F) (restrict hle)
  have hFm : fixedField (U : Subgroup Gal(SeparableClosure F/F)) ≤
      unramifiedOfDegree F (SeparableClosure F) m := fun x hx =>
    hmle ⟨x, hle hx⟩ ((mem_restrict hle _).2 hx)
  -- the fixing subgroup of `Fₘ`, open as `Fₘ / F` is finite, normal as it is Galois
  let U' : OpenNormalSubgroup Gal(SeparableClosure F/F) :=
    { toSubgroup := (unramifiedOfDegree F (SeparableClosure F) m).fixingSubgroup
      isOpen' := (unramifiedOfDegree F (SeparableClosure F) m).fixingSubgroup_isOpen
      isNormal' := (InfiniteGalois.normal_iff_isGalois _).2 inferInstance }
  refine ⟨m, hm, U', ?_, InfiniteGalois.fixedField_fixingSubgroup _⟩
  exact (fixingSubgroup_antitone hFm).trans_eq
    (InfiniteGalois.fixingSubgroup_fixedField ⟨_, U.toOpenSubgroup.isClosed⟩)

variable (B : Rep ℤ Gal(SeparableClosure F/F)) [Finite B]

/-- `LocalField.localTatePairing_eq_zero_of_isUnramified_of_nonpos` for a layer `U` containing the
inertia subgroup: the class is moved to a smaller layer with fixed field some `F_m`
(`LocalField.exists_le_fixedField_eq_unramifiedOfDegree`,
`ContinuousCohomology.tateProfiniteι_hom_eq_of_le`), unramified over `F`
(local-cft's `LocalField.isUnramified_of_eq_unramifiedOfDegree`). -/
-- blueprint: thm:unramified-annihilation-sha
theorem localTatePairing_tateProfiniteι_eq_zero_of_nonpos
    (U : OpenNormalSubgroup Gal(SeparableClosure F/F))
    (hU : (maximalUnramified F (SeparableClosure F)).fixingSubgroup ≤ U)
    {i : ℤ} (hi : i ≤ 0) (x : tateProfinite (cartierDual F B) i)
    (yU : groupCohomology (Rep.quotientToInvariants B (U : Subgroup Gal(SeparableClosure F/F)))
      (2 - i).toNat) :
    localTatePairing F B i x ((tateProfiniteι B (2 - i) (by omega) U).hom yU) = 0 := by
  obtain ⟨m, hm, U', hU'U, hU'⟩ := exists_le_fixedField_eq_unramifiedOfDegree F U hU
  have := SeparableClosure.finiteDimensional_fixedField F U'.toOpenSubgroup
  let := valuativeRelOfFinite F (fixedField (U' : Subgroup Gal(SeparableClosure F/F)))
  let := ValuativeRel.topologicalSpace (fixedField (U' : Subgroup Gal(SeparableClosure F/F)))
  have := isNonarchimedeanLocalField_of_finite F
    (fixedField (U' : Subgroup Gal(SeparableClosure F/F)))
  have := valuativeExtension_valuativeRelOfFinite F
    (fixedField (U' : Subgroup Gal(SeparableClosure F/F)))
  rw [tateProfiniteι_hom_eq_of_le B (2 - i) _ hU'U]
  exact localTatePairing_eq_zero_of_isUnramified_of_nonpos U' B
    (isUnramified_of_eq_unramifiedOfDegree F hm hU') hi x _

/-- `LocalField.localTatePairing_eq_zero_of_isUnramified_of_two_le` for a layer `U` containing the
inertia subgroup, moved to a smaller layer with fixed field some `F_m`, as in
`LocalField.localTatePairing_tateProfiniteι_eq_zero_of_nonpos`. -/
-- blueprint: thm:unramified-annihilation-sha
theorem localTatePairing_tateProfiniteι_eq_zero_of_two_le
    (U : OpenNormalSubgroup Gal(SeparableClosure F/F))
    (hU : (maximalUnramified F (SeparableClosure F)).fixingSubgroup ≤ U)
    {i : ℤ} (hi : 2 ≤ i)
    (xU : groupCohomology (Rep.quotientToInvariants (cartierDual F B)
      (U : Subgroup Gal(SeparableClosure F/F))) i.toNat)
    (y : tateProfinite B (2 - i)) :
    localTatePairing F B i ((tateProfiniteι (cartierDual F B) i (by omega) U).hom xU) y = 0 := by
  obtain ⟨m, hm, U', hU'U, hU'⟩ := exists_le_fixedField_eq_unramifiedOfDegree F U hU
  have := SeparableClosure.finiteDimensional_fixedField F U'.toOpenSubgroup
  let := valuativeRelOfFinite F (fixedField (U' : Subgroup Gal(SeparableClosure F/F)))
  let := ValuativeRel.topologicalSpace (fixedField (U' : Subgroup Gal(SeparableClosure F/F)))
  have := isNonarchimedeanLocalField_of_finite F
    (fixedField (U' : Subgroup Gal(SeparableClosure F/F)))
  have := valuativeExtension_valuativeRelOfFinite F
    (fixedField (U' : Subgroup Gal(SeparableClosure F/F)))
  rw [tateProfiniteι_hom_eq_of_le (cartierDual F B) i _ hU'U]
  exact localTatePairing_eq_zero_of_isUnramified_of_two_le U' B
    (isUnramified_of_eq_unramifiedOfDegree F hm hU') hi _ y

/-- `LocalField.localTatePairing_eq_zero_of_isUnramified_of_eq_one` for classes on two layers
`U`, `V` containing the inertia subgroup: both are moved to a common smaller layer with fixed
field some `F_m` (`LocalField.exists_le_fixedField_eq_unramifiedOfDegree` at `U ⊓ V`,
`ContinuousCohomology.tateProfiniteι_hom_eq_of_le`). -/
-- blueprint: thm:unramified-annihilation-sha
theorem localTatePairing_tateProfiniteι_eq_zero_of_eq_one
    (U V : OpenNormalSubgroup Gal(SeparableClosure F/F))
    (hU : (maximalUnramified F (SeparableClosure F)).fixingSubgroup ≤ U)
    (hV : (maximalUnramified F (SeparableClosure F)).fixingSubgroup ≤ V)
    {i : ℤ} (hi : i = 1)
    (xU : groupCohomology (Rep.quotientToInvariants (cartierDual F B)
      (U : Subgroup Gal(SeparableClosure F/F))) i.toNat)
    (yV : groupCohomology (Rep.quotientToInvariants B (V : Subgroup Gal(SeparableClosure F/F)))
      (2 - i).toNat) :
    localTatePairing F B i ((tateProfiniteι (cartierDual F B) i (by omega) U).hom xU)
      ((tateProfiniteι B (2 - i) (by omega) V).hom yV) = 0 := by
  obtain ⟨m, hm, W, hW, hWm⟩ := exists_le_fixedField_eq_unramifiedOfDegree F (U ⊓ V)
    fun σ hσ => ⟨hU hσ, hV hσ⟩
  have := SeparableClosure.finiteDimensional_fixedField F W.toOpenSubgroup
  let := valuativeRelOfFinite F (fixedField (W : Subgroup Gal(SeparableClosure F/F)))
  let := ValuativeRel.topologicalSpace (fixedField (W : Subgroup Gal(SeparableClosure F/F)))
  have := isNonarchimedeanLocalField_of_finite F
    (fixedField (W : Subgroup Gal(SeparableClosure F/F)))
  have := valuativeExtension_valuativeRelOfFinite F
    (fixedField (W : Subgroup Gal(SeparableClosure F/F)))
  rw [tateProfiniteι_hom_eq_of_le (cartierDual F B) i _ (hW.trans inf_le_left),
    tateProfiniteι_hom_eq_of_le B (2 - i) _ (hW.trans inf_le_right)]
  exact localTatePairing_eq_zero_of_isUnramified_of_eq_one W B
    (isUnramified_of_eq_unramifiedOfDegree F hm hWm) hi _ _

/-- Local-cft's `LocalField.localTatePairingSha` is the local Tate pairing of `Gal(Fˢᵉᵖ/F)`
(`LocalField.localTatePairing`) with its arguments read through local-cft's comparisons
`LocalField.continuousCohomologyCartierDualShaIso` and `LocalField.continuousCohomologyShaIso`
(the second followed by the degree cast `↑(2 - i) = 2 - ↑i`): its definition, by `rfl`. -/
-- blueprint: thm:unramified-annihilation-sha
theorem localTatePairingSha_apply (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite A]
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2)
    (x : continuousCohomology i (cartierDualSha F A)) (y : continuousCohomology (2 - i) A) :
    localTatePairingSha F A hA i hi x y =
      localTatePairing F (Field.absoluteGaloisGroup.resGalSep F A) i
        ((continuousCohomologyCartierDualShaIso F A hA i).hom.hom x)
        ((eqToHom (congrArg (tateProfinite (Field.absoluteGaloisGroup.resGalSep F A))
          (by omega : ((2 - i : ℕ) : ℤ) = 2 - (i : ℤ)))).hom
          ((continuousCohomologyShaIso F A hA (2 - i)).hom.hom y)) :=
  rfl

/-- **Unramified classes annihilate each other under local Tate duality**: for a nonarchimedean
local field `F` with inertia subgroup `I ≤ G_F` (`Field.absoluteGaloisGroup.inertiaSubgroup`), a
finite discrete `G_F`-module `A` with Cartier dual `A'` and `0 ≤ i ≤ 2`, the local Tate pairing
`LocalField.localTatePairingSha` vanishes on the inflations of classes of `H^i(G_F ⧸ I, A'^I)` and
of `H^{2-i}(G_F ⧸ I, A^I)`: the unramified subgroups `H^i_nr(F, A')` and `H^{2-i}_nr(F, A)`
annihilate each other. This is the annihilation half of Neukirch–Schmidt–Wingberg (7.2.15).

Deviation from NSW, who state (7.2.15) for `A` unramified and finitely generated with `#tor(A)`
prime to the residue characteristic (and add that the two groups are mutually orthogonal
complements, for `i = 1`, and for `0 ≤ i ≤ 2` if `A` is finite): it is stated for every finite
discrete `A`, with no such hypothesis, which only the orthogonal-complement half needs, and with
`H^i_nr(F, A')` the image of the inflation from `G_F ⧸ I` with coefficients `A'^I` (NSW (7.2.14)),
for the Cartier dual `A'` itself. The proof is NSW's, on finite layers: the classes come from a
finite unramified layer (`LocalField.exists_continuousCohomologyShaIso_continuousInf_eq`,
`LocalField.exists_continuousCohomologyCartierDualShaIso_continuousInf_eq`), on which the pairing
is the invariant of the finite-layer cup product, which factors through the units of the layer,
cohomologically trivial for an unramified extension (NSW (7.1.2)(i);
`LocalField.localTatePairing_tateProfiniteι_eq_zero_of_nonpos`,
`LocalField.localTatePairing_tateProfiniteι_eq_zero_of_eq_one`,
`LocalField.localTatePairing_tateProfiniteι_eq_zero_of_two_le`): the coefficient pairing
`A' ⊗ A → F̄ˣ` takes values in roots of unity, all of which are units. -/
-- blueprint: thm:unramified-annihilation-sha
theorem localTatePairingSha_unramified_eq_zero (A : TopRep ℤ (Field.absoluteGaloisGroup F))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2)
    (x : continuousCohomology i ((TopRep.relInvariantsFunctor ℤ
      (Field.absoluteGaloisGroup.inertiaSubgroup F)).obj (cartierDualSha F A)))
    (y : continuousCohomology (2 - i) ((TopRep.relInvariantsFunctor ℤ
      (Field.absoluteGaloisGroup.inertiaSubgroup F)).obj A)) :
    localTatePairingSha F A hA i hi
        ((continuousInf (cartierDualSha F A) i
          (Field.absoluteGaloisGroup.inertiaSubgroup F)).hom x)
        ((continuousInf A (2 - i) (Field.absoluteGaloisGroup.inertiaSubgroup F)).hom y) = 0 := by
  rw [localTatePairingSha_apply]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · -- degree `0`: the second argument comes from an unramified layer
    obtain ⟨U, hU, ζ, hζ⟩ := exists_continuousCohomologyShaIso_continuousInf_eq F A hA (2 - 0)
      (by norm_num) y
    rw [hζ, eqToHom_tateProfiniteι _ (by omega) _ (by omega)]
    exact localTatePairing_tateProfiniteι_eq_zero_of_nonpos F _ U hU (by norm_num) _ _
  · -- degree `1`: both arguments come from unramified layers
    obtain ⟨U, hU, ξ, hξ⟩ := exists_continuousCohomologyCartierDualShaIso_continuousInf_eq F A
      hA 1 one_ne_zero x
    obtain ⟨V, hV, ζ, hζ⟩ := exists_continuousCohomologyShaIso_continuousInf_eq F A hA (2 - 1)
      (by norm_num) y
    rw [hξ, hζ, eqToHom_tateProfiniteι _ (by omega) _ (by omega)]
    exact localTatePairing_tateProfiniteι_eq_zero_of_eq_one F _ U V hU hV (by norm_num) _ _
  · -- degree `2`: the first argument comes from an unramified layer
    obtain ⟨U, hU, ξ, hξ⟩ := exists_continuousCohomologyCartierDualShaIso_continuousInf_eq F A
      hA 2 two_ne_zero x
    rw [hξ]
    exact localTatePairing_tateProfiniteι_eq_zero_of_two_le F _ U hU (by norm_num) _ _

end Unramified

end LocalField
