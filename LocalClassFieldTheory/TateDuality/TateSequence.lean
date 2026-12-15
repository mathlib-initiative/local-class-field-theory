/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Topology.Algebra.PontryaginDual
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateProfiniteTarget
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreePresentation
public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact
public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosDeltaReconcile
public import CFT.RepresentationTheory.Homological.ContCohomology.TateLES
public import CFT.RepresentationTheory.Homological.ContCohomology.TateLayerDeltaSquare

/-!
# The Tate long exact sequence over a profinite group: the seam, topology and characters

Let `G` be a profinite group and `0 → X₁ → X₂ → X₃ → 0` a short exact sequence of finitely
generated `G`-modules fixed by an open normal subgroup `U₀`. CFT_clean provides the integral Tate
long exact sequence
`⋯ → Ĥʲ(G, X₁) → Ĥʲ(G, X₂) → Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁) → ⋯`
(`ContinuousCohomology.tateProfiniteMap`, `ContinuousCohomology.tateProfiniteδ`) and its
exactness in every spot except the two around the seam `δ : Ĥ⁰(G, X₃) → H¹(G, X₁)`
(`ContinuousCohomology.tateProfiniteδSeam`). This file proves exactness at those two spots: the
composites through the seam vanish, and the kernel of each map is the image of the previous one.
It then assembles exactness at `Ĥʲ(G, X₃)` and at `Ĥʲ⁺¹(G, X₁)` in every degree `j`, so that,
with CFT_clean's exactness at `Ĥʲ(G, X₂)`, the whole sequence is exact. It also records the
topological facts on CFT_clean's topology `ClassFieldTheory.aSideTopology` (profinite in degrees
`≤ 0`, discrete in degrees `≥ 1`) that are needed to dualise the sequence: the coefficient maps
and the connecting maps in degrees `≤ -1` are continuous, and a continuous character trivial on
the kernel of a map between Tate groups factors through that map.

## Main statements

* `ContinuousCohomology.tateProfiniteLES_exact₃_seam`: exactness at `Ĥ⁰(G, X₃)`, the source of
  the seam (for `X₂` finitely generated).
* `ContinuousCohomology.tateProfiniteLES_exact₁_seam`: exactness at `H¹(G, X₁)`, the target of
  the seam (for `X₃` finitely generated).
* `ContinuousCohomology.tateProfiniteLES_exact₃_all` and
  `ContinuousCohomology.tateProfiniteLES_exact₁_all`: exactness at the spots on either side of the
  connecting map, in every degree. Their two halves are stated separately: the composites vanish
  (`ContinuousCohomology.tateProfiniteMap_comp_tateProfiniteδ`,
  `ContinuousCohomology.tateProfiniteδ_comp_tateProfiniteMap`), and an element killed by the next
  map comes from the previous term
  (`ContinuousCohomology.exists_tateProfiniteMap_eq_of_tateProfiniteδ_eq_zero`,
  `ContinuousCohomology.exists_tateProfiniteδ_eq_of_tateProfiniteMap_eq_zero`).
* `ContinuousCohomology.exists_pontryaginDual_tateProfinite_apply_eq`: a continuous character of
  `Ĥʲ(G, A)` that is trivial on the kernel of a map `Ĥʲ(G, A) → Ĥᵏ(G, B)`, continuous when
  `k ≤ 0`, factors through it as a continuous character of `Ĥᵏ(G, B)`.

## Implementation notes

The seam map reads its argument on the layer `G/U₀`, where finite-group Tate cohomology is exact,
so the composites through it vanish. The other half of exactness at `Ĥ⁰(G, X₃)` is proved on the
finite layers. If `δ x = 0`, then the layer boundary `δ_{U₀}` kills the projection of `x` to the
layer `G/U₀`, because inflation `H¹(G/U₀, X₁) → H¹(G, X₁)` is injective. For a deeper layer
`V ≤ U₀` the boundary `δ_V` is the inflation of `δ_{U₀}` after deflation (CFT_clean's
`ContinuousCohomology.layerδ_eq_deflation_comp`), so it kills the projection of `x` too, and the
projection lies in the image of the layer map of `X₂ → X₃` by finite-group Tate exactness. The
layers are finite, so these preimages assemble to a preimage of `x` in the limit `Ĥ⁰(G, X₂)`
(Kőnig's lemma, CFT_clean's `ContinuousCohomology.exists_limMap_eq_of_compact_fibres`). The other
half at `H¹(G, X₁)` goes the other way: a class of `H¹(G, X₁) = colim_V H¹(G/V, X₁)` killed by
`X₁ → X₂` comes from a layer `V` on which it is already killed, there it is a layer boundary
`δ_V z`, and `z` lifts to `Ĥ⁰(G, X₃)` because the degree-`0` layer projections are surjective.

The characters are Pontryagin characters into `Circle`
(`PontryaginDual.exists_apply_eq_of_compactSpace`,
`PontryaginDual.exists_apply_eq_of_discreteTopology`).

This file realises the node `thm:tate-seam-exact` (exactness at the seam and around the
connecting map) and the topological input of the Stage 4 node `def:aside-les-dual` of
blueprint chapter `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §9

## Tags

Tate cohomology, profinite group, long exact sequence, Pontryagin dual
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology

/-! ### CFT_clean's topology on the Tate groups -/

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (A : Rep ℤ G) [Module.Finite ℤ A]

/-- In degrees `j ≤ 0`, `ClassFieldTheory.aSideTopology` is the profinite topology
`ClassFieldTheory.aSideTopologyNonpos`. -/
-- blueprint: def:aside-les-dual
theorem aSideTopology_of_nonpos {j : ℤ} (hj : j ≤ 0) :
    aSideTopology A j = aSideTopologyNonpos A j hj :=
  dite_eq_left hj

/-- In degrees `j ≥ 1`, `ClassFieldTheory.aSideTopology` is the discrete topology. -/
-- blueprint: def:aside-les-dual
theorem aSideTopology_of_pos {j : ℤ} (hj : 0 < j) : aSideTopology A j = ⊥ :=
  dite_eq_right (by omega)

/-- In degrees `j ≤ 0`, `Ĥʲ(G, A)` is compact for `ClassFieldTheory.aSideTopology`. -/
-- blueprint: def:aside-les-dual
theorem compactSpace_aSideTopology {j : ℤ} (hj : j ≤ 0) :
    @CompactSpace (tateProfinite A j) (aSideTopology A j) := by
  rw [aSideTopology_of_nonpos A hj]
  exact compactSpace_aSide A j hj

/-- In degrees `j ≤ 0`, `Ĥʲ(G, A)` is Hausdorff for `ClassFieldTheory.aSideTopology`. -/
-- blueprint: def:aside-les-dual
theorem t2Space_aSideTopology {j : ℤ} (hj : j ≤ 0) :
    @T2Space (tateProfinite A j) (aSideTopology A j) := by
  rw [aSideTopology_of_nonpos A hj]
  exact t2Space_aSide A j hj

/-- In degrees `j ≤ 0`, `Ĥʲ(G, A)` is totally disconnected for
`ClassFieldTheory.aSideTopology`. -/
-- blueprint: def:aside-les-dual
theorem totallyDisconnectedSpace_aSideTopology {j : ℤ} (hj : j ≤ 0) :
    @TotallyDisconnectedSpace (tateProfinite A j) (aSideTopology A j) := by
  rw [aSideTopology_of_nonpos A hj]
  exact totallyDisconnectedSpace_tateProfiniteOfGrp (aSideAddEquiv A j hj)

/-- In degrees `j ≥ 1`, `ClassFieldTheory.aSideTopology` is discrete. -/
-- blueprint: def:aside-les-dual
theorem discreteTopology_aSideTopology {j : ℤ} (hj : 0 < j) :
    @DiscreteTopology (tateProfinite A j) (aSideTopology A j) :=
  @DiscreteTopology.mk _ (aSideTopology A j) (aSideTopology_of_pos A hj)

/-- **A map between Tate groups of degrees `≤ 0` is continuous if it is read on finite layers**:
for `φ : Ĥʲ(G, A) → Ĥᵏ(G, B)` with `j, k ≤ 0`, if the projection of `φ` to each layer
`Ĥᵏ(G/U, Bᵁ)` factors through the projection to some layer `Ĥʲ(G/V, Aⱽ)`, then `φ` is
continuous for `ClassFieldTheory.aSideTopology`. The layers are finite and discrete, and the
topology of `Ĥᵏ(G, B)` is the limit topology (`ClassFieldTheory.continuous_into_aSide`). (This
generalises, by its argument, CFT_clean's `ClassFieldTheory.continuous_tateProfiniteMap_aSide`
(`…/TateCohomology/Duality/TateFunctorialityContinuity.lean`, stated for the coefficient maps and
`ClassFieldTheory.aSideTopologyNonpos`); that module has no `.olean` in the shared package tree,
so it is not imported.) -/
-- blueprint: def:aside-les-dual
theorem continuous_aSideTopology_of_forall_exists_tateProfiniteπ (B : Rep ℤ G)
    [Module.Finite ℤ B] {j k : ℤ} (hj : j ≤ 0) (hk : k ≤ 0)
    (φ : tateProfinite A j → tateProfinite B k)
    (h : ∀ U : OpenNormalSubgroup G, ∃ V : OpenNormalSubgroup G,
      ∃ ψ : (tateProfiniteDiagram A j hj).obj V → (tateProfiniteDiagram B k hk).obj U,
        ∀ x, tateProfiniteπ B k hk U (φ x) = ψ (tateProfiniteπ A j hj V x)) :
    @Continuous _ _ (aSideTopology A j) (aSideTopology B k) φ := by
  rw [aSideTopology_of_nonpos A hj, aSideTopology_of_nonpos B hk]
  let := aSideTopologyNonpos A j hj
  refine continuous_into_aSide B k hk φ fun U => ?_
  obtain ⟨V, ψ, hψ⟩ := h U
  have hπ := tateProfiniteπ_continuous_aSide A j hj V
  let : TopologicalSpace ((tateProfiniteDiagram A j hj).obj V) := ⊥
  have : DiscreteTopology ((tateProfiniteDiagram A j hj).obj V) := ⟨rfl⟩
  let : TopologicalSpace ((tateProfiniteDiagram B k hk).obj U) := ⊥
  exact ((continuous_of_discreteTopology (f := ψ)).comp hπ).congr fun x => (hψ x).symm

end ClassFieldTheory

/-! ### Continuity of the maps of the Tate sequence -/

namespace ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- In degrees `j ≤ 0`, the coefficient map `Ĥʲ(G, A) → Ĥʲ(G, B)` is continuous for
`ClassFieldTheory.aSideTopology`. -/
-- blueprint: def:aside-les-dual
theorem continuous_tateProfiniteMap_aSideTopology (A B : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Finite ℤ B] (f : A ⟶ B) {j : ℤ} (hj : j ≤ 0) :
    @Continuous _ _ (ClassFieldTheory.aSideTopology A j) (ClassFieldTheory.aSideTopology B j)
      (tateProfiniteMap A B f j).hom :=
  ClassFieldTheory.continuous_aSideTopology_of_forall_exists_tateProfiniteπ A B hj hj _
    fun U => ⟨U, (_root_.tateCohomologyFunctor j).map (fixedRepMap A B f (U : Subgroup G)),
      fun x => congrArg (fun m => m.hom x) (tateProfiniteMap_comp_π A B f j hj U)⟩

/-- In degrees `j ≤ -1`, the connecting map `Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)` is continuous for
`ClassFieldTheory.aSideTopology`: its projection to a layer `U` is the layer boundary at
`U ⊓ U₀` followed by a deflation. -/
-- blueprint: def:aside-les-dual
theorem continuous_tateProfiniteδNeg_aSideTopology (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j : ℤ) (hj : j ≤ -1) :
    @Continuous _ _ (ClassFieldTheory.aSideTopology S.X₃ j)
      (ClassFieldTheory.aSideTopology S.X₁ (j + 1))
      (tateProfiniteδNeg S hS U₀ h₁ h₂ h₃ j hj).hom := by
  refine ClassFieldTheory.continuous_aSideTopology_of_forall_exists_tateProfiniteπ S.X₃ S.X₁
    (by omega) (by omega) _ fun U => ?_
  have hle : ((U ⊓ U₀ : OpenNormalSubgroup G) : Subgroup G) ≤ U := inf_le_left
  refine ⟨U ⊓ U₀, fun y => tateProfiniteTransition S.X₁ hle (j + 1) (by omega)
      ((TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ (U ⊓ U₀) inf_le_right) j).hom y),
    fun x => ?_⟩
  have h1 := congrArg (fun m => m.hom x)
    (tateProfiniteδNeg_comp_π S hS U₀ h₁ h₂ h₃ j hj ⟨U ⊓ U₀, inf_le_right⟩)
  have h2 := congrArg (fun m => m.hom ((tateProfiniteδNeg S hS U₀ h₁ h₂ h₃ j hj).hom x))
    (tateProfiniteπ_comp_transition S.X₁ (j + 1) (by omega) (V := U ⊓ U₀) (U := U) hle)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [← h2, h1]

/-! ### Characters of the Tate groups -/

/-- **Characters of Tate groups factor through maps whose kernel they contain.** Let
`φ : Ĥʲ(G, A) → Ĥᵏ(G, B)` be a map between Tate groups of finitely generated modules,
continuous for CFT_clean's topology `ClassFieldTheory.aSideTopology` if `k ≤ 0` (in which case
`j ≤ 0` too). Every continuous character `χ` of `Ĥʲ(G, A)` that is trivial on the kernel of `φ`
is `ψ ∘ φ` for a continuous character `ψ` of `Ĥᵏ(G, B)`. For `k ≥ 1` the target is discrete and
the extension is algebraic; for `k ≤ 0` both groups are profinite. -/
-- blueprint: def:aside-les-dual
theorem exists_pontryaginDual_tateProfinite_apply_eq (A B : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Finite ℤ B] {j k : ℤ} (φ : tateProfinite A j ⟶ tateProfinite B k)
    (hφ : k ≤ 0 → j ≤ 0 ∧ @Continuous _ _ (ClassFieldTheory.aSideTopology A j)
      (ClassFieldTheory.aSideTopology B k) φ.hom)
    (χ : letI := ClassFieldTheory.aSideTopology A j
      PontryaginDual (Multiplicative (tateProfinite A j)))
    (hχ : ∀ x, φ.hom x = 0 → χ (Multiplicative.ofAdd x) = 1) :
    letI := ClassFieldTheory.aSideTopology B k
    ∃ ψ : PontryaginDual (Multiplicative (tateProfinite B k)),
      ∀ x, χ (Multiplicative.ofAdd x) = ψ (Multiplicative.ofAdd (φ.hom x)) := by
  have := ClassFieldTheory.isTopologicalAddGroup_aSideTopology B k
  let := ClassFieldTheory.aSideTopology A j
  let := ClassFieldTheory.aSideTopology B k
  let φm : Multiplicative (tateProfinite A j) →* Multiplicative (tateProfinite B k) :=
    AddMonoidHom.toMultiplicative φ.hom.toAddMonoidHom
  have hker : φm.ker ≤ (χ : Multiplicative (tateProfinite A j) →* Circle).ker :=
    fun m hm => hχ (Multiplicative.toAdd m) hm
  by_cases hk : k ≤ 0
  · obtain ⟨hj, hcont⟩ := hφ hk
    have := ClassFieldTheory.compactSpace_aSideTopology A hj
    have := ClassFieldTheory.compactSpace_aSideTopology B hk
    have := ClassFieldTheory.totallyDisconnectedSpace_aSideTopology B hk
    obtain ⟨ψ, hψ⟩ := PontryaginDual.exists_apply_eq_of_compactSpace φm hcont χ hker
    exact ⟨ψ, fun x => (hψ (Multiplicative.ofAdd x)).symm⟩
  · have := ClassFieldTheory.discreteTopology_aSideTopology B (j := k) (by omega)
    obtain ⟨ψ, hψ⟩ := PontryaginDual.exists_apply_eq_of_discreteTopology φm χ hker
    exact ⟨ψ, fun x => (hψ (Multiplicative.ofAdd x)).symm⟩

/-! ### Exactness of the Tate sequence at the seam -/

/-- **The composite `Ĥ⁰(G, X₂) → Ĥ⁰(G, X₃) → H¹(G, X₁)` through the seam is zero**: for a short
exact sequence `0 → X₁ → X₂ → X₃ → 0` of `G`-modules fixed by `U₀`, the coefficient map of
`X₂ → X₃` followed by the seam connecting map `δ : Ĥ⁰(G, X₃) → H¹(G, X₁)`
(`ContinuousCohomology.tateProfiniteδSeam`) vanishes. The seam map reads its argument on the
layer `G/U₀`, where the composite is zero by finite-group Tate exactness. -/
-- blueprint: thm:tate-seam-exact
theorem tateProfiniteMap_comp_tateProfiniteδSeam (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    tateProfiniteMap S.X₂ S.X₃ S.g 0 ≫ tateProfiniteδSeam S hS U₀ h₁ h₂ h₃ = 0 := by
  -- On the layer `G/U₀`: `g ≫ δ = 0` by finite-group Tate exactness.
  have hz : (_root_.tateCohomologyFunctor 0).map (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G))
      ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0 = 0 :=
    TateCohomology.map_δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
  rw [tateProfiniteδSeam, reassoc_of% (tateProfiniteMap_comp_π S.X₂ S.X₃ S.g 0 le_rfl U₀),
    reassoc_of% hz, zero_comp, comp_zero]

/-- **The composite `Ĥ⁰(G, X₃) → H¹(G, X₁) → H¹(G, X₂)` through the seam is zero**: for a short
exact sequence `0 → X₁ → X₂ → X₃ → 0` of `G`-modules fixed by `U₀`, the seam connecting map
`δ : Ĥ⁰(G, X₃) → H¹(G, X₁)` (`ContinuousCohomology.tateProfiniteδSeam`) followed by the
coefficient map of `X₁ → X₂` vanishes. On the layer `G/U₀` the composite is zero by finite-group
Tate exactness, and the inclusion `H¹(G/U₀, X₁) → H¹(G, X₁)` commutes with `X₁ → X₂`. -/
-- blueprint: thm:tate-seam-exact
theorem tateProfiniteδSeam_comp_tateProfiniteMap (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    tateProfiniteδSeam S hS U₀ h₁ h₂ h₃ ≫ tateProfiniteMap S.X₁ S.X₂ S.f 1 = 0 := by
  have h10 : ¬ (1 : ℤ) ≤ 0 := by norm_num
  -- On the layer `G/U₀`: `δ ≫ f = 0` by finite-group Tate exactness …
  have hz : TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
      ≫ (_root_.tateCohomologyFunctor ((1 : ℕ) : ℤ)).map
        (fixedRepMap S.X₁ S.X₂ S.f (U₀ : Subgroup G)) = 0 :=
    TateCohomology.δ_map (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
  -- … read in group cohomology through `Ĥ¹ ≅ H¹`, which is natural in the coefficients.
  have hlayer : TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
      ≫ (TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
      ≫ (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app (Opposite.op U₀) = 0 := by
    rw [finiteLayerSystemNatTrans_app,
      ← TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology, reassoc_of% hz,
      zero_comp]
  -- The inclusion `H¹(G/U₀, X₁) → H¹(G, X₁)` commutes with `X₁ → X₂`.
  have hcol : colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op U₀)
      ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 h10).symm ≫ tateProfiniteMap S.X₁ S.X₂ S.f 1
      = (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app (Opposite.op U₀)
        ≫ colimit.ι (finiteLayerSystem S.X₂ 1) (Opposite.op U₀)
        ≫ eqToHom (tateProfinite_of_pos S.X₂ 1 h10).symm :=
    colimit_ι_comp_eqToHom_comp_tateProfiniteMap S.X₁ S.X₂ S.f 1 h10 (Opposite.op U₀)
  rw [tateProfiniteδSeam]
  simp only [Category.assoc]
  rw [hcol, reassoc_of% hlayer, zero_comp, comp_zero]

/-- **Kőnig lifting for the coefficient maps in degrees `≤ 0`.** For `j ≤ 0`, an element `x` of
`Ĥʲ(G, B)` whose projection to every finite layer `Ĥʲ(G/U, Bᵁ)` lies in the image of the layer
map of `f : A → B` is in the image of `Ĥʲ(G, A) → Ĥʲ(G, B)`: the layers of `A` are finite. -/
-- blueprint: thm:tate-seam-exact
theorem exists_tateProfiniteMap_eq_of_forall_mem_range (A B : Rep ℤ G) [Module.Finite ℤ A]
    (f : A ⟶ B) {j : ℤ} (hj : j ≤ 0) (x : tateProfinite B j)
    (hx : ∀ U : OpenNormalSubgroup G, ∃ y, ((_root_.tateCohomologyFunctor j).map
        (fixedRepMap A B f (U : Subgroup G))).hom y = (tateProfiniteπ B j hj U).hom x) :
    ∃ y, (tateProfiniteMap A B f j).hom y = x := by
  obtain ⟨y', hy'⟩ := exists_limMap_eq_of_compact_fibres (tateProfiniteDiagramNatTrans A B f j hj)
    (fun _ => ⊥) (fun _ => @DiscreteTopology.toT2Space _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl))
    (fun _ => continuous_bot) ((eqToHom (tateProfinite_of_nonpos B j hj)).hom x)
    (fun U => @Set.Finite.isCompact _ ⊥ _
      (@Set.toFinite _ _ (@Subtype.finite _ (finite_tateProfiniteLayer A U j) _)))
    (fun U => hx U)
  refine ⟨(eqToHom (tateProfinite_of_nonpos A j hj).symm).hom y', ?_⟩
  rw [← ModuleCat.comp_apply, tateProfiniteMap_of_nonpos A B f j hj, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ModuleCat.comp_apply, hy', ← ModuleCat.comp_apply,
    eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

/-- **An element of `Ĥ⁰(G, X₃)` killed by the seam map comes from `Ĥ⁰(G, X₂)`**: for a short
exact sequence `0 → X₁ → X₂ → X₃ → 0` of `G`-modules fixed by `U₀`, with `X₂` finitely
generated, an element of `Ĥ⁰(G, X₃)` killed by the seam connecting map
`δ : Ĥ⁰(G, X₃) → H¹(G, X₁)` (`ContinuousCohomology.tateProfiniteδSeam`) comes from
`Ĥ⁰(G, X₂)`. This is the nontrivial half of exactness at `Ĥ⁰(G, X₃)`
(`ContinuousCohomology.tateProfiniteLES_exact₃_seam`). -/
-- blueprint: thm:tate-seam-exact
theorem exists_tateProfiniteMap_eq_of_tateProfiniteδSeam_eq_zero (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) [Module.Finite ℤ S.X₂] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (x : tateProfinite S.X₃ 0)
    (hx : (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom x = 0) :
    ∃ y, (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom y = x := by
  -- The layer `U₀`: `δ_{U₀}(π_{U₀} x) = 0`, as inflation `H¹(G/U₀, X₁) → H¹(G, X₁)` is injective.
  have hU₀ : (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0).hom
      ((tateProfiniteπ S.X₃ 0 le_rfl U₀).hom x) = 0 := by
    apply (ModuleCat.mono_iff_injective _).mp (tateProfiniteδPSeam_target_mono S U₀)
    rw [map_zero, ← hx, tateProfiniteδSeam]
    rfl
  -- A layer `V ≤ U₀`: `δ_V(π_V x)` is the inflation of `δ_{U₀}(π_{U₀} x) = 0`.
  have hδV : ∀ (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G)),
      (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0).hom
        ((tateProfiniteπ S.X₃ 0 le_rfl V).hom x) = 0 := by
    intro V hV
    have key := congrArg (fun m => m.hom ((tateProfiniteπ S.X₃ 0 le_rfl V).hom x))
      (layerδ_eq_deflation_comp S hS U₀ h₁ h₂ h₃ (Opposite.op ⟨V, hV⟩) hV)
    have htr := congrArg (fun m => m.hom x) (tateProfiniteπ_comp_transition S.X₃ 0 le_rfl hV)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key htr
    refine key.trans ?_
    rw [layerDeflationTateZero, htr, hU₀, map_zero]
  -- Hence, by finite-group Tate exactness, `π_V x` comes from `Ĥ⁰(G/V, X₂)` for `V ≤ U₀` …
  have hrange : ∀ (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G)),
      ∃ y, ((_root_.tateCohomologyFunctor 0).map (fixedRepMap S.X₂ S.X₃ S.g (V : Subgroup G))).hom
        y = (tateProfiniteπ S.X₃ 0 le_rfl V).hom x :=
    fun V hV => (ShortComplex.moduleCat_exact_iff _).mp
      (TateCohomology.exact₃ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0) _ (hδV V hV)
  -- … and so for every layer `U`, through the layer `U ⊓ U₀`.
  refine exists_tateProfiniteMap_eq_of_forall_mem_range S.X₂ S.X₃ S.g le_rfl x fun U => ?_
  obtain ⟨y, hy⟩ := hrange (U ⊓ U₀) inf_le_right
  have hle : ((U ⊓ U₀ : OpenNormalSubgroup G) : Subgroup G) ≤ U := inf_le_left
  refine ⟨(tateProfiniteTransition S.X₂ hle 0 le_rfl).hom y, ?_⟩
  have hnat := congrArg (fun m => m.hom y)
    ((tateProfiniteDiagramNatTrans S.X₂ S.X₃ S.g 0 le_rfl).naturality (homOfLE hle))
  have htr := congrArg (fun m => m.hom x)
    (tateProfiniteπ_comp_transition S.X₃ 0 le_rfl (V := U ⊓ U₀) (U := U) hle)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat htr
  refine hnat.trans ?_
  rw [← htr]
  exact congrArg _ hy

/-- **A class of `H¹(G, X₁)` killed by `X₁ → X₂` is in the image of the seam map**: for a
short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `G`-modules fixed by `U₀`, with `X₃` finitely
generated, a class of `H¹(G, X₁)` killed by `X₁ → X₂` is the image of the seam connecting map
`δ : Ĥ⁰(G, X₃) → H¹(G, X₁)` (`ContinuousCohomology.tateProfiniteδSeam`). This is the
nontrivial half of exactness at `H¹(G, X₁)` (`ContinuousCohomology.tateProfiniteLES_exact₁_seam`).
-/
-- blueprint: thm:tate-seam-exact
theorem exists_tateProfiniteδSeam_eq_of_tateProfiniteMap_eq_zero (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (c : tateProfinite S.X₁ 1)
    (hc : (tateProfiniteMap S.X₁ S.X₂ S.f 1).hom c = 0) :
    ∃ x, (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom x = c := by
  have h10 : ¬ (1 : ℤ) ≤ 0 := by norm_num
  -- The identifications `H¹(G, Xᵢ) = colim_W H¹(G/W, Xᵢ^W)`.
  set e₁ := eqToHom (tateProfinite_of_pos S.X₁ 1 h10).symm with he₁
  set e₂ := eqToHom (tateProfinite_of_pos S.X₂ 1 h10).symm
  have he₂inj : Function.Injective e₂.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  -- `c` comes from some layer `W`.
  obtain ⟨W, a, ha⟩ := Concrete.colimit_exists_rep (finiteLayerSystem S.X₁ 1)
    ((eqToHom (tateProfinite_of_pos S.X₁ 1 h10)).hom c)
  have ha' : e₁.hom ((colimit.ι (finiteLayerSystem S.X₁ 1) W).hom a) = c := by
    rw [ha, he₁, ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]
  -- The image of `a` under `X₁ → X₂` vanishes in `H¹(G, X₂)`, hence on some deeper layer `k`.
  have hfa : colimit.ι (finiteLayerSystem S.X₂ 1) W
      ((finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app W a) = 0 := by
    apply he₂inj
    rw [map_zero, ← hc, ← ha']
    exact (congrArg (fun m => m.hom a)
      (colimit_ι_comp_eqToHom_comp_tateProfiniteMap S.X₁ S.X₂ S.f 1 h10 W)).symm
  obtain ⟨k, f, g, hk⟩ := Concrete.colimit_exists_of_rep_eq (finiteLayerSystem S.X₂ 1)
    ((finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app W a)
    (0 : ↑((finiteLayerSystem S.X₂ 1).obj W)) (by rw [hfa, map_zero])
  rw [map_zero] at hk
  -- Pass to the layer `V = k ⊓ U₀ ≤ U₀`: there the representative `a₃` of `c` is killed by
  -- `X₁ → X₂`.
  set V : OpenNormalSubgroup G := k.unop ⊓ U₀
  have hVk : V ≤ k.unop := inf_le_left
  have hVU₀ : (V : Subgroup G) ≤ (U₀ : Subgroup G) := inf_le_right
  set a₃ := ((finiteLayerSystem S.X₁ 1).map (f ≫ (homOfLE hVk).op)).hom a with ha₃def
  have ha₃ : e₁.hom ((colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op V)).hom a₃) = c := by
    rw [← ha', ha₃def, ← ModuleCat.comp_apply ((finiteLayerSystem S.X₁ 1).map _), colimit.w]
  have hfa₃ : ((finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app (Opposite.op V)).hom a₃ = 0 := by
    rw [ha₃def, ← ModuleCat.comp_apply, NatTrans.naturality, Functor.map_comp,
      ModuleCat.comp_apply, ModuleCat.comp_apply]
    rw [show ((finiteLayerSystem S.X₂ 1).map f).hom
      (((finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app W).hom a) = 0 from hk, map_zero]
  -- On the layer `V`, by finite-group Tate exactness, `a₃` is the boundary of some
  -- `z ∈ Ĥ⁰(G/V, X₃)`.
  set iso₁ := TateCohomology.tateCohomologyIsoGroupCohomology
    (Rep.quotientToInvariants S.X₁ (V : Subgroup G)) 1
  have ht : ((_root_.tateCohomologyFunctor ((1 : ℕ) : ℤ)).map
      (fixedRepMap S.X₁ S.X₂ S.f (V : Subgroup G))).hom (iso₁.inv.hom a₃) = 0 := by
    apply (ModuleCat.mono_iff_injective (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants S.X₂ (V : Subgroup G)) 1).hom).mp inferInstance
    rw [map_zero, ← ModuleCat.comp_apply,
      TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology, ModuleCat.comp_apply,
      ← ModuleCat.comp_apply iso₁.inv, Iso.inv_hom_id, ModuleCat.id_apply]
    exact hfa₃
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (TateCohomology.exact₁ (layerShortExact S hS U₀ h₁ h₂ h₃ V hVU₀) 0) _ ht
  -- `z` lifts to `x ∈ Ĥ⁰(G, X₃)`, and `δ x = c`: the layer boundary `δ_V` is the inflation of
  -- `δ_{U₀}` after deflation.
  obtain ⟨x, hx⟩ := tateProfiniteπ_zero_surjective S.X₃ V z
  refine ⟨x, ?_⟩
  have hπ : (tateProfiniteπ S.X₃ 0 le_rfl U₀).hom x
      = (tateProfiniteTransition S.X₃ hVU₀ 0 le_rfl).hom z := by
    rw [← hx]
    exact (congrArg (fun m => m.hom x) (tateProfiniteπ_comp_transition S.X₃ 0 le_rfl hVU₀)).symm
  have hδ := congrArg (fun m => m.hom z)
    (layerδ_eq_deflation_comp S hS U₀ h₁ h₂ h₃ (Opposite.op ⟨V, hVU₀⟩) hVU₀)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hδ
  have hseam : (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom x
      = e₁.hom ((colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op U₀)).hom
          ((TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom.hom
              ((TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0).hom
                ((tateProfiniteπ S.X₃ 0 le_rfl U₀).hom x)))) := by
    rw [tateProfiniteδSeam]
    rfl
  rw [hseam, ← ha₃, ← colimit.w (finiteLayerSystem S.X₁ 1) (homOfLE (show V ≤ U₀ from hVU₀)).op,
    ModuleCat.comp_apply, hπ]
  congr 2
  apply (ModuleCat.mono_iff_injective iso₁.inv).mp inferInstance
  exact (hz.symm.trans hδ).symm

/-- **The Tate sequence is exact at `Ĥ⁰(G, X₃)`, the source of the seam**: for a short exact
sequence `0 → X₁ → X₂ → X₃ → 0` of `G`-modules fixed by `U₀`, with `X₂` finitely generated,
`Ĥ⁰(G, X₂) → Ĥ⁰(G, X₃) → H¹(G, X₁)` is exact, the second map being the seam connecting map
(`ContinuousCohomology.tateProfiniteδSeam`). -/
-- blueprint: thm:tate-seam-exact
theorem tateProfiniteLES_exact₃_seam (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₂] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    (ShortComplex.mk (tateProfiniteMap S.X₂ S.X₃ S.g 0) (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃)
      (tateProfiniteMap_comp_tateProfiniteδSeam S hS U₀ h₁ h₂ h₃)).Exact :=
  (ShortComplex.moduleCat_exact_iff _).mpr
    (exists_tateProfiniteMap_eq_of_tateProfiniteδSeam_eq_zero S hS U₀ h₁ h₂ h₃)

/-- **The Tate sequence is exact at `H¹(G, X₁)`, the target of the seam**: for a short exact
sequence `0 → X₁ → X₂ → X₃ → 0` of `G`-modules fixed by `U₀`, with `X₃` finitely generated,
`Ĥ⁰(G, X₃) → H¹(G, X₁) → H¹(G, X₂)` is exact, the first map being the seam connecting map
(`ContinuousCohomology.tateProfiniteδSeam`). -/
-- blueprint: thm:tate-seam-exact
theorem tateProfiniteLES_exact₁_seam (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₃] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    (ShortComplex.mk (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃) (tateProfiniteMap S.X₁ S.X₂ S.f 1)
      (tateProfiniteδSeam_comp_tateProfiniteMap S hS U₀ h₁ h₂ h₃)).Exact :=
  (ShortComplex.moduleCat_exact_iff _).mpr
    (exists_tateProfiniteδSeam_eq_of_tateProfiniteMap_eq_zero S hS U₀ h₁ h₂ h₃)

/-! ### Exactness of the Tate sequence around the connecting map, in every degree -/

/-- **The composite `Ĥʲ(G, X₂) → Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)` is zero**, in every degree `j`: for a
short exact sequence `0 → X₁ → X₂ → X₃ → 0` of finitely generated `G`-modules fixed by `U₀`, the
coefficient map of `X₂ → X₃` followed by the connecting map `δ : Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)`
(`ContinuousCohomology.tateProfiniteδ`) vanishes. CFT_clean proves this in degrees `j ≤ -1`
(`ContinuousCohomology.tateProfiniteLES_exact₃_w`) and `j ≥ 1`
(`ContinuousCohomology.tateProfiniteMap_comp_δPosDisc`, with
`ContinuousCohomology.tateProfiniteδPosDisc_eq_δPos`); the seam `j = 0` is
`ContinuousCohomology.tateProfiniteMap_comp_tateProfiniteδSeam`. -/
-- blueprint: thm:tate-seam-exact
theorem tateProfiniteMap_comp_tateProfiniteδ [TotallyDisconnectedSpace G]
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) [Module.Finite ℤ S.X₁]
    [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j : ℤ) :
    tateProfiniteMap S.X₂ S.X₃ S.g j ≫ tateProfiniteδ S hS U₀ h₁ h₂ h₃ j = 0 := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [tateProfiniteδ_neg S hS U₀ h₁ h₂ h₃ j (by omega)]
    exact tateProfiniteLES_exact₃_w S hS U₀ h₁ h₂ h₃ j (by omega)
  · rw [tateProfiniteδ_seam S hS U₀ h₁ h₂ h₃]
    exact tateProfiniteMap_comp_tateProfiniteδSeam S hS U₀ h₁ h₂ h₃
  · have hd₁ := TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₁
    have hd₂ := TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₂
    have hd₃ := TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₃
    rw [tateProfiniteδ_pos S hS U₀ h₁ h₂ h₃ j (by omega),
      ← tateProfiniteδPosDisc_eq_δPos S hS hd₁ hd₂ hd₃ U₀ h₁ h₂ h₃ j (by omega)]
    exact tateProfiniteMap_comp_δPosDisc S hS hd₁ hd₂ hd₃ j (by omega)

/-- **The composite `Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁) → Ĥʲ⁺¹(G, X₂)` is zero**, in every degree `j`:
for a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of finitely generated `G`-modules fixed by
`U₀`, the connecting map `δ : Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)` (`ContinuousCohomology.tateProfiniteδ`)
followed by the coefficient map of `X₁ → X₂` vanishes. CFT_clean proves this in degrees
`j ≤ -1` (`ContinuousCohomology.tateProfiniteLES_exact₁_w_neg`) and `j ≥ 1`
(`ContinuousCohomology.tateProfiniteLES_exact₁_w_pos`); the seam `j = 0` is
`ContinuousCohomology.tateProfiniteδSeam_comp_tateProfiniteMap`. -/
-- blueprint: thm:tate-seam-exact
theorem tateProfiniteδ_comp_tateProfiniteMap (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j : ℤ) :
    tateProfiniteδ S hS U₀ h₁ h₂ h₃ j ≫ tateProfiniteMap S.X₁ S.X₂ S.f (j + 1) = 0 := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [tateProfiniteδ_neg S hS U₀ h₁ h₂ h₃ j (by omega)]
    exact tateProfiniteLES_exact₁_w_neg S hS U₀ h₁ h₂ h₃ j (by omega)
  · rw [tateProfiniteδ_seam S hS U₀ h₁ h₂ h₃]
    exact tateProfiniteδSeam_comp_tateProfiniteMap S hS U₀ h₁ h₂ h₃
  · rw [tateProfiniteδ_pos S hS U₀ h₁ h₂ h₃ j (by omega)]
    exact tateProfiniteLES_exact₁_w_pos S hS U₀ h₁ h₂ h₃ j (by omega)

/-- **An element of `Ĥʲ(G, X₃)` killed by `δ` comes from `Ĥʲ(G, X₂)`**, in every degree `j`: for
a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of finitely generated `G`-modules fixed by `U₀`,
an element of `Ĥʲ(G, X₃)` killed by the connecting map `δ : Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)`
(`ContinuousCohomology.tateProfiniteδ`) comes from `Ĥʲ(G, X₂)`. This is the nontrivial half of
exactness at `Ĥʲ(G, X₃)` (`ContinuousCohomology.tateProfiniteLES_exact₃_all`). CFT_clean proves
it in degrees `j ≤ -1` (`ContinuousCohomology.tateProfiniteLES_exact₃`) and `j ≥ 1`
(`ContinuousCohomology.tateProfiniteLES_exact₃_pos_general`, with
`ContinuousCohomology.tateProfiniteδPosDisc_eq_δPos`); the seam `j = 0` is
`ContinuousCohomology.exists_tateProfiniteMap_eq_of_tateProfiniteδSeam_eq_zero`. -/
-- blueprint: thm:tate-seam-exact
theorem exists_tateProfiniteMap_eq_of_tateProfiniteδ_eq_zero [TotallyDisconnectedSpace G]
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) [Module.Finite ℤ S.X₁]
    [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j : ℤ) (y : tateProfinite S.X₃ j)
    (hy : (tateProfiniteδ S hS U₀ h₁ h₂ h₃ j).hom y = 0) :
    ∃ x, (tateProfiniteMap S.X₂ S.X₃ S.g j).hom x = y := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [tateProfiniteδ_neg S hS U₀ h₁ h₂ h₃ j (by omega)] at hy
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (tateProfiniteLES_exact₃ S hS U₀ h₁ h₂ h₃ j (by omega)) y hy
  · rw [tateProfiniteδ_seam S hS U₀ h₁ h₂ h₃] at hy
    exact exists_tateProfiniteMap_eq_of_tateProfiniteδSeam_eq_zero S hS U₀ h₁ h₂ h₃ y hy
  · have hd₁ := TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₁
    have hd₂ := TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₂
    have hd₃ := TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₃
    rw [tateProfiniteδ_pos S hS U₀ h₁ h₂ h₃ j (by omega),
      ← tateProfiniteδPosDisc_eq_δPos S hS hd₁ hd₂ hd₃ U₀ h₁ h₂ h₃ j (by omega)] at hy
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (tateProfiniteLES_exact₃_pos_general S hS hd₁ hd₂ hd₃ j (by omega)) y hy

/-- **An element of `Ĥʲ⁺¹(G, X₁)` killed by `X₁ → X₂` is in the image of `δ`**, in every degree
`j`: for a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of finitely generated `G`-modules fixed by
`U₀`, an element of `Ĥʲ⁺¹(G, X₁)` killed by `X₁ → X₂` is in the image of the connecting map
`δ : Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)` (`ContinuousCohomology.tateProfiniteδ`). This is the nontrivial
half of exactness at `Ĥʲ⁺¹(G, X₁)` (`ContinuousCohomology.tateProfiniteLES_exact₁_all`).
CFT_clean proves it in degrees `j ≤ -1` (`ContinuousCohomology.tateProfiniteLES_exact₁`) and
`j ≥ 1` (`ContinuousCohomology.tateProfiniteLES_exact₁_pos`); the seam `j = 0` is
`ContinuousCohomology.exists_tateProfiniteδSeam_eq_of_tateProfiniteMap_eq_zero`. -/
-- blueprint: thm:tate-seam-exact
theorem exists_tateProfiniteδ_eq_of_tateProfiniteMap_eq_zero (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j : ℤ) (c : tateProfinite S.X₁ (j + 1))
    (hc : (tateProfiniteMap S.X₁ S.X₂ S.f (j + 1)).hom c = 0) :
    ∃ y, (tateProfiniteδ S hS U₀ h₁ h₂ h₃ j).hom y = c := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [tateProfiniteδ_neg S hS U₀ h₁ h₂ h₃ j (by omega)]
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (tateProfiniteLES_exact₁ S hS U₀ h₁ h₂ h₃ j (by omega)) c hc
  · rw [tateProfiniteδ_seam S hS U₀ h₁ h₂ h₃]
    exact exists_tateProfiniteδSeam_eq_of_tateProfiniteMap_eq_zero S hS U₀ h₁ h₂ h₃ c hc
  · rw [tateProfiniteδ_pos S hS U₀ h₁ h₂ h₃ j (by omega)]
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (tateProfiniteLES_exact₁_pos S hS U₀ h₁ h₂ h₃ j (by omega)) c hc

/-- **The Tate sequence is exact at `Ĥʲ(G, X₃)`**, in every degree `j`: for a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of finitely generated `G`-modules fixed by `U₀`,
`Ĥʲ(G, X₂) → Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)` is exact, the second map being the connecting map
(`ContinuousCohomology.tateProfiniteδ`). With `ContinuousCohomology.tateProfiniteLES_exact₁_all`
and CFT_clean's exactness at `Ĥʲ(G, X₂)` (`ContinuousCohomology.tateProfiniteLES_exact₂_all`),
the Tate sequence is exact at every term. -/
-- blueprint: thm:tate-seam-exact
theorem tateProfiniteLES_exact₃_all [TotallyDisconnectedSpace G] (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j : ℤ) :
    (ShortComplex.mk (tateProfiniteMap S.X₂ S.X₃ S.g j) (tateProfiniteδ S hS U₀ h₁ h₂ h₃ j)
      (tateProfiniteMap_comp_tateProfiniteδ S hS U₀ h₁ h₂ h₃ j)).Exact :=
  (ShortComplex.moduleCat_exact_iff _).mpr
    (exists_tateProfiniteMap_eq_of_tateProfiniteδ_eq_zero S hS U₀ h₁ h₂ h₃ j)

/-- **The Tate sequence is exact at `Ĥʲ⁺¹(G, X₁)`**, in every degree `j`: for a short exact
sequence `0 → X₁ → X₂ → X₃ → 0` of finitely generated `G`-modules fixed by `U₀`,
`Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁) → Ĥʲ⁺¹(G, X₂)` is exact, the first map being the connecting map
(`ContinuousCohomology.tateProfiniteδ`). -/
-- blueprint: thm:tate-seam-exact
theorem tateProfiniteLES_exact₁_all (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j : ℤ) :
    (ShortComplex.mk (tateProfiniteδ S hS U₀ h₁ h₂ h₃ j) (tateProfiniteMap S.X₁ S.X₂ S.f (j + 1))
      (tateProfiniteδ_comp_tateProfiniteMap S hS U₀ h₁ h₂ h₃ j)).Exact :=
  (ShortComplex.moduleCat_exact_iff _).mpr
    (exists_tateProfiniteδ_eq_of_tateProfiniteMap_eq_zero S hS U₀ h₁ h₂ h₃ j)

end ContinuousCohomology
