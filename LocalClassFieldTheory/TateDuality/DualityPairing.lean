/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PosFunctorialitySquares
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.OneFunctorialitySquares
public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDisc

/-!
# The duality pairings of a class formation: adjoint, naturality and connecting maps

Let `G` be a profinite group and `C` a formation module for `G`. CFT_clean defines, for a finitely
generated `G`-module `A` and `i ∈ ℤ`, the duality pairing
`⟨x, y⟩ = inv_G(x ∪ y) : Ĥⁱ(G, Hom(A, C)) × Ĥ²⁻ⁱ(G, A) → ℚ/ℤ`, the profinite cup product for the
evaluation pairing `Hom(A, C) ⊗ A → C` followed by the invariant map `inv_G` of the formation
module (`TateCohomology.dualityPairing` for `i ≤ 0`, `TateCohomology.dualityPairing₁` for
`i = 1`, `TateCohomology.dualityPairing₂` for `i ≥ 2`). For `A` also discrete and `ℤ`-free it
defines profinite Tate–Nakayama duality, a topological isomorphism `Ĥⁱ(G, Hom(A, C)) ≅ Ĥ²⁻ⁱ(G, A)^∨`
(`ClassFieldTheory.nakayamaTateProfinite`), through the finite layers. This file proves three
facts about them:

* profinite Tate–Nakayama duality is the adjoint of the duality pairing: it sends `x` to the
  character `y ↦ ⟨x, y⟩` read in `Circle` through `ℚ/ℤ ↪ Circle`;
* the duality pairings are natural in the module: `⟨x, g_* y⟩ = ⟨g^* x, y⟩` for a map `g : L → A`,
  where `g^*` is precomposition with `g`;
* the duality pairing in degree `i ≥ 2` is compatible with the connecting maps of a short exact
  sequence `0 → X₁ → X₂ → X₃ → 0` and of its dual `0 → Hom(X₃, C) → Hom(X₂, C) → Hom(X₁, C) → 0`,
  up to the sign `(-1)ⁱ`: `⟨δ'x, y⟩ = (-1)ⁱ inv_G(x ∪ δy)`, the right-hand side being the duality
  pairing of `X₁` in degree `i - 1`.

## Main statements

* `ClassFieldTheory.toMul_nakayamaTateProfinite_apply_of_nonpos`,
  `ClassFieldTheory.toMul_nakayamaTateProfinite_apply_of_eq_one`,
  `ClassFieldTheory.toMul_nakayamaTateProfinite_apply_of_two_le`: profinite Tate–Nakayama duality
  sends `x` to the character `y ↦ ⟨x, y⟩`.
* `TateCohomology.dualityPairing_tateProfiniteMap`,
  `TateCohomology.dualityPairing₁_tateProfiniteMap`,
  `TateCohomology.dualityPairing₂_tateProfiniteMap`: the duality pairings are natural in the
  module.
* `TateCohomology.dualityPairing₂_tateProfiniteδPosDisc`: the duality pairing and the connecting
  maps.

## Implementation notes

The adjoint statements are read off CFT_clean's identifications of its adjoint pairing maps with
the three regimes of `ClassFieldTheory.nakayamaTateProfinite`, which it proves on the finite
layers to show that those adjoint maps are bijective. The naturality is CFT_clean's
functoriality of the evaluation cup products (`TateCohomology.profiniteEvalCup_functoriality` and
its swapped and both-positive versions), and the connecting maps are CFT_clean's graded Leibniz
rule `ContinuousCohomology.profiniteCup_delta_both_posDisc_neg`, which needs the dual sequence
only to consist of discrete modules, not to be fixed by an open subgroup.

Degrees that are equal but not syntactically equal are identified by `eqToHom`; the lemmas
`ContinuousCohomology.tateProfiniteMap_hom_eqToHom_hom`,
`ContinuousCohomology.tateProfiniteδ_hom_eqToHom_hom` and
`ContinuousCohomology.profiniteCupSwapped_hom_tmul_eq_eqToHom_hom` move these identifications past
the coefficient maps, the connecting maps and the swapped cup product.

This file realises the node `thm:nakayama-pairing` of blueprint chapter `chap:poitou-tate`, the
input of the Stage 4 node `thm:duality-naturality`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §4 (the cup
  product) and Chapter III, §1 (duality for class formations)

## Tags

Tate–Nakayama duality, duality pairing, cup product, connecting homomorphism, class formation
-/

@[expose] public section

open CategoryTheory MonoidalCategory ClassFieldTheory ContinuousCohomology TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-! ### Degree identifications -/

namespace ContinuousCohomology

omit [TotallyDisconnectedSpace G] in
/-- **The coefficient maps commute with the identification of equal degrees**: for a map
`f : A → B` and `j = j'`, reading `y ∈ Ĥʲ(G, A)` in degree `j'` and then applying
`f_* : Ĥʲ'(G, A) → Ĥʲ'(G, B)` is applying `f_*` in degree `j` and then reading the result in
degree `j'`. -/
-- blueprint: thm:nakayama-pairing
theorem tateProfiniteMap_hom_eqToHom_hom (A B : Rep ℤ G) (f : A ⟶ B) {j j' : ℤ} (h : j = j')
    (y : tateProfinite A j) :
    (tateProfiniteMap A B f j').hom ((eqToHom (congrArg (tateProfinite A) h)).hom y) =
      (eqToHom (congrArg (tateProfinite B) h)).hom ((tateProfiniteMap A B f j).hom y) := by
  subst h
  simp

omit [TotallyDisconnectedSpace G] in
/-- **The connecting maps commute with the identification of equal degrees**: for a short exact
sequence `0 → X₁ → X₂ → X₃ → 0` fixed by an open normal subgroup and `j = j'`, the connecting map
`δ : Ĥʲ'(G, X₃) → Ĥʲ'⁺¹(G, X₁)` applied to `y ∈ Ĥʲ(G, X₃)` read in degree `j'` is the connecting
map in degree `j` followed by the identification of `Ĥʲ⁺¹(G, X₁)` with `Ĥʲ'⁺¹(G, X₁)`. -/
-- blueprint: thm:nakayama-pairing
theorem tateProfiniteδ_hom_eqToHom_hom (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G) (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) {j j' : ℤ}
    (h : j = j') (y : tateProfinite S.X₃ j) :
    (tateProfiniteδ S hS U₀ h₁ h₂ h₃ j').hom ((eqToHom (congrArg (tateProfinite S.X₃) h)).hom y) =
      (eqToHom (congrArg (fun k => tateProfinite S.X₁ (k + 1)) h)).hom
        ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ j).hom y) := by
  subst h
  simp

omit [TotallyDisconnectedSpace G] in
/-- **The swapped cup product and the identification of equal degrees**: for `p = p'` and
`q = q'`, the swapped profinite cup product (`ContinuousCohomology.profiniteCupSwapped`) of
`a ∈ Ĥᵖ(G, D)` and `b ∈ Ĥ^q(G, M)` is the cup product in degrees `(p', q')` of `a` and `b` read
in those degrees, read back in degree `p + q`. -/
-- blueprint: thm:nakayama-pairing
theorem profiniteCupSwapped_hom_tmul_eq_eqToHom_hom (D M C : Rep ℤ G) (φ : D ⊗ M ⟶ C)
    {p p' q q' : ℤ} (hp : p = p') (hq : q = q') (h₁ : 1 ≤ p) (h₂ : q ≤ 0) (h₃ : 1 ≤ p + q)
    (h₁' : 1 ≤ p') (h₂' : q' ≤ 0) (h₃' : 1 ≤ p' + q') (a : tateProfinite D p)
    (b : tateProfinite M q) :
    (profiniteCupSwapped D M C φ p q h₁ h₂ h₃).hom (a ⊗ₜ[ℤ] b) =
      (eqToHom (congrArg (tateProfinite C) (by rw [hp, hq]))).hom
        ((profiniteCupSwapped D M C φ p' q' h₁' h₂' h₃').hom
          ((eqToHom (congrArg (tateProfinite D) hp)).hom a ⊗ₜ[ℤ]
            (eqToHom (congrArg (tateProfinite M) hq)).hom b)) := by
  subst hp hq
  simp

end ContinuousCohomology

/-! ### Tate–Nakayama duality is the adjoint of the duality pairing -/

namespace TateCohomology

/-- **Characters of a finite group read through the algebraic dual**: for a finite discrete
abelian group `M`, a continuous character `χ` of `M` takes at `y` the value
`qCircleHom (ψ y)`, where `ψ = (algDualPontryaginEquiv M).symm χ : M →+ ℚ/ℤ` is the algebraic
character corresponding to `χ`. -/
-- blueprint: thm:nakayama-pairing
theorem qCircleHom_algDualPontryaginEquiv_symm_apply {M : Type} [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [Finite M]
    (χ : Additive (PontryaginDual (Multiplicative M))) (y : M) :
    qCircleHom (Multiplicative.ofAdd ((algDualPontryaginEquiv M).symm χ y)) =
      χ.toMul (Multiplicative.ofAdd y) := by
  have h := (characterModulePontryaginDualEquiv M).apply_symm_apply χ.toMul
  rw [characterModulePontryaginDualEquiv_apply] at h
  conv_rhs => rw [← h]
  rfl

end TateCohomology

namespace ClassFieldTheory

/-- **Profinite Tate–Nakayama duality is the adjoint of the duality pairing, in degrees
`i ≤ 0`**: for a finitely generated `ℤ`-free discrete `A`, the profinite Tate–Nakayama isomorphism
`ClassFieldTheory.nakayamaTateProfiniteNonpos` sends `x ∈ Ĥⁱ(G, Hom(A, C))` to the character
`y ↦ qCircleHom ⟨x, y⟩` of `Ĥ²⁻ⁱ(G, A)`, where `⟨x, y⟩ = inv_G(x ∪ y)` is CFT_clean's duality
pairing `TateCohomology.dualityPairing`. Both sides are read on the finite layers: every `y` is
inflated from a layer fixing `A` (`TateCohomology.exists_trivializing_layer_rep_aSide`), where
CFT_clean identifies the two characters with the finite-layer pairing. -/
-- blueprint: thm:nakayama-pairing
theorem toMul_nakayamaTateProfiniteNonpos_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fm : FormationModule C) (hCd : IsDiscrete C) (i : ℤ)
    (hi : i ≤ 0) (x : tateProfinite (homRep A C) i) (y : tateProfinite A (2 - i)) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    (nakayamaTateProfiniteNonpos A hA fm i hi x).toMul (Multiplicative.ofAdd y) =
      qCircleHom (Multiplicative.ofAdd (dualityPairing A C fm hCd i hi x y)) := by
  let := homTateTopologyAll A hA fm i
  let := aSideTopology A (2 - i)
  obtain ⟨V, yU, rfl⟩ := exists_trivializing_layer_rep_aSide A hA (2 - i) (by omega) y
  -- the character at a class inflated from the layer `V` is its restriction to that layer
  have h : Additive.toMul (nakayamaTateProfiniteNonpos A hA fm i hi x)
        (Multiplicative.ofAdd
          ((tateProfiniteι A (2 - i) (by omega) ((trivializingProperty A).ι.obj V)).hom yU))
      = aLayerPontryaginDualLeg A (2 - i) (by omega) ((trivializingProperty A).ι.obj V)
          (Additive.toMul (nakayamaTateProfiniteNonpos A hA fm i hi x))
          (Multiplicative.ofAdd yU) := by
    simp only [aLayerPontryaginDualLeg, PontryaginDual.map_apply, layerHomToMulCont_apply,
      toAdd_ofAdd]
    rfl
  rw [h, aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos A hA fm i hi V x,
    dualityPairing_reflection A C fm hCd i hi _ x yU]
  exact finiteLayerDualityPairing_eq_cofinalHomSideNonpos A C hA fm i hi V.obj V.property
    (tateProfiniteπ ((Rep.ihom A).obj C) i hi ((trivializingProperty A).ι.obj V) x) yU

/-- **Profinite Tate–Nakayama duality is the adjoint of the duality pairing, in degree `1`**: for
a finitely generated `ℤ`-free discrete `A`, the additive isomorphism
`ClassFieldTheory.nakayamaTateProfiniteOneAddEquiv` underlying degree-`1` profinite Tate–Nakayama
duality sends `x ∈ Ĥ¹(G, Hom(A, C))` to the character `y ↦ qCircleHom ⟨x, y⟩` of `Ĥ¹(G, A)`,
where `⟨x, y⟩` is CFT_clean's duality pairing `TateCohomology.dualityPairing₁`. Both sides are
read on the layer `ClassFieldTheory.nakayamaTateOneLayer A hA` at which CFT_clean assembles the
isomorphism. -/
-- blueprint: thm:nakayama-pairing
theorem toMul_nakayamaTateProfiniteOneAddEquiv_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fm : FormationModule C) (hCd : IsDiscrete C)
    (x : tateProfinite (homRep A C) 1) (y : tateProfinite A (2 - 1)) :
    letI := aSideTopology A (2 - 1)
    (nakayamaTateProfiniteOneAddEquiv A hA fm x).toMul (Multiplicative.ofAdd y) =
      qCircleHom (Multiplicative.ofAdd (dualityPairing₁ A C fm hCd x y)) := by
  have htriv := nakayamaTateOneLayer_triv A hA
  let : TopologicalSpace ↥(tateProfinite A (2 - 1)) := aSideTopology A (2 - 1)
  have : DiscreteTopology ↥(tateProfinite A (2 - 1)) := ⟨dite_eq_right (by norm_num)⟩
  let : TopologicalSpace ↥(groupCohomology
    (Rep.quotientToInvariants A (nakayamaTateOneLayer A hA : Subgroup G)) 1) := ⊥
  have : DiscreteTopology ↥(groupCohomology
    (Rep.quotientToInvariants A (nakayamaTateOneLayer A hA : Subgroup G)) 1) := ⟨rfl⟩
  have : Finite ↥(groupCohomology
    (Rep.quotientToInvariants A (nakayamaTateOneLayer A hA : Subgroup G)) 1) :=
    finite_degOneALayer A fm _
  -- the pairing read on the layer `nakayamaTateOneLayer A hA`
  have hpair : dualityPairing₁ A C fm hCd x y
      = finiteLayerDualityPairing₁ A C fm _
          (homStationaryLegAddEquiv A hA fm _ htriv x) (aSideStationaryLegOne A _ htriv y) := by
    have h := dualityPairing₁_reflection A C fm hCd _
      (homStationaryLegAddEquiv A hA fm _ htriv x) (aSideStationaryLegOne A _ htriv y)
    rw [← homStationaryLegAddEquiv_symm_apply A C hA fm _ htriv,
      ← aSideStationaryLegOne_symm_apply A _ htriv (aSideStationaryLegOne A _ htriv y),
      AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply] at h
    exact h
  rw [hpair, finiteLayerDualityPairing₁_eq_pontryagin A C fm _ htriv,
    nakayamaTateProfiniteOneAddEquiv_apply, toMul_addPontryaginDualCongr,
    PontryaginDual.map_apply, qCircleHom_algDualPontryaginEquiv_symm_apply]
  rfl

/-- **Profinite Tate–Nakayama duality is the adjoint of the duality pairing, in degrees
`i ≥ 2`**: for a finitely generated `ℤ`-free discrete `A`, the profinite Tate–Nakayama isomorphism
`ClassFieldTheory.nakayamaTateProfinitePos` sends `x ∈ Ĥⁱ(G, Hom(A, C))` to the character
`y ↦ qCircleHom ⟨x, y⟩` of `Ĥ²⁻ⁱ(G, A)`, where `⟨x, y⟩` is CFT_clean's duality pairing
`TateCohomology.dualityPairing₂`. This is CFT_clean's identification of the continuous adjoint of
the duality pairing with profinite Tate–Nakayama duality
(`TateCohomology.thetaGeTwoCts_eq_targetDualEquiv_nakayamaTateProfinitePos`), read through its
identification of the two duals of `Ĥ²⁻ⁱ(G, A)`
(`TateCohomology.nakayamaTateProfinitePosTargetDualEquiv`). -/
-- blueprint: thm:nakayama-pairing
theorem toMul_nakayamaTateProfinitePos_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fm : FormationModule C) (hCd : IsDiscrete C) (i : ℤ)
    (hi : 2 ≤ i) (x : tateProfinite (homRep A C) i) (y : tateProfinite A (2 - i)) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    (nakayamaTateProfinitePos A hA fm i hi x).toMul (Multiplicative.ofAdd y) =
      qCircleHom (Multiplicative.ofAdd (dualityPairing₂ A C fm hCd i hi x y)) := by
  let := homTateTopologyAll A hA fm i
  let := aSideTopology A (2 - i)
  have hj : (2 - i : ℤ) ≤ 0 := by omega
  let T := tateProfiniteTransportGrp A (2 - i) hj
  have h := DFunLike.congr_fun (thetaGeTwoCts_eq_targetDualEquiv_nakayamaTateProfinitePos A C hA fm
    hCd i hi hj T.addEquiv T.π_apply ((TateDisc.equiv (homRep A C) i).symm x)) (T.addEquiv.symm y)
  rw [nakayamaTateProfinitePosTargetDualEquiv_apply, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, thetaGeTwoCts_apply_apply, QModZd.ofHom_apply,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, thetaGeTwo_eq_dualityPairing₂] at h
  -- the character corresponding to `x` is `qzChar` of the `ℚ/ℤ`-valued character it defines
  set φ := tateProfinitePosPontryaginContinuousQModZEquiv A i hj
    (nakayamaTateProfinitePos A hA fm i hi x)
  have hφ : continuousQModZToPontryaginHom A i hj φ = nakayamaTateProfinitePos A hA fm i hi x :=
    (AddEquiv.ofBijective (continuousQModZToPontryaginHom A i hj)
      ⟨continuousQModZToPontryaginHom_injective A i hj,
        continuousQModZToPontryaginHom_surjective A i hj⟩).apply_symm_apply _
  rw [← hφ, h]
  exact qzChar_apply A i hj φ (Multiplicative.ofAdd y)

/-- **Profinite Tate–Nakayama duality is the adjoint of the duality pairing, in degrees
`i ≤ 0`**: `ClassFieldTheory.nakayamaTateProfinite` sends `x ∈ Ĥⁱ(G, Hom(A, C))` to the character
`y ↦ qCircleHom ⟨x, y⟩` of `Ĥ²⁻ⁱ(G, A)`, with `⟨x, y⟩` CFT_clean's duality pairing
`TateCohomology.dualityPairing`. -/
-- blueprint: thm:nakayama-pairing
theorem toMul_nakayamaTateProfinite_apply_of_nonpos (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fm : FormationModule C) (hCd : IsDiscrete C) {i : ℤ}
    (hi : i ≤ 0) (x : tateProfinite (homRep A C) i) (y : tateProfinite A (2 - i)) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    (nakayamaTateProfinite A hA fm i x).toMul (Multiplicative.ofAdd y) =
      qCircleHom (Multiplicative.ofAdd (dualityPairing A C fm hCd i hi x y)) := by
  rw [nakayamaTateProfinite, dite_eq_left hi]
  exact toMul_nakayamaTateProfiniteNonpos_apply A C hA fm hCd i hi x y

/-- **Profinite Tate–Nakayama duality is the adjoint of the duality pairing, in degree `1`**:
`ClassFieldTheory.nakayamaTateProfinite` sends `x ∈ Ĥⁱ(G, Hom(A, C))`, `i = 1`, to the character
`y ↦ qCircleHom ⟨x, y⟩` of `Ĥ²⁻ⁱ(G, A)`, with `⟨x, y⟩` CFT_clean's duality pairing
`TateCohomology.dualityPairing₁`, which pairs the degree-`1` groups (so `x` and `y` are read in
degree `1` through `eqToHom`). -/
-- blueprint: thm:nakayama-pairing
theorem toMul_nakayamaTateProfinite_apply_of_eq_one (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fm : FormationModule C) (hCd : IsDiscrete C) {i : ℤ}
    (hi : i = 1) (x : tateProfinite (homRep A C) i) (y : tateProfinite A (2 - i)) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    (nakayamaTateProfinite A hA fm i x).toMul (Multiplicative.ofAdd y) =
      qCircleHom (Multiplicative.ofAdd (dualityPairing₁ A C fm hCd
        ((eqToHom (congrArg (tateProfinite (homRep A C)) hi)).hom x)
        ((eqToHom (congrArg (tateProfinite A) (show 2 - i = 1 by omega))).hom y))) := by
  subst hi
  rw [nakayamaTateProfinite, dite_eq_right (by norm_num), dite_eq_left rfl,
    nakayamaTateProfiniteOne]
  exact toMul_nakayamaTateProfiniteOneAddEquiv_apply A C hA fm hCd x y

/-- **Profinite Tate–Nakayama duality is the adjoint of the duality pairing, in degrees
`i ≥ 2`**: `ClassFieldTheory.nakayamaTateProfinite` sends `x ∈ Ĥⁱ(G, Hom(A, C))` to the character
`y ↦ qCircleHom ⟨x, y⟩` of `Ĥ²⁻ⁱ(G, A)`, with `⟨x, y⟩` CFT_clean's duality pairing
`TateCohomology.dualityPairing₂`. -/
-- blueprint: thm:nakayama-pairing
theorem toMul_nakayamaTateProfinite_apply_of_two_le (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fm : FormationModule C) (hCd : IsDiscrete C) {i : ℤ}
    (hi : 2 ≤ i) (x : tateProfinite (homRep A C) i) (y : tateProfinite A (2 - i)) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    (nakayamaTateProfinite A hA fm i x).toMul (Multiplicative.ofAdd y) =
      qCircleHom (Multiplicative.ofAdd (dualityPairing₂ A C fm hCd i hi x y)) := by
  rw [nakayamaTateProfinite, dite_eq_right (by omega), dite_eq_right (by omega)]
  exact toMul_nakayamaTateProfinitePos_apply A C hA fm hCd i hi x y

end ClassFieldTheory

/-! ### Naturality of the duality pairings in the module -/

namespace TateCohomology

/-- **The duality pairing is natural in the module, in degrees `i ≤ 0`**: for a map `g : L → A`
of finitely generated `G`-modules, `x ∈ Ĥⁱ(G, Hom(A, C))` and `y ∈ Ĥ²⁻ⁱ(G, L)`,
`⟨x, g_* y⟩ = ⟨g^* x, y⟩`, where `g^* : Hom(A, C) → Hom(L, C)` is precomposition with `g`
(`TateCohomology.ihomPrecomp`). This is CFT_clean's functoriality of the evaluation cup product
(`TateCohomology.profiniteEvalCup_functoriality`). -/
-- blueprint: thm:nakayama-pairing
theorem dualityPairing_tateProfiniteMap {L A : Rep ℤ G} [Module.Finite ℤ L] [Module.Finite ℤ A]
    (C : Rep ℤ G) (fm : FormationModule C) (hCd : IsDiscrete C) (g : L ⟶ A) (i : ℤ)
    (hi : i ≤ 0) (x : tateProfinite (homRep A C) i) (y : tateProfinite L (2 - i)) :
    dualityPairing A C fm hCd i hi x ((tateProfiniteMap L A g (2 - i)).hom y) =
      dualityPairing L C fm hCd i hi
        ((tateProfiniteMap (homRep A C) (homRep L C) (ihomPrecomp g C) i).hom x) y := by
  have h := profiniteEvalCup_functoriality C g i (2 - i) hi (by omega) (by omega) _ _
    (Classical.choose_spec (exists_profiniteCupPairing (homRep L C) L C
      (groupCohomology.evalPairing L C) i (2 - i) hi (by omega) (by omega)))
    (Classical.choose_spec (exists_profiniteCupPairing (homRep A C) A C
      (groupCohomology.evalPairing A C) i (2 - i) hi (by omega) (by omega)))
  have h' := congrArg (fun t => t.hom (x ⊗ₜ[ℤ] y)) h
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at h'
  rw [dualityPairing_apply, dualityPairing_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ihomPrecomp_eq_app, h']

/-- **The duality pairing is natural in the module, in degree `1`**: for a map `g : L → A` of
finitely generated `G`-modules, `x ∈ Ĥ¹(G, Hom(A, C))` and `y ∈ Ĥ¹(G, L)`,
`⟨x, g_* y⟩ = ⟨g^* x, y⟩`, where `g^*` is precomposition with `g`
(`TateCohomology.ihomPrecomp`). This is CFT_clean's functoriality of the both-positive evaluation
cup product (`TateCohomology.profiniteEvalCupBothPos_functoriality`). -/
-- blueprint: thm:nakayama-pairing
theorem dualityPairing₁_tateProfiniteMap {L A : Rep ℤ G} [Module.Finite ℤ L] [Module.Finite ℤ A]
    (C : Rep ℤ G) (fm : FormationModule C) (hCd : IsDiscrete C) (g : L ⟶ A)
    (x : tateProfinite (homRep A C) 1) (y : tateProfinite L 1) :
    dualityPairing₁ A C fm hCd x ((tateProfiniteMap L A g 1).hom y) =
      dualityPairing₁ L C fm hCd
        ((tateProfiniteMap (homRep A C) (homRep L C) (ihomPrecomp g C) 1).hom x) y := by
  obtain ⟨cupL, hcupL⟩ := exists_isProfiniteEvalCupPairingBothPos (homRep L C) L C
    (evalPairingHomRep L C) 1 1 le_rfl le_rfl
  obtain ⟨cupA, hcupA⟩ := exists_isProfiniteEvalCupPairingBothPos (homRep A C) A C
    (evalPairingHomRep A C) 1 1 le_rfl le_rfl
  have h := profiniteEvalCupBothPos_functoriality C g 1 1 le_rfl le_rfl cupL cupA hcupL hcupA
  have h' := congrArg (fun t => t.hom (x ⊗ₜ[ℤ] y)) h
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at h'
  have hdeg : tateProfinite C (1 + 1) = tateProfinite C 2 := by norm_num
  rw [dualityPairing₁_eq_invG_cup A C fm hCd cupA hcupA hdeg,
    dualityPairing₁_eq_invG_cup L C fm hCd cupL hcupL hdeg, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ihomPrecomp_eq_app, h']

/-- **The duality pairing is natural in the module, in degrees `i ≥ 2`**: for a map `g : L → A`
of finitely generated `G`-modules, `x ∈ Ĥⁱ(G, Hom(A, C))` and `y ∈ Ĥ²⁻ⁱ(G, L)`,
`⟨x, g_* y⟩ = ⟨g^* x, y⟩`, where `g^*` is precomposition with `g`
(`TateCohomology.ihomPrecomp`). This is CFT_clean's functoriality of the swapped evaluation cup
product (`TateCohomology.profiniteEvalCupSwapped_functoriality`). -/
-- blueprint: thm:nakayama-pairing
theorem dualityPairing₂_tateProfiniteMap {L A : Rep ℤ G} [Module.Finite ℤ L] [Module.Finite ℤ A]
    (C : Rep ℤ G) (fm : FormationModule C) (hCd : IsDiscrete C) (g : L ⟶ A) (i : ℤ)
    (hi : 2 ≤ i) (x : tateProfinite (homRep A C) i) (y : tateProfinite L (2 - i)) :
    dualityPairing₂ A C fm hCd i hi x ((tateProfiniteMap L A g (2 - i)).hom y) =
      dualityPairing₂ L C fm hCd i hi
        ((tateProfiniteMap (homRep A C) (homRep L C) (ihomPrecomp g C) i).hom x) y := by
  have h := profiniteEvalCupSwapped_functoriality C g i (2 - i) (by omega) (by omega)
    (by omega) _ _
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep L C) L C (evalPairingHomRep L C) i
      (2 - i) (by omega) (by omega) (by omega))
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep A C) A C (evalPairingHomRep A C) i
      (2 - i) (by omega) (by omega) (by omega))
  have h' := congrArg (fun t => t.hom (x ⊗ₜ[ℤ] y)) h
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at h'
  rw [dualityPairing₂_apply, dualityPairing₂_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ihomPrecomp_eq_app, h']

end TateCohomology

/-! ### The duality pairing and the connecting maps -/

namespace TateCohomology

/-- Two identifications of equal objects of `ModuleCat ℤ`, one after the other, are one. -/
private theorem eqToHom_hom_eqToHom_hom {X Y Z : ModuleCat.{0} ℤ} (h₁ : X = Y) (h₂ : Y = Z)
    (x : X) : (eqToHom h₂).hom ((eqToHom h₁).hom x) = (eqToHom (h₁.trans h₂)).hom x := by
  rw [← ModuleCat.comp_apply, eqToHom_trans]

/-- **The degree-`1` duality pairing through any both-positive evaluation cup product**: for
degrees `p = 1` and `q = 1` and a profinite evaluation cup product
`Ĥᵖ(G, Hom(A, C)) ⊗ Ĥ^q(G, A) → Ĥᵖ⁺^q(G, C)` (`ContinuousCohomology.IsProfiniteEvalCupPairing`),
the duality pairing `TateCohomology.dualityPairing₁` of `x` and `y` read in degree `1` is the
invariant of their cup product. It is CFT_clean's `TateCohomology.dualityPairing₁_eq_invG_cup`,
with the degrees left free so that callers can keep their own spelling of `1`. -/
-- blueprint: thm:nakayama-pairing
theorem dualityPairing₁_eqToHom_hom_eq_invG (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fm : FormationModule C) (hCd : IsDiscrete C) {p q : ℤ} (hp : p = 1) (hq : q = 1)
    (cup : tateProfinite (homRep A C) p ⊗ tateProfinite A q ⟶ tateProfinite C (p + q))
    (hcup : IsProfiniteEvalCupPairing (homRep A C) A C (evalPairingHomRep A C) p q cup)
    (x : tateProfinite (homRep A C) p) (y : tateProfinite A q) :
    dualityPairing₁ A C fm hCd ((eqToHom (congrArg (tateProfinite (homRep A C)) hp)).hom x)
        ((eqToHom (congrArg (tateProfinite A) hq)).hom y) =
      invG C fm hCd
        ((cup ≫ eqToHom (congrArg (tateProfinite C) (show p + q = 2 by omega))).hom
          (x ⊗ₜ[ℤ] y)) := by
  subst hp hq
  rw [eqToHom_refl, eqToHom_refl, ModuleCat.id_apply, ModuleCat.id_apply]
  exact dualityPairing₁_eq_invG_cup A C fm hCd cup hcup _ x y

/-- **The duality pairing and the connecting maps** (the graded Leibniz rule), in degrees
`i ≥ 2`. Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence of `G`-modules fixed by an open
normal subgroup `U₀`, with `X₃` finitely generated, whose dual
`0 → Hom(X₃, C) → Hom(X₂, C) → Hom(X₁, C) → 0` (`TateCohomology.ihomShortComplex`) is short
exact and consists of discrete modules. For `x ∈ Ĥⁱ⁻¹(G, Hom(X₁, C))` and `y ∈ Ĥ²⁻ⁱ(G, X₃)`,
`⟨δ'x, y⟩ = (-1)ⁱ inv_G(x ∪ δy)`, where `δ'` and `δ` are the connecting maps of the dual sequence
(`ContinuousCohomology.tateProfiniteδPosDisc`, positive degrees) and of the sequence
(`ContinuousCohomology.tateProfiniteδ`), `⟨-, -⟩` is CFT_clean's duality pairing
`TateCohomology.dualityPairing₂` of `X₃`, and `∪` is any profinite evaluation cup product of
`X₁` in degrees `(i - 1, 2 - (i - 1))` (`ContinuousCohomology.IsProfiniteEvalCupPairing`).

This is CFT_clean's `ContinuousCohomology.profiniteCup_delta_both_posDisc_neg` for the evaluation
pairings, whose compatibilities are the naturality of evaluation
(`groupCohomology.evalPairing_pre`), pushed through the invariant map. -/
-- blueprint: thm:nakayama-pairing
theorem dualityPairing₂_tateProfiniteδPosDisc (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₃] (C : Rep ℤ G) (fm : FormationModule C) (hCd : IsDiscrete C)
    (U₀ : OpenNormalSubgroup G) (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (hS' : (ihomShortComplex S C).ShortExact) (hd₃ : IsDiscrete (homRep S.X₃ C))
    (hd₂ : IsDiscrete (homRep S.X₂ C)) (hd₁ : IsDiscrete (homRep S.X₁ C)) (i : ℤ) (hi : 2 ≤ i)
    (cup : tateProfinite (homRep S.X₁ C) (i - 1) ⊗ tateProfinite S.X₁ (2 - (i - 1)) ⟶
      tateProfinite C (i - 1 + (2 - (i - 1))))
    (hcup : IsProfiniteEvalCupPairing (homRep S.X₁ C) S.X₁ C (evalPairingHomRep S.X₁ C)
      (i - 1) (2 - (i - 1)) cup)
    (x : tateProfinite (homRep S.X₁ C) (i - 1)) (y : tateProfinite S.X₃ (2 - i)) :
    dualityPairing₂ S.X₃ C fm hCd i hi
        ((eqToHom (congrArg (tateProfinite (homRep S.X₃ C)) (show i - 1 + 1 = i by ring))).hom
          ((tateProfiniteδPosDisc (ihomShortComplex S C) hS' hd₃ hd₂ hd₁ (i - 1)
            (by omega)).hom x)) y =
      ((-1 : ℤ) ^ i.natAbs) • invG C fm hCd
        ((cup ≫ eqToHom (congrArg (tateProfinite C) (show i - 1 + (2 - (i - 1)) = 2 by ring))).hom
          (x ⊗ₜ[ℤ] (eqToHom (congrArg (tateProfinite S.X₁)
            (show 2 - i + 1 = 2 - (i - 1) by ring))).hom
            ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ (2 - i)).hom y))) := by
  -- the evaluation pairing of `X₂` kills `Hom(X₃, C) ⊗ X₁`
  have hann : MonoidalCategory.tensorHom ((MonoidalClosed.pre S.g).app C) S.f ≫
      groupCohomology.evalPairing S.X₂ C = 0 := by
    rw [← Category.id_comp ((MonoidalClosed.pre S.g).app C), ← Category.comp_id S.f,
      ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
      ← groupCohomology.evalPairing_pre, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, S.zero,
      MonoidalCategory.id_tensorHom, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]
  -- the graded Leibniz rule, with `y` read in degree `(2 - (i - 1)) - 1`
  have h := congrArg (fun z => invG C fm hCd ((eqToHom (congrArg (tateProfinite C)
      (show i - 1 + (2 - (i - 1)) = 2 by ring))).hom z))
    (profiniteCup_delta_both_posDisc_neg (ihomShortComplex S C) S hS' hS C
      (groupCohomology.evalPairing S.X₂ C) (evalPairingHomRep S.X₃ C)
      (groupCohomology.evalPairing S.X₁ C) hann (groupCohomology.evalPairing_pre C S.f)
      (groupCohomology.evalPairing_pre C S.g).symm hd₃ hd₂ hd₁ U₀ h₁ h₂ h₃ (i - 1)
      (2 - (i - 1)) (by ring) (by omega)
      (profiniteCupSwapped (homRep S.X₃ C) S.X₃ C (evalPairingHomRep S.X₃ C)
        (i - 1 + 1) (2 - (i - 1) - 1) (by omega) (by omega) (by omega)) cup
      (isProfiniteEvalCupPairing_profiniteCupSwapped _ _ _ _ _ _ _ _ _) hcup x
      ((eqToHom (congrArg (tateProfinite S.X₃) (show 2 - i = 2 - (i - 1) - 1 by ring))).hom y))
  simp only [map_add, map_zero] at h
  rw [tateProfiniteδ_hom_eqToHom_hom (h := by ring), profiniteCupSwapped_hom_tmul_eq_eqToHom_hom
    _ _ _ _ (show i - 1 + 1 = i by ring) (show 2 - (i - 1) - 1 = 2 - i by ring) _ _ _ (by omega)
    (by omega) (by omega)] at h
  simp only [eqToHom_hom_eqToHom_hom, eqToHom_refl, ModuleCat.id_apply, map_zsmul] at h
  have hsign : ((-1 : ℤ) ^ i.natAbs) = -((-1 : ℤ) ^ (i - 1).natAbs) := by
    rw [show i.natAbs = (i - 1).natAbs + 1 by omega, pow_succ, mul_neg_one]
  rw [dualityPairing₂_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, hsign, neg_smul,
    ← eq_neg_of_add_eq_zero_left h]

end TateCohomology
