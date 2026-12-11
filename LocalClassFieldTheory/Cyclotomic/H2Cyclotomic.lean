/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Cyclotomic.RootsOfUnityRep
public import LocalClassFieldTheory.Reciprocity
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeGroupLayers
public import CFT.RepresentationTheory.Homological.ContCohomology.PrimeToOrderVanishing
public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsionTateVanish

/-!
# `H²(G_K, μ_n) ≅ Br(K)[n] ≅ (1/n)ℤ/ℤ`

This file proves the degree-2 anchor of local Tate duality: for a nonarchimedean local field `K` and
`n` nonzero in `K` (that is, prime to the characteristic of `K`),
`Ĥ²(G_K, μ_n) ≃+ cyclicTarget n = (1/n)ℤ/ℤ`.

The proof runs the Tate long exact sequence on the Kummer short exact sequence
`0 → μ_n → C_K →ⁿ C_K → 0` (`SeparableClosure.kummerSequence`) in degree 2:
`Ĥ¹(C_K) → Ĥ²(μ_n) →^{incl} Ĥ²(C_K) →^{n·} Ĥ²(C_K)`.
Global Hilbert 90 gives `Ĥ¹(C_K) = 0`, so `incl` is injective; the Kummer map's functoriality
(`TateCohomology.tateProfiniteMap_nsmul`) identifies `Ĥ²(C_K) →^{n·} Ĥ²(C_K)` with multiplication
by `n`, so `Ĥ²(μ_n) ≅ ker(n· : Br(K) → Br(K)) = Br(K)[n]`. This part holds over any field `K`. For
`K` a local field, transporting through the local invariant `brauerAddEquiv : Br(K) ≃+ ℚ/ℤ` lands
on the `n`-torsion `(1/n)ℤ/ℤ = cyclicTarget n`.

## Main definitions

* `LocalField.h2CohMuIso`: the degree-2 cyclotomic anchor `Ĥ²(G_K, μ_n) ≃+ (1/n)ℤ/ℤ`.

## Main statements

* `SeparableClosure.isZero_h1_unitsRep_profinite`: **global Hilbert 90**, `Ĥ¹(G_K, C_K) = 0`,
  assembled from the layerwise `SeparableClosure.isZero_layerCohH1_unitsRep` through the colimit.
* `SeparableClosure.tateProfiniteMap_rootsOfUnityRepIncl_two_injective`: the map
  `Ĥ²(G_K, μ_n) → Ĥ²(G_K, C_K)` induced by `μ_n ⟶ C_K` is injective.
* `SeparableClosure.mem_range_tateProfiniteMap_rootsOfUnityRepIncl_iff`: in every degree `i ≥ 1`,
  the image of `Ĥⁱ(G_K, μ_n) → Ĥⁱ(G_K, C_K)` is the `n`-torsion of `Ĥⁱ(G_K, C_K)`; in degree `2`,
  `Br(K)[n]`.
* `LocalField.h2CohMuIso_apply`: `h2CohMuIso` is the local invariant of the image in `Br(K)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- **Degree-1 reindexing isomorphism** `Ĥ¹(⊤/V, C^V) ≅ H¹(G/V, C^V)`: the degree-1 twin of
`ClassFieldTheory.wholeGroupLayerIso`, bridging the substrate `⊤`-layer `layerCohH1 A ⊤ V` onto
the profinite finite-layer object `groupCohomology (Rep.quotientToInvariants A V) 1`. Same
construction as the degree-2 version, built from the (degree-agnostic) coefficient morphisms
`ClassFieldTheory.wholeGroupCoeffHom` and `ClassFieldTheory.wholeGroupCoeffHomInv` along
`qEquiv V`. -/
noncomputable def wholeGroupLayerIsoOne (A : Rep k G) (V : OpenSubgroup G)
    [(V : Subgroup G).Normal] :
    layerCohH1 A (⊤ : OpenSubgroup G) V le_top ≅
      groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) 1 where
  hom := groupCohomology.map (qEquiv V).symm.toMonoidHom (wholeGroupCoeffHom A V) 1
  inv := groupCohomology.map (qEquiv V).toMonoidHom (wholeGroupCoeffHomInv A V) 1
  hom_inv_id := by
    change groupCohomology.map (qEquiv V).symm.toMonoidHom (wholeGroupCoeffHom A V) 1 ≫
        groupCohomology.map (qEquiv V).toMonoidHom (wholeGroupCoeffHomInv A V) 1 =
        𝟙 (groupCohomology (layerCoeff A (⊤ : OpenSubgroup G) V) 1)
    have hf : ((qEquiv V).symm.toMonoidHom.comp (qEquiv V).toMonoidHom) = MonoidHom.id _ := by
      ext x; simp
    rw [← groupCohomology.map_comp]
    refine Eq.trans (groupCohomology.map_congr (ψ := 𝟙 _) hf ?_ 1)
      (groupCohomology.map_id (n := 1))
    ext x; rfl
  inv_hom_id := by
    change groupCohomology.map (qEquiv V).toMonoidHom (wholeGroupCoeffHomInv A V) 1 ≫
        groupCohomology.map (qEquiv V).symm.toMonoidHom (wholeGroupCoeffHom A V) 1 =
        𝟙 (groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) 1)
    have hf : ((qEquiv V).toMonoidHom.comp (qEquiv V).symm.toMonoidHom) = MonoidHom.id _ := by
      ext x; simp
    rw [← groupCohomology.map_comp]
    refine Eq.trans (groupCohomology.map_congr (ψ := 𝟙 _) hf ?_ 1)
      (groupCohomology.map_id (n := 1))
    ext x; rfl

/-- `n • (1/n) = 0` in `ℚ/ℤ`: the generator of `(1/n)ℤ/ℤ` is killed by `n`. -/
theorem nsmul_cyclicGen_self {n : ℕ} (hn : n ≠ 0) : n • cyclicGen n = 0 := by
  have h := nsmul_cyclicGen_mul (a := n) (q := 1) hn one_ne_zero
  rw [mul_one] at h
  rw [h, cyclicGen, Nat.cast_one, div_one, qmod]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)

/-- The **`n`-torsion of `ℚ/ℤ` is `(1/n)ℤ/ℤ`**: `q ∈ cyclicTarget n ↔ n • q = 0` (for `n ≠ 0`). -/
theorem mem_cyclicTarget_iff_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) {q : QModZ} :
    q ∈ cyclicTarget n ↔ n • q = 0 := by
  have hncast : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  constructor
  · intro hq
    rw [cyclicTarget, AddSubgroup.mem_zmultiples_iff] at hq
    obtain ⟨z, rfl⟩ := hq
    rw [smul_comm, nsmul_cyclicGen_self hn, smul_zero]
  · intro hq
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) q
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff] at hq
    obtain ⟨m, hm⟩ := hq
    rw [cyclicTarget, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m, ?_⟩
    have hr : (m : ℤ) • (1 / (n : ℚ)) = r := by
      have hm' : (m : ℚ) = (n : ℚ) * r := by
        have hthis := hm
        rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hthis
        exact hthis
      rw [zsmul_eq_mul, hm']
      field_simp
    rw [cyclicGen, qmod, ← map_zsmul]
    exact congrArg (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) hr

end ClassFieldTheory

namespace SeparableClosure

open ContinuousCohomology ClassFieldTheory

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- Each finite layer of global `Ĥ¹` vanishes: `H¹(G_K/V, C_K^V) = 0` for `V ◁ G_K` open normal.
This is layerwise Hilbert 90 (`SeparableClosure.isZero_layerCohH1_unitsRep` at `U = ⊤`) transported
onto the finite-layer object through the degree-1 reindexing `wholeGroupLayerIsoOne`. -/
theorem isZero_groupCohomology_quotientToInvariants_unitsRep_one (V : OpenNormalSubgroup G_K) :
    IsZero (groupCohomology (Rep.quotientToInvariants (unitsRep K) (V : Subgroup G_K)) 1) := by
  have : (V.toOpenSubgroup : Subgroup G_K).Normal := V.isNormal'
  have : ((V.toOpenSubgroup : Subgroup G_K).subgroupOf
      ((⊤ : OpenSubgroup G_K) : Subgroup G_K)).Normal := V.isNormal'.subgroupOf _
  refine IsZero.of_iso ?_ (wholeGroupLayerIsoOne (unitsRep K) V.toOpenSubgroup).symm
  exact isZero_layerCohH1_unitsRep K ⊤ V.toOpenSubgroup le_top

/-- **Global Hilbert 90**: `Ĥ¹(G_K, C_K) = 0`. The degree-1 Tate cohomology of `C_K = (Kˢᵉᵖ)ˣ` is
the filtered colimit of the finite layers `H¹(G_K/V, C_K^V)`
(`ContinuousCohomology.tateProfinite_of_pos`), each of which vanishes
(`isZero_groupCohomology_quotientToInvariants_unitsRep_one`), so the colimit is zero. -/
theorem isZero_h1_unitsRep_profinite : IsZero (tateProfinite (unitsRep K) 1) := by
  rw [tateProfinite_of_pos (unitsRep K) 1 (by decide)]
  refine isZero_of_isColimit (colimit.isColimit _) (fun j => ?_)
  induction j using Opposite.rec with | op U => ?_
  exact isZero_groupCohomology_quotientToInvariants_unitsRep_one K U

/-- **`Ĥ²(G_K, μ_n) → Ĥ²(G_K, C_K)` is injective**, for `n` nonzero in `K`: the map induced by the
inclusion `μ_n ⟶ C_K`. In the Tate long exact sequence of the Kummer sequence
(`ContinuousCohomology.tateProfiniteLES_exact₁_pos_general` in degree `1`) its kernel is the image
of the connecting map out of `Ĥ¹(G_K, C_K)`, which vanishes by global Hilbert 90
(`isZero_h1_unitsRep_profinite`). -/
-- blueprint: thm:h2-roots-of-unity-brauer-torsion
theorem tateProfiniteMap_rootsOfUnityRepIncl_two_injective (n : ℕ) [NeZero (n : K)] :
    Function.Injective
      (tateProfiniteMap (rootsOfUnityRep K n) (unitsRep K) (rootsOfUnityRepIncl K n) 2).hom := by
  have hex := tateProfiniteLES_exact₁_pos_general (kummerSequence K n)
    (kummerSequence_shortExact K n) (isDiscrete_rootsOfUnityRep K n) (isDiscrete_unitsRep K)
    (isDiscrete_unitsRep K) 1 le_rfl
  exact (ModuleCat.mono_iff_injective _).1
    (hex.mono_g ((isZero_h1_unitsRep_profinite K).eq_of_src _ _))

/-- **The image of `Ĥⁱ(G_K, μ_n)` in `Ĥⁱ(G_K, C_K)` is the `n`-torsion**, for `n` nonzero in `K`
and every degree `i ≥ 1`: a class `y` lies in the image of the map induced by `μ_n ⟶ C_K` iff
`n • y = 0`. Middle exactness of the Tate long exact sequence of the Kummer sequence
(`ContinuousCohomology.tateProfiniteLES_exact₂_pos_general` in degree `i`) identifies the image
with the kernel of the map induced by `nPowMap = n • 𝟙`, which is `n • 𝟙` on `Ĥⁱ(G_K, C_K)`
(`TateCohomology.tateProfiniteMap_nsmul`). In degree `2` the image is `Br(K)[n]`. -/
-- blueprint: thm:h2-roots-of-unity-brauer-torsion
theorem mem_range_tateProfiniteMap_rootsOfUnityRepIncl_iff (n : ℕ) [NeZero (n : K)] {i : ℤ}
    (hi : 1 ≤ i) {y : tateProfinite (unitsRep K) i} :
    y ∈ LinearMap.range
        (tateProfiniteMap (rootsOfUnityRep K n) (unitsRep K) (rootsOfUnityRepIncl K n) i).hom ↔
      n • y = 0 := by
  have hex := tateProfiniteLES_exact₂_pos_general (kummerSequence K n)
    (kummerSequence_shortExact K n) (isDiscrete_rootsOfUnityRep K n) (isDiscrete_unitsRep K)
    (isDiscrete_unitsRep K) i hi
  have h : LinearMap.range
      (tateProfiniteMap (rootsOfUnityRep K n) (unitsRep K) (rootsOfUnityRepIncl K n) i).hom =
    LinearMap.ker (tateProfiniteMap (unitsRep K) (unitsRep K) (nPowMap K n) i).hom :=
    hex.moduleCat_range_eq_ker
  rw [h, LinearMap.mem_ker, nPowMap, TateCohomology.tateProfiniteMap_nsmul, ModuleCat.hom_nsmul,
    ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]

end SeparableClosure

namespace LocalField

open ContinuousCohomology ClassFieldTheory TateCohomology SeparableClosure

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The degree-2 cyclotomic anchor of local Tate duality**: `Ĥ²(G_K, μ_n) ≃+ (1/n)ℤ/ℤ` for `n`
nonzero in `K` (that is, prime to the characteristic of `K`).

The Tate long exact sequence on the Kummer sequence `0 → μ_n → C_K →ⁿ C_K → 0`
(`SeparableClosure.kummerSequence`) in degree 2 reads
`Ĥ¹(C_K) →ᵟ Ĥ²(μ_n) →^{incl} Ĥ²(C_K) →^{n·} Ĥ²(C_K)`. Global Hilbert 90
(`isZero_h1_unitsRep_profinite`) gives `Ĥ¹(C_K) = 0`, so `δ = 0` and the inclusion is injective
(`tateProfiniteMap_rootsOfUnityRepIncl_two_injective`); middle exactness identifies its image with
the kernel of the Kummer map on `Ĥ²(C_K)`, which is multiplication by `n`
(`mem_range_tateProfiniteMap_rootsOfUnityRepIncl_iff`). Thus `Ĥ²(μ_n) ≅ Br(K)[n]`, and the
local invariant `brauerAddEquiv : Br(K) ≃+ ℚ/ℤ` carries `Br(K)[n]` onto the `n`-torsion
`(1/n)ℤ/ℤ = cyclicTarget n` (`mem_cyclicTarget_iff_nsmul_eq_zero`). The isomorphism sends `x` to the
invariant of its image in `Br(K)` (`h2CohMuIso_apply`). -/
-- blueprint: thm:h2-coh-mu-iso
noncomputable def h2CohMuIso (n : ℕ) [NeZero (n : K)] :
    tateProfinite (rootsOfUnityRep K n) 2 ≃+ cyclicTarget n :=
  have hn : n ≠ 0 := (NeZero.of_neZero_natCast K).out
  AddEquiv.ofBijective
    (((brauerAddEquiv K).toAddMonoidHom.comp (tateProfiniteMap (rootsOfUnityRep K n) (unitsRep K)
        (rootsOfUnityRepIncl K n) 2).hom.toAddMonoidHom).codRestrict (cyclicTarget n)
      fun x => (mem_cyclicTarget_iff_nsmul_eq_zero hn).2 <| by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          LinearMap.toAddMonoidHom_coe]
        rw [← map_nsmul,
          (mem_range_tateProfiniteMap_rootsOfUnityRepIncl_iff K n one_le_two).1 ⟨x, rfl⟩, map_zero])
    ⟨fun x y hxy => tateProfiniteMap_rootsOfUnityRepIncl_two_injective K n
        ((brauerAddEquiv K).injective (congrArg Subtype.val hxy)),
      fun q => by
        obtain ⟨x, hx⟩ := (mem_range_tateProfiniteMap_rootsOfUnityRepIncl_iff K n one_le_two).2
          (show n • (brauerAddEquiv K).symm q = 0 by
            rw [← map_nsmul, (mem_cyclicTarget_iff_nsmul_eq_zero hn).1 q.prop, map_zero])
        refine ⟨x, Subtype.ext ?_⟩
        simp only [AddMonoidHom.codRestrict_apply, AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe]
        rw [hx, AddEquiv.apply_symm_apply]⟩

/-- `h2CohMuIso` sends a class `x ∈ Ĥ²(G_K, μ_n)` to the local invariant `inv_K` of its image in
`Br(K) = Ĥ²(G_K, C_K)` under the map induced by the inclusion `μ_n ⟶ C_K`. -/
-- blueprint: thm:h2-coh-mu-iso
@[simp]
theorem h2CohMuIso_apply (n : ℕ) [NeZero (n : K)] (x : tateProfinite (rootsOfUnityRep K n) 2) :
    (h2CohMuIso K n x : QModZ) = brauerAddEquiv K
      ((tateProfiniteMap (rootsOfUnityRep K n) (unitsRep K) (rootsOfUnityRepIncl K n) 2).hom x) :=
  rfl

end LocalField
