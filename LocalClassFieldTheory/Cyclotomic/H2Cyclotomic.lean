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
`n` prime to the residue characteristic,
`Ĥ²(G_K, μ_n) ≃+ cyclicTarget n = (1/n)ℤ/ℤ`.

The proof runs the Tate long exact sequence on the Kummer short exact sequence
`0 → μ_n → C_K →ⁿ C_K → 0` (`SeparableClosure.kummerSequence`) in degree 2:
`Ĥ¹(C_K) → Ĥ²(μ_n) →^{incl} Ĥ²(C_K) →^{n·} Ĥ²(C_K)`.
Global Hilbert 90 gives `Ĥ¹(C_K) = 0`, so `incl` is injective; the Kummer map's functoriality
(`tateProfiniteMap_nsmul`) identifies `Ĥ²(C_K) →^{n·} Ĥ²(C_K)` with multiplication by `n`, so
`Ĥ²(μ_n) ≅ ker(n· : Br(K) → Br(K)) = Br(K)[n]`. Transporting through the local invariant
`brauerAddEquiv : Br(K) ≃+ ℚ/ℤ` lands on the `n`-torsion `(1/n)ℤ/ℤ = cyclicTarget n`.

## Main statements

* `SeparableClosure.isZero_h1_unitsRep_profinite`: **global Hilbert 90**, `Ĥ¹(G_K, C_K) = 0`,
  assembled from the layerwise `isZero_layerCohH1_unitsRep` through the colimit.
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
`wholeGroupCoeffHom`/`wholeGroupCoeffHomInv` along `qEquiv V`. -/
@[implicit_reducible]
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
This is layerwise Hilbert 90 (`isZero_layerCohH1_unitsRep` at `U = ⊤`) transported onto the
finite-layer object through the degree-1 reindexing `wholeGroupLayerIsoOne`. -/
theorem isZero_groupCohomology_quotientToInvariants_unitsRep_one (V : OpenNormalSubgroup G_K) :
    IsZero (groupCohomology (Rep.quotientToInvariants (unitsRep K) (V : Subgroup G_K)) 1) := by
  have : (V.toOpenSubgroup : Subgroup G_K).Normal := V.isNormal'
  have : ((V.toOpenSubgroup : Subgroup G_K).subgroupOf
      ((⊤ : OpenSubgroup G_K) : Subgroup G_K)).Normal := V.isNormal'.subgroupOf _
  refine IsZero.of_iso ?_ (wholeGroupLayerIsoOne (unitsRep K) V.toOpenSubgroup).symm
  exact isZero_layerCohH1_unitsRep K ⊤ V.toOpenSubgroup le_top

/-- **Global Hilbert 90**: `Ĥ¹(G_K, C_K) = 0`. The degree-1 Tate cohomology of `C_K = (Kˢᵉᵖ)ˣ` is
the filtered colimit of the finite layers `H¹(G_K/V, C_K^V)` (`tateProfinite_of_pos`), each of which
vanishes (`isZero_groupCohomology_quotientToInvariants_unitsRep_one`), so the colimit is zero. -/
theorem isZero_h1_unitsRep_profinite : IsZero (tateProfinite (unitsRep K) 1) := by
  rw [tateProfinite_of_pos (unitsRep K) 1 (by decide)]
  refine isZero_of_isColimit (colimit.isColimit _) (fun j => ?_)
  induction j using Opposite.rec with | op U => ?_
  exact isZero_groupCohomology_quotientToInvariants_unitsRep_one K U

end SeparableClosure

namespace LocalField

open ContinuousCohomology ClassFieldTheory TateCohomology SeparableClosure

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The degree-2 cyclotomic anchor of local Tate duality**: `Ĥ²(G_K, μ_n) ≃+ (1/n)ℤ/ℤ` for `n`
nonzero in `K` (prime to the residue characteristic).

The Tate long exact sequence on the Kummer sequence `0 → μ_n → C_K →ⁿ C_K → 0`
(`SeparableClosure.kummerSequence`) in degree 2 reads
`Ĥ¹(C_K) →ᵟ Ĥ²(μ_n) →^{incl} Ĥ²(C_K) →^{n·} Ĥ²(C_K)`. Global Hilbert 90
(`isZero_h1_unitsRep_profinite`) gives `Ĥ¹(C_K) = 0`, so `δ = 0` and the inclusion is injective
(`tateProfiniteLES_exact₁_pos_general` at `n = 1`); middle exactness
(`tateProfiniteLES_exact₂_pos_general` at `n = 2`) identifies its image with the kernel of the
Kummer map on `Ĥ²(C_K)`, which `tateProfiniteMap_nsmul` shows is multiplication by `n`. Thus
`Ĥ²(μ_n) ≅ Br(K)[n]`, and the local invariant `brauerAddEquiv : Br(K) ≃+ ℚ/ℤ` carries `Br(K)[n]` to
the `n`-torsion `(1/n)ℤ/ℤ = cyclicTarget n` (`mem_cyclicTarget_iff_nsmul_eq_zero`). -/
-- blueprint: thm:h2-coh-mu-iso
-- SCAFFOLD (2026-12-11): the proof route is ~90% complete; see task `pt-11-h2-cyclotomic.yaml`
-- for the full attempt and the three remaining obstacles (hmem X₂/X₃ heterogeneity; `map_nsmul`
-- rewrite on `brauerAddEquiv`; numeric-projection `.val`). Discharge the sorry along that route.
noncomputable def h2CohMuIso (n : ℕ) [NeZero (n : K)] :
    tateProfinite (rootsOfUnityRep K n) 2 ≃+ cyclicTarget n := by
  sorry

end LocalField
