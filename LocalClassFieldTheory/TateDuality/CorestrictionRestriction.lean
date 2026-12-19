/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerCoeffTrace
public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.RestrictionNaturality
public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CorestrictionNaturality
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsionTateVanish

/-!
# Corestriction after restriction is the index, for profinite Tate cohomology

For a profinite group `G`, an open subgroup `H ≤ G` and a `G`-module `A`, CFT_clean's profinite
restriction `ContinuousCohomology.tateProfiniteRes : Ĥⁱ(G, A) ⟶ Ĥⁱ(H, A)` and corestriction
`ContinuousCohomology.tateProfiniteCor : Ĥⁱ(H, A) ⟶ Ĥⁱ(G, A)` compose, in positive degrees, to
multiplication by the index `[G : H]`. In degree `i ≥ 1` both maps are colimits of their finite
layers over the open normal `U ≤ H`, and on the layer `U` the composite is
`res^{G/U}_{H/U}` followed by `cor^{G/U}_{H/U}`, which is `[G/U : H/U] = [G : H]` by the
finite-group identity (CFT_clean's `ContinuousCohomology.layerRes_comp_absCorLayer`, whose
coefficient trace is the identity when `U ≤ H`).

Consequently restriction to an open subgroup of index prime to `n` is injective on classes killed
by `n`; in particular, if `A` is killed by `n` and `Ĥⁱ(H, A) = 0`, then `Ĥⁱ(G, A) = 0`.

## Main statements

* `ContinuousCohomology.layerRes_comp_layerCor`: on a finite layer `U ≤ H`, corestriction after
  restriction is `[G : H]`.
* `ContinuousCohomology.tateProfiniteRes_comp_tateProfiniteCor`: for `i ≥ 1`,
  `cor ∘ res = [G : H]` on `Ĥⁱ(G, A)`.
* `ContinuousCohomology.isZero_tateProfinite_of_isZero_res`: if `n` kills `A`, `n` is prime to
  `[G : H]` and `Ĥⁱ(H, A) = 0` (`i ≥ 1`), then `Ĥⁱ(G, A) = 0`.

## Implementation notes

The finite-layer composite is CFT_clean's `layerRes_comp_absCorLayer`, read through
`ContinuousCohomology.coeffTrCoeff_eq_corLayerCoeff` (for `U ≤ H` the coefficient trace
`A^{H ∩ U} → A^U` is a sum over the single coset of `H ∩ U = U` in `U`, the identity). The
colimit step uses CFT_clean's coprojection lemmas
`ContinuousCohomology.tateProfiniteι_comp_tateProfiniteRes` and
`ContinuousCohomology.tateProfiniteι_comp_tateProfiniteCorPos`, and the finality of the open
normal subgroups contained in `H`.

This file formalises the node `thm:cor-res-profinite` of blueprint chapter `chap:poitou-tate`,
an input of `thm:cd-two-prime`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §5
* J.-P. Serre, *Galois Cohomology*, Chapter I, §2.4

## Tags

profinite group, Tate cohomology, restriction, corestriction
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ContinuousCohomology

section Layer

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (H : Subgroup G)

/-- For an open normal `U ≤ H`, the coefficient trace `A^{H ∩ U} → A^U` of CFT_clean's abstract
finite-layer corestriction is the coefficient inclusion of the finite-layer corestriction: the
trace runs over the single coset of `H ∩ U = U` in `U`, and fixes the `U`-invariants. -/
-- blueprint: thm:cor-res-profinite
theorem coeffTrCoeff_eq_corLayerCoeff {U : Subgroup G} [U.Normal] (hUH : U ≤ H)
    [Finite (U ⧸ interInV H U)] :
    coeffTrCoeff A H U = corLayerCoeff hUH := by
  ext a
  rw [coeffTrCoeff, corLayerCoeff, Rep.hom_ofHom, Rep.hom_ofHom]
  dsimp only
  rw [coeffTr_apply_coe, Submodule.coe_inclusion]
  have ha : (a : A) ∈ (Rep.res U.subtype A).ρ.invariants := fun u =>
    a.property ⟨⟨u.val, hUH u.property⟩, u.property⟩
  rw [TateCohomology.corNormRaw_apply_of_invariants (Rep.res U.subtype A) (interInV H U)
    ⟨(a : A), ha⟩, interInV, Subgroup.subgroupOf_eq_top.mpr hUH, Subgroup.index_top, one_smul]

/-- **Corestriction after restriction on a finite layer**: for an open normal `U ≤ H` of `G`,
the finite-layer restriction `Hⁿ(G/U, A^U) → Hⁿ(H/U, A^U)` followed by the finite-layer
corestriction back is multiplication by `[G : H] = [G/U : H/U]`. -/
-- blueprint: thm:cor-res-profinite
theorem layerRes_comp_layerCor {U : Subgroup G} [U.Normal]
    [Finite ((G ⧸ U) ⧸ corLayerSubgroup H U)] (hUH : U ≤ H) (n : ℕ) :
    layerRes A H U n ≫ layerCor A H U hUH n = H.index • 𝟙 _ := by
  have : Finite (U ⧸ interInV H U) := by
    rw [interInV, Subgroup.subgroupOf_eq_top.mpr hUH]
    infer_instance
  have hcor : layerCor A H U hUH n = absCorLayer A H U n := by
    rw [layerCor, absCorLayer, coeffTrCoeff_eq_corLayerCoeff A H hUH]
  rw [hcor, layerRes_comp_absCorLayer, interInV, Subgroup.subgroupOf_eq_top.mpr hUH,
    Subgroup.index_top, one_mul, corLayerSubgroup,
    Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective U) (by rwa [QuotientGroup.ker_mk'])]

end Layer

section Profinite

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [Finite (G ⧸ H)] [CompactSpace H]

/-- **Corestriction after restriction is the index**: for an open subgroup `H` of a profinite
group `G`, a `G`-module `A` and `i ≥ 1`, the profinite restriction
`Ĥⁱ(G, A) → Ĥⁱ(H, A)` followed by the profinite corestriction back is multiplication by
`[G : H]`. Both maps are colimits of their finite layers over the open normal `U ≤ H`, which are
cofinal, and on each such layer the composite is `[G : H]`
(`ContinuousCohomology.layerRes_comp_layerCor`). -/
-- blueprint: thm:cor-res-profinite
theorem tateProfiniteRes_comp_tateProfiniteCor (hH : IsOpen (H : Set G)) {i : ℤ} (hi : 0 < i) :
    tateProfiniteRes A H i ≫ tateProfiniteCor A H hH i = H.index • 𝟙 (tateProfinite A i) := by
  have hi' : ¬ i ≤ 0 := by omega
  have := corIndexInclusion_final H hH
  rw [tateProfiniteCor_of_pos A H hH i hi',
    ← cancel_epi ((Functor.Final.colimitIso (corIndexInclusion H)
      (finiteLayerSystem A i.toNat)).hom ≫ eqToHom (tateProfinite_of_pos A i hi').symm)]
  refine colimit.hom_ext fun X => ?_
  obtain ⟨⟨U, hU⟩⟩ := X
  have hι : colimit.ι (corIndexInclusion H ⋙ finiteLayerSystem A i.toNat) (Opposite.op ⟨U, hU⟩) ≫
      (Functor.Final.colimitIso (corIndexInclusion H) (finiteLayerSystem A i.toNat)).hom ≫
        eqToHom (tateProfinite_of_pos A i hi').symm = tateProfiniteι A i hi' U := by
    rw [Functor.Final.ι_colimitIso_hom_assoc, tateProfiniteι]
    rfl
  simp only [Category.assoc]
  rw [reassoc_of% hι, reassoc_of% hι,
    reassoc_of% (tateProfiniteι_comp_tateProfiniteRes A H i hi' U),
    tateProfiniteι_comp_tateProfiniteCorPos A H i hi' hH U hU, ← Category.assoc,
    layerRes_comp_layerCor, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul,
    Category.comp_id]

/-- **Vanishing passes up from an open subgroup of index prime to the exponent**: for an open
subgroup `H` of a profinite group `G`, `i ≥ 1`, and a `G`-module `A` killed by an `n` prime to
`[G : H]`, if `Ĥⁱ(H, A) = 0` then `Ĥⁱ(G, A) = 0`. Indeed `Ĥⁱ(G, A)` is killed by `n`, and by
`[G : H]` since `cor ∘ res = [G : H]` factors through `Ĥⁱ(H, A) = 0`
(`ContinuousCohomology.tateProfiniteRes_comp_tateProfiniteCor`). -/
-- blueprint: thm:cor-res-profinite
theorem isZero_tateProfinite_of_isZero_res (hH : IsOpen (H : Set G)) {i : ℤ} (hi : 0 < i)
    {n : ℕ} (hnA : ∀ a : A, n • a = 0) (hcop : n.Coprime H.index)
    (h : IsZero (tateProfinite (Rep.res H.subtype A) i)) : IsZero (tateProfinite A i) := by
  have h1 : H.index • 𝟙 (tateProfinite A i) = 0 := by
    rw [← tateProfiniteRes_comp_tateProfiniteCor A H hH hi,
      h.eq_of_tgt (tateProfiniteRes A H i) 0, zero_comp]
  have h2 : n • 𝟙 (tateProfinite A i) = 0 := by
    have hA : n • 𝟙 A = 0 := by
      ext a
      exact hnA a
    rw [← TateCohomology.tateProfiniteMap_nsmul, hA, tateProfiniteMap_zero_all]
  rw [IsZero.iff_id_eq_zero]
  have hgcd := Nat.gcd_eq_gcd_ab n H.index
  rw [hcop, Nat.cast_one] at hgcd
  calc 𝟙 (tateProfinite A i)
      = ((n : ℤ) * n.gcdA H.index + (H.index : ℤ) * n.gcdB H.index) • 𝟙 (tateProfinite A i) := by
        rw [← hgcd, one_smul]
    _ = 0 := by
        rw [add_smul, mul_comm, mul_smul, natCast_zsmul, h2, smul_zero, zero_add, mul_comm,
          mul_smul, natCast_zsmul, h1, smul_zero]

end Profinite

end ContinuousCohomology
