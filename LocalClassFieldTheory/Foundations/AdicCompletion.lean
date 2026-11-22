/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-!
# Completions of Dedekind domains are local fields

Let `R` be a Dedekind domain with fraction field `K` whose quotients by nonzero ideals are finite
(Mathlib's `Ring.HasFiniteQuotients`, e.g. the ring of integers of a number field or of a global
function field), and let `v` be a height-one prime of `R`. The completion
`K_v = v.adicCompletion K`, with Mathlib's valuative relation and valuation topology, is a
nonarchimedean local field. Its valuation ring `𝒪_v = v.adicCompletionIntegers K` has residue field
`R ⧸ v`, which is finite; `𝒪_v` is complete and a discrete valuation ring, hence compact, so `K_v`
is locally compact; and a uniformiser of `v` has valuation `< 1`, so the valuation is nontrivial.
This is how the completions of a global field at its finite places become local fields, to which
the results of this development apply.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion`: the residue field of `𝒪_v`
  is `R ⧸ v`.

## Main statements

* `IsDedekindDomain.HeightOneSpectrum.ker_residue_comp_algebraMap_adicCompletionIntegers`,
  `IsDedekindDomain.HeightOneSpectrum.residue_comp_algebraMap_adicCompletionIntegers_surjective`:
  the map `R → 𝒪_v → κ(𝒪_v)` is surjective with kernel `v`.
* `IsDedekindDomain.HeightOneSpectrum.finite_residueField_adicCompletionIntegers`: if `R` has
  finite quotients, the residue field of `𝒪_v` is finite.
* `IsDedekindDomain.HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers`,
  `IsDedekindDomain.HeightOneSpectrum.instLocallyCompactSpaceAdicCompletion`: if `R` has finite
  quotients, `𝒪_v` is compact and `K_v` is locally compact.
* `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`: if `R` has
  finite quotients, `K_v` is a nonarchimedean local field.

## Implementation notes

The compactness of `𝒪_v` is Mathlib's criterion
`Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField`.
It needs the valuation of `K_v` to be discrete. Mathlib proves this as an instance in
`Mathlib/NumberTheory/NumberField/Completion/FinitePlace.lean`, for every Dedekind domain despite
the file's name; that file is not imported here, so its three-line proof is restated inside the
proof of `instCompactSpaceAdicCompletionIntegers`.

Nothing here is specific to local class field theory: the file is a Mathlib candidate for
`Mathlib/RingTheory/DedekindDomain/AdicValuation/Completion.lean`. It was proved in
global-class-field-theory (blueprint nodes `thm:adic-residue-finite`, `thm:adic-locally-compact`,
`thm:adic-is-local-field` there), with the same names and statements, and lives here because it is
what makes every other result of this development apply at the completions of a global field.

This file formalises blueprint chapter `chap:foundations`, section "Completions of Dedekind
domains".

## Tags

local field, completion, Dedekind domain, residue field, compact, discrete valuation ring
-/

@[expose] public noncomputable section

open IsDedekindDomain

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The kernel of `R → 𝒪_v → κ(𝒪_v)` is `v`: an element `r ∈ R` lies in the maximal ideal of
`𝒪_v` iff it is not a unit of `𝒪_v`, i.e. iff its `v`-adic valuation is `< 1`. -/
-- blueprint: thm:adic-residue-finite
theorem ker_residue_comp_algebraMap_adicCompletionIntegers :
    RingHom.ker ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K))) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one,
    algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_eq_one_iff_notMem, not_not]

/-- The map `R → 𝒪_v → κ(𝒪_v)` is surjective: approximate `x ∈ 𝒪_v` to within `< 1` by some
`k ∈ K` (density of `K` in `K_v`), so that `k` is `v`-integral, and then approximate `k` to within
`< 1` by some `a ∈ R` (`exists_valuation_sub_lt_of_integer`). -/
-- blueprint: thm:adic-residue-finite
theorem residue_comp_algebraMap_adicCompletionIntegers_surjective :
    Function.Surjective ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K))) := by
  have hval (k : K) : Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
    valuedAdicCompletion_eq_valuation' v k
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  have hnhds : {z : v.adicCompletion K | Valued.v (z - x) < 1} ∈ nhds (x : v.adicCompletion K) :=
    Valued.mem_nhds.mpr ⟨1, fun z hz ↦ by simpa using hz⟩
  obtain ⟨_, hk, k, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_algebraMap K v x) _ hnhds
  have hk : Valued.v (algebraMap K (v.adicCompletion K) k - x) < 1 := hk
  have hk1 : v.valuation K k ≤ 1 := by
    rw [← hval, ← sub_add_cancel (algebraMap K (v.adicCompletion K) k) (x : v.adicCompletion K)]
    exact (Valued.v.map_add _ _).trans (max_le hk.le x.property)
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hk1 1
  refine ⟨a, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a - k)) < 1 := by
    rw [hval]
    exact_mod_cast ha
  have hsum : ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap K (v.adicCompletion K) (algebraMap R K a - k) +
        (algebraMap K (v.adicCompletion K) k - x) := by
    rw [map_sub, sub_add_sub_cancel]
    rfl
  rw [hsum]
  exact ((Valued.v.map_add _ _).trans_lt (max_lt ha' hk)).ne

/-- The residue field of the completed valuation ring `𝒪_v` is `R ⧸ v`: the map
`R → 𝒪_v → κ(𝒪_v)` is surjective (density of `K` in `K_v`) with kernel `v`. -/
-- blueprint: thm:adic-residue-finite
def residueFieldEquivAdicCompletion :
    R ⧸ v.asIdeal ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (Ideal.quotEquivOfEq (ker_residue_comp_algebraMap_adicCompletionIntegers K v).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (residue_comp_algebraMap_adicCompletionIntegers_surjective K v))

/-- `residueFieldEquivAdicCompletion` sends the class of `r ∈ R` to the residue class of
`r ∈ 𝒪_v`. -/
-- blueprint: thm:adic-residue-finite
@[simp]
theorem residueFieldEquivAdicCompletion_mk (r : R) :
    residueFieldEquivAdicCompletion K v (Ideal.Quotient.mk v.asIdeal r) =
      IsLocalRing.residue (v.adicCompletionIntegers K) (algebraMap R _ r) :=
  rfl

/-- If `R` has finite quotients, the residue field of `𝒪_v` is finite: it is `R ⧸ v`
(`residueFieldEquivAdicCompletion`), and `v ≠ 0`. -/
-- blueprint: thm:adic-residue-finite
theorem finite_residueField_adicCompletionIntegers [Ring.HasFiniteQuotients R] :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  have : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  .of_equiv _ (residueFieldEquivAdicCompletion K v).toEquiv

open scoped WithZero in
open Valued.integer in
/-- If `R` has finite quotients, the valuation ring `𝒪_v` of `K_v` is compact: it is complete, a
discrete valuation ring and has finite residue field. -/
-- blueprint: thm:adic-locally-compact
instance instCompactSpaceAdicCompletionIntegers [Ring.HasFiniteQuotients R] :
    CompactSpace (v.adicCompletionIntegers K) := by
  -- The valuation of `K_v` is discrete. Mathlib proves this instance in
  -- `NumberTheory/NumberField/Completion/FinitePlace.lean`, which this file does not import (it
  -- belongs in `AdicValuation/Completion.lean`): same three lines.
  have : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsRankOneDiscrete := by
    have h : (v.valuation K).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' _
    exact ⟨⟨h.generator, by rw [h.generator_zpowers_eq_valueGroup,
      adicCompletion_valueGroup_eq], h.generator_lt_one⟩⟩
  -- Mathlib's compactness criterion wants a rank-one normalisation; any one will do.
  let : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
  -- `𝒪_v` is closed in the complete field `K_v`, a discrete valuation ring (its valuation is
  -- discrete) and has finite residue field `R ⧸ v`.
  exact compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mpr
    ⟨(Valued.isClosed_valuationSubring _).completeSpace_coe,
      inferInstanceAs (IsDiscreteValuationRing Valued.v.valuationSubring),
      finite_residueField_adicCompletionIntegers K v⟩

/-- If `R` has finite quotients, `K_v` is locally compact: `𝒪_v` is a compact open neighbourhood
of `0`. -/
-- blueprint: thm:adic-locally-compact
instance instLocallyCompactSpaceAdicCompletion [Ring.HasFiniteQuotients R] :
    LocallyCompactSpace (v.adicCompletion K) :=
  have hc : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.mpr (instCompactSpaceAdicCompletionIntegers K v)
  hc.locallyCompactSpace_of_mem_nhds_of_addGroup <|
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).mem_nhds (zero_mem _)

/-- **Completions are local fields.** If `R` has finite quotients, the completion `K_v`, with
Mathlib's valuative relation and valuation topology, is a nonarchimedean local field: it is locally
compact (`instLocallyCompactSpaceAdicCompletion`), and the valuation is nontrivial, since a
uniformiser of `v` has valuation `exp (-1)`. -/
-- blueprint: thm:adic-is-local-field
instance instIsNonarchimedeanLocalFieldAdicCompletion [Ring.HasFiniteQuotients R] :
    IsNonarchimedeanLocalField (v.adicCompletion K) where
  toIsNontrivial := by
    rw [ValuativeRel.isNontrivial_iff_isNontrivial (adicCompletion.valuation K v)]
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
    have h : adicCompletion.valuation K v (algebraMap K (v.adicCompletion K) π) =
        WithZero.exp (-1) := (valuedAdicCompletion_eq_valuation' v π).trans hπ
    exact ⟨⟨algebraMap K (v.adicCompletion K) π, by simp [h], by simp [h]⟩⟩

end IsDedekindDomain.HeightOneSpectrum
