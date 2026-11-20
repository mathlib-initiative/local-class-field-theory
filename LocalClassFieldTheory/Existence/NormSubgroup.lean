/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Subgroups containing a norm subgroup

A subgroup `H ≤ Kˣ` *contains a norm subgroup* if `N_{L/K}(Lˣ) ≤ H` for some finite separable
extension `L / K`. The local existence theorem (`LocalField.exists_range_units_map_norm_le`) says
that every open subgroup of finite index of `Kˣ` contains a norm subgroup. This file proves the
formal reduction steps of its proof.

## Main definitions

* `LocalField.ContainsNormSubgroup`: `H ≤ Kˣ` contains `N_{L/K}(Lˣ)` for some finite separable
  extension `L / K`.

## Main statements

* `LocalField.ContainsNormSubgroup.exists_intermediateField`: the extension can be taken finite
  Galois inside `Kˢᵉᵖ` (pass to the Galois closure).
* `LocalField.ContainsNormSubgroup.of_comap_norm`: base change along a finite separable `K' / K`,
  by transitivity of the norm.
* `LocalField.continuous_units_map_norm`: the norm `Lˣ → Kˣ` of a finite extension of local
  fields is continuous.
* `LocalField.containsNormSubgroup_of_forall_index_prime`: reduction to open subgroups of prime
  index (over all local fields).

## Implementation notes

This file formalises blueprint chapter `chap:deliverables`, section "The local existence theorem"
(the reduction steps).

## References

* J.-P. Serre, *Local Fields*, Chapter XIV

## Tags

local field, norm subgroup, local existence theorem, Galois closure, base change
-/

@[expose] public section

open ValuativeRel Module IntermediateField Filter Topology

namespace LocalField

/-- A subgroup `H ≤ Kˣ` **contains a norm subgroup** if `N_{L/K}(Lˣ) ≤ H` for some finite
separable extension `L / K`. -/
-- blueprint: def:contains-norm-subgroup
def ContainsNormSubgroup {K : Type} [Field K] (H : Subgroup Kˣ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
    Algebra.IsSeparable K L ∧ (Units.map (Algebra.norm K : L →* K)).range ≤ H

namespace ContainsNormSubgroup

variable {K : Type} [Field K]

/-- A subgroup containing a subgroup that contains a norm subgroup contains a norm subgroup. -/
-- blueprint: def:contains-norm-subgroup
theorem mono {H H' : Subgroup Kˣ} (h : ContainsNormSubgroup H) (hle : H ≤ H') :
    ContainsNormSubgroup H' :=
  let ⟨L, _, _, hfin, hsep, hHL⟩ := h
  ⟨L, _, _, hfin, hsep, hHL.trans hle⟩

/-- `Kˣ` contains a norm subgroup (that of `L = K`). -/
-- blueprint: def:contains-norm-subgroup
theorem top : ContainsNormSubgroup (⊤ : Subgroup Kˣ) :=
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, le_top⟩

/-- **Base change.** Let `K' / K` be finite separable and `H ≤ Kˣ`. If the subgroup
`N_{K'/K}⁻¹(H) ≤ K'ˣ` contains a norm subgroup of `K'`, then `H` contains a norm subgroup of
`K`: `N_{L/K}(Lˣ) = N_{K'/K}(N_{L/K'}(Lˣ))` for a tower `K ⊆ K' ⊆ L`. -/
-- blueprint: thm:contains-norm-subgroup-base-change
theorem of_comap_norm {K' : Type} [Field K'] [Algebra K K'] [FiniteDimensional K K']
    [Algebra.IsSeparable K K'] {H : Subgroup Kˣ}
    (h : ContainsNormSubgroup (H.comap (Units.map (Algebra.norm K : K' →* K)))) :
    ContainsNormSubgroup H := by
  obtain ⟨L, _, _, hfin, hsep, hHL⟩ := h
  let : Algebra K L := ((algebraMap K' L).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨L, inferInstance, inferInstance, Module.Finite.trans K' L,
    Algebra.IsSeparable.trans K K' L, ?_⟩
  rintro _ ⟨x, rfl⟩
  -- `N_{L/K}(x) = N_{K'/K}(N_{L/K'}(x))`
  have heq : Units.map (Algebra.norm K : L →* K) x =
      Units.map (Algebra.norm K : K' →* K) (Units.map (Algebra.norm K' : L →* K') x) := by
    ext
    simp [Algebra.norm_norm]
  rw [heq]
  exact hHL ⟨x, rfl⟩

/-- **Galois closure.** If `H ≤ Kˣ` contains a norm subgroup, then it contains the norm group
`N_{L/K}(Lˣ)` of a finite Galois extension `L / K` inside `Kˢᵉᵖ`: embed the finite separable
extension into `Kˢᵉᵖ` and take its normal closure `M`, whose norm group lies in that of `L`. -/
-- blueprint: thm:contains-norm-subgroup-galois
theorem exists_intermediateField {H : Subgroup Kˣ} (h : ContainsNormSubgroup H) :
    ∃ L : IntermediateField K (SeparableClosure K), FiniteDimensional K L ∧ IsGalois K L ∧
      (Units.map (Algebra.norm K : L →* K)).range ≤ H := by
  obtain ⟨L, _, _, hfin, hsep, hHL⟩ := h
  -- `L ↪ Kˢᵉᵖ` over `K`, and `M` the normal closure of its image
  let : Algebra L (SeparableClosure K) :=
    (IsSepClosed.lift : L →ₐ[K] SeparableClosure K).toAlgebra
  have : IsScalarTower K L (SeparableClosure K) := IsScalarTower.of_algHom _
  refine ⟨IntermediateField.normalClosure K L (SeparableClosure K), inferInstance,
    inferInstance, ?_⟩
  -- `N_{M/K}(x) = N_{L/K}(N_{M/L}(x))`
  rintro _ ⟨x, rfl⟩
  refine hHL ⟨Units.map (Algebra.norm L : _ →* L) x, ?_⟩
  ext
  simp [Algebra.norm_norm]

end ContainsNormSubgroup

variable (K : Type) [Field K] [ValuativeRel K]

/-- If the minimal polynomial of `u ∈ L` has integral coefficients, then
`N_{L/K}(1 + c u) ≡ 1 mod c` for every `c ∈ 𝒪[K]`: in the power basis of `K⟮u⟯`, multiplication by
`1 + c u` has matrix `1 + c C` with `C` the (integral) companion matrix, and
`N_{L/K}(1 + c u) = det(1 + c C) ^ [L : K⟮u⟯]`. -/
-- blueprint: thm:norm-continuous
theorem exists_norm_one_add_mul_eq (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (c : 𝒪[K]) (u : L) (hu : ∀ i, (minpoly K u).coeff i ∈ 𝒪[K]) :
    ∃ d : 𝒪[K], Algebra.norm K (1 + algebraMap K L c * u) = 1 + c * d := by
  have hint : IsIntegral K u := .of_finite K u
  let pb := adjoin.powerBasis hint
  set y : K⟮u⟯ := 1 + algebraMap K K⟮u⟯ c * AdjoinSimple.gen K u
  have hyL : algebraMap K⟮u⟯ L y = 1 + algebraMap K L c * u := by
    simp [y]
  -- `N_{L/K}(y) = N_{K⟮u⟯/K}(y) ^ [L : K⟮u⟯]`
  rw [← hyL, ← Algebra.norm_norm (S := K⟮u⟯),
    Algebra.norm_algebraMap_of_basis (Module.Free.chooseBasis K⟮u⟯ L) y, map_pow]
  -- `N_{K⟮u⟯/K}(y) = det (1 + c C)`, `C` the companion matrix of the minimal polynomial of `u`
  have hC (i j : Fin pb.dim) : Algebra.leftMulMatrix pb.basis pb.gen i j ∈ 𝒪[K] := by
    rw [PowerBasis.leftMulMatrix, Matrix.of_apply, pb.minpolyGen_eq, adjoin.powerBasis_gen,
      minpoly_gen]
    split_ifs
    · exact neg_mem (hu _)
    · exact one_mem _
    · exact zero_mem _
  let A : Matrix (Fin pb.dim) (Fin pb.dim) 𝒪[K] := Matrix.of fun i j => ⟨_, hC i j⟩
  let B : Matrix (Fin pb.dim) (Fin pb.dim) 𝒪[K] := 1 + algebraMap 𝒪[K] _ c * A
  have hdet : Algebra.norm K y = (B.det : K) := by
    rw [Algebra.norm_eq_matrix_det pb.basis, ← Subring.coe_subtype, RingHom.map_det]
    congr 1
    have hpb : pb.gen = AdjoinSimple.gen K u := adjoin.powerBasis_gen hint
    simp only [y, B, map_add, map_one, map_mul, AlgHom.commutes, ← hpb]
    ext i j
    simp [A, Matrix.algebraMap_matrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      apply_ite Subtype.val, ite_mul]
  -- `det B ≡ 1 mod c`
  have hB : Ideal.Quotient.mk (Ideal.span {c}) (B.det ^ finrank K⟮u⟯ L) = 1 := by
    rw [map_pow, RingHom.map_det]
    have hc0 : Ideal.Quotient.mk (Ideal.span {c}) c = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c)
    have : (Ideal.Quotient.mk (Ideal.span {c})).mapMatrix B = 1 := by
      ext i j
      simp [B, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.algebraMap_matrix_apply,
        apply_ite (Ideal.Quotient.mk (Ideal.span {c})), ite_mul, hc0]
    rw [this, Matrix.det_one, one_pow]
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hB
  obtain ⟨d, hd⟩ := hB
  refine ⟨d, ?_⟩
  rw [hdet, ← Module.finrank_eq_card_chooseBasisIndex]
  have := congrArg Subtype.val hd
  push_cast at this
  linear_combination -this

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The norm `N_{L/K} : Lˣ → Kˣ` of a finite extension of local fields is continuous. -/
-- blueprint: thm:norm-continuous
theorem continuous_units_map_norm (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] :
    Continuous (Units.map (Algebra.norm K : L →* K)) := by
  -- the minimal polynomial of an integer of `L` has integral coefficients
  have hcoeff (u : L) (hu : u ≤ᵥ 1) (i : ℕ) : (minpoly K u).coeff i ∈ 𝒪[K] := by
    obtain ⟨f, -, -, hf1, -, -, hf, -, hc, -⟩ := exists_spectralNorm_of_finite K L
    have h := valuativeRel_eq_valuativeRelOfFinite K L ‹ValuativeRel L› ‹ValuativeExtension K L›
    subst h
    rw [vle_valuativeRelOfFinite_iff, hf, hf1] at hu
    rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
    exact hc u hu i
  -- `N : L → K` is continuous at `1`: `N(1 + ϖᴹ u) ≡ 1 mod ϖᴹ` for `u ≤ᵥ 1`
  have hN : ContinuousAt (Algebra.norm K : L → K) 1 := by
    rw [ContinuousAt, map_one, (IsValuativeTopology.hasBasis_nhds' (1 : L)).tendsto_iff
      (IsValuativeTopology.hasBasis_nhds' (1 : K))]
    intro γ hγ
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hϖ0 : (ϖ : K) ≠ 0 := by simpa using hϖ.ne_zero
    obtain ⟨M, hM⟩ := exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one hϖ) (Units.mk0 γ hγ)
    refine ⟨valuation L (algebraMap K L ((ϖ : K) ^ M)), by simp [hϖ0], fun x hx => ?_⟩
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hπ : algebraMap K L ((ϖ : K) ^ M) ≠ 0 := by simp [hϖ0]
    -- `x = 1 + ϖᴹ u` with `u ≤ᵥ 1`
    set u := (x - 1) / algebraMap K L ((ϖ : K) ^ M)
    have hu : u ≤ᵥ 1 := by
      rw [(valuation L).vle_one_iff, map_div₀, div_le_one₀ ((valuation L).pos_iff.2 hπ)]
      exact hx.le
    have hxu : x = 1 + algebraMap K L ((ϖ ^ M : 𝒪[K]) : K) * u := by
      simp only [SubmonoidClass.coe_pow, u]
      field_simp
      ring
    obtain ⟨d, hd⟩ := exists_norm_one_add_mul_eq K L (ϖ ^ M) u (hcoeff u hu)
    rw [hxu, hd, add_sub_cancel_left, map_mul]
    calc valuation K ((ϖ ^ M : 𝒪[K]) : K) * valuation K (d : K)
        ≤ valuation K ((ϖ ^ M : 𝒪[K]) : K) := mul_le_of_le_one_right' d.property
      _ < γ := by simpa using hM
  -- hence `Units.map N` is continuous at `1`, and so continuous
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff]
  have := hN.tendsto.comp (Units.continuous_val.tendsto (1 : Lˣ))
  simpa [Function.comp_def] using this

/-- **Reduction to prime index.** If, over every local field `F`, every open subgroup of prime
index of `Fˣ` contains a norm subgroup, then every open subgroup of finite index of `Kˣ` contains
a norm subgroup. -/
-- blueprint: thm:local-existence-prime-reduction
theorem containsNormSubgroup_of_forall_index_prime
    (h : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (H : Subgroup Fˣ), IsOpen (H : Set Fˣ) → H.index.Prime →
        ContainsNormSubgroup H)
    (H : Subgroup Kˣ) (hH : IsOpen (H : Set Kˣ)) [H.FiniteIndex] : ContainsNormSubgroup H := by
  -- strong induction on the index `[Kˣ : H]`
  suffices ∀ n, ∀ H : Subgroup Kˣ, IsOpen (H : Set Kˣ) → H.FiniteIndex → H.index = n →
      ContainsNormSubgroup H from this _ H hH ‹_› rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro H hH _ hn
  rcases eq_or_ne H ⊤ with rfl | hne
  · exact ContainsNormSubgroup.top
  -- a subgroup `H₁ ≥ H` with `[H₁ : H] = ℓ` prime (Cauchy's theorem in `Kˣ / H`)
  obtain ⟨H₁, hHH₁, hℓ⟩ : ∃ H₁ : Subgroup Kˣ, H < H₁ ∧ (H.relIndex H₁).Prime := by
    have hQ : Nat.card (Kˣ ⧸ H) ≠ 1 := fun h1 => hne (Subgroup.index_eq_one.1 h1)
    obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hQ
    have := Fact.mk hℓ
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' ℓ hℓdvd
    have hrel := Subgroup.relIndex_ker ((Subgroup.zpowers g).comap (QuotientGroup.mk' H))
      (QuotientGroup.mk' H)
    rw [QuotientGroup.ker_mk', Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective H), Nat.card_zpowers, hg] at hrel
    have hle : H ≤ (Subgroup.zpowers g).comap (QuotientGroup.mk' H) := fun x hx => by
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
      exact one_mem _
    refine ⟨_, lt_of_le_of_ne hle fun heq => ?_, hrel ▸ hℓ⟩
    rw [← heq, Subgroup.relIndex_self] at hrel
    exact hℓ.one_lt.ne hrel
  have := Subgroup.finiteIndex_of_le hHH₁.le
  -- by induction, `N_{L/K}(Lˣ) ≤ H₁` for some finite separable `L / K`
  obtain ⟨L, _, _, hfin, hsep, hle⟩ := ih H₁.index ((Subgroup.index_strictAnti hHH₁).trans_eq hn)
    H₁ (Subgroup.isOpen_mono hHH₁.le hH) this rfl
  let := valuativeRelOfFinite K L
  let := ValuativeRel.topologicalSpace L
  have := isNonarchimedeanLocalField_of_finite K L
  have := valuativeExtension_valuativeRelOfFinite K L
  -- `H' = N_{L/K}⁻¹(H)` is open, of index dividing `[H₁ : H]`
  set H' := H.comap (Units.map (Algebra.norm K : L →* K))
  have hH' : IsOpen (H' : Set Lˣ) := hH.preimage (continuous_units_map_norm K L)
  have hdvd : H'.index ∣ H.relIndex H₁ := by
    let ψ : Lˣ →* H₁ ⧸ H.subgroupOf H₁ := (QuotientGroup.mk' _).comp
      ((Units.map (Algebra.norm K : L →* K)).codRestrict H₁ fun x => hle ⟨x, rfl⟩)
    have hker : ψ.ker = H' := by
      ext x
      simp [ψ, H', QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    rw [← hker, Subgroup.index_ker]
    exact Subgroup.card_subgroup_dvd_card _
  rcases (Nat.dvd_prime hℓ).1 hdvd with h1 | hp
  · -- `H' = Lˣ`, i.e. `N_{L/K}(Lˣ) ≤ H`
    refine ⟨L, _, _, hfin, hsep, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact eq_top_iff.1 (Subgroup.index_eq_one.1 h1) (Subgroup.mem_top x)
  · -- `H'` has prime index: it contains a norm subgroup of `L`; base change to `K`
    exact ContainsNormSubgroup.of_comap_norm (h L H' hH' (hp ▸ hℓ))

end LocalField
