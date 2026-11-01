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
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Subgroups containing a norm subgroup

Blueprint chapter `chap:deliverables`, section "The local existence theorem" (the reduction
steps).

A subgroup `H ≤ Kˣ` *contains a norm subgroup* (`LocalField.ContainsNormSubgroup`) if
`N_{L/K}(Lˣ) ≤ H` for some finite separable extension `L / K`. The local existence theorem
(`LocalField.exists_range_units_map_norm_le`) says that every open subgroup of finite index of
`Kˣ` contains a norm subgroup. This file proves the formal reduction steps of its proof:

* `LocalField.ContainsNormSubgroup.exists_intermediateField`: the extension can be taken finite
  Galois inside `Kˢᵉᵖ` (pass to the Galois closure);
* `LocalField.ContainsNormSubgroup.of_comap_norm`: base change along a finite separable
  `K' / K`, by transitivity of the norm;
* `LocalField.continuous_units_map_norm`: the norm `Lˣ → Kˣ` of a finite extension of local
  fields is continuous;
* `LocalField.containsNormSubgroup_of_forall_index_prime`: reduction to open subgroups of prime
  index (over all local fields).
-/

@[expose] public section

open ValuativeRel Module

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
  have hx : Units.map (Algebra.norm K' : L →* K') x ∈ _ := hHL ⟨x, rfl⟩
  rw [Subgroup.mem_comap] at hx
  convert hx using 1
  ext
  simp [Algebra.norm_norm]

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

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The norm `N_{L/K} : Lˣ → Kˣ` of a finite extension of local fields is continuous. -/
-- blueprint: thm:norm-continuous
theorem continuous_units_map_norm (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] :
    Continuous (Units.map (Algebra.norm K : L →* K)) :=
  sorry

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
  obtain ⟨L, _, _, hfin, hsep, hle⟩ := ih H₁.index (hn ▸ Subgroup.index_strictAnti hHH₁) H₁
    (Subgroup.isOpen_mono hHH₁.le hH) this rfl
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
    have hx : x ∈ H' := (Subgroup.index_eq_one.1 h1).symm ▸ Subgroup.mem_top x
    exact hx
  · -- `H'` has prime index: it contains a norm subgroup of `L`; base change to `K`
    exact ContainsNormSubgroup.of_comap_norm (h L H' hH' (hp ▸ hℓ))

end LocalField
