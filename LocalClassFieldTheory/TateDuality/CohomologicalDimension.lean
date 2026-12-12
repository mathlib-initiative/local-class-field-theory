/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Cyclotomic.H2Cyclotomic
public import LocalClassFieldTheory.TateDuality.NegativeDegrees

/-!
# The cohomological dimension of a local field is at most two

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and `A` a
finite discrete `G_K`-module, the profinite Tate cohomology `Ĥⁱ(G_K, A)` vanishes for `i ≥ 3`:
`cd(G_K) ≤ 2`.

This file proves the top of the dimension shift, for `C_K = (Kˢᵉᵖ)ˣ` and for `μ_n`:

* `Ĥⁱ(G_K, C_K) = 0` for `i ≥ 3`. Local Tate–Nakayama duality (`LocalField.tateNakayamaDuality`
  at the module `ℤ`, with `Hom(ℤ, C_K) ≅ C_K`) identifies `Ĥⁱ(G_K, C_K)` with the Pontryagin dual
  of `Ĥ²⁻ⁱ(G_K, ℤ)`, and the negative-degree Tate cohomology of `G_K` with coefficients `ℤ`
  vanishes (`LocalField.isZero_tateProfinite_trivial_of_neg`).
* `Ĥⁱ(G_K, μ_n) = 0` for `i ≥ 3` and `n` nonzero in `K`. In the Tate long exact sequence of the
  Kummer sequence `0 → μ_n → C_K →ⁿ C_K → 0`, the piece
  `Ĥⁱ⁻¹(C_K) →ⁿ Ĥⁱ⁻¹(C_K) →ᵟ Ĥⁱ(μ_n) → Ĥⁱ(C_K)` has `Ĥⁱ(C_K) = 0` and `n` onto `Ĥⁱ⁻¹(C_K)`: for
  `i = 3` because `Br(K) ≃+ ℚ/ℤ` (`LocalField.brauerAddEquiv`) is divisible, for `i ≥ 4` because
  `Ĥⁱ⁻¹(C_K) = 0`.

## Main statements

* `LocalField.isZero_tateProfinite_unitsRep_of_three_le`: `Ĥⁱ(G_K, C_K) = 0` for `i ≥ 3`.
* `LocalField.surjective_nsmul_tateProfinite_unitsRep_two`: `Br(K)` is divisible.
* `LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le`: `Ĥⁱ(G_K, μ_n) = 0` for `i ≥ 3`
  and `n` nonzero in `K`.
* `ContinuousCohomology.isZero_tateProfinite_of_shortExact`: vanishing in a positive degree passes
  to extensions of discrete modules (the dévissage step).
* `LocalField.isZero_tateProfinite_of_three_le`: `Ĥⁱ(G_K, A) = 0` for `A` finite and discrete and
  `i ≥ 3`.

## Implementation notes

The proof of `LocalField.isZero_tateProfinite_of_three_le` (task `pt-23-cd-two`) reduces by
dévissage along short exact sequences of finite modules (the long exact sequence of
`ContinuousCohomology.tateProfinite`) to `A` killed by a prime `ℓ`. For `ℓ` nonzero in `K` it
dimension-shifts from the `μ_ℓ` top proved here
(`LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le`), after restriction to an open
subgroup of index prime to `ℓ` over which `A` is an iterated extension of copies of `μ_ℓ`; for
`ℓ = char K > 0` the `ℓ`-cohomological dimension is at most one (Artin–Schreier).

The statement is over `Rep ℤ Gal(SeparableClosure K/K)` and CFT_clean's profinite Tate
cohomology `ContinuousCohomology.tateProfinite`, the stack of `SeparableClosure.unitsRep` and
`LocalField.brauerAddEquiv`.

This file formalises the Stage 2 node `thm:cd-two` of blueprint chapter `chap:poitou-tate`, with
its inputs `thm:units-high-degree-vanish`, `thm:brauer-divisible`,
`thm:roots-of-unity-high-degree-vanish` and `thm:tate-profinite-devissage`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §1
* J.-P. Serre, *Galois Cohomology*, Chapter II, §2.2 and §5.3

## Tags

cohomological dimension, Galois cohomology, local field, Kummer sequence
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Dévissage in positive degrees**: for a short exact sequence `0 → A' → A → A'' → 0` of
discrete `G`-modules and `n ≥ 1`, if `Ĥⁿ(G, A')` and `Ĥⁿ(G, A'')` vanish then so does `Ĥⁿ(G, A)`
(middle exactness of the Tate long exact sequence,
`ContinuousCohomology.tateProfiniteLES_exact₂_pos_general`). -/
-- blueprint: thm:tate-profinite-devissage
theorem isZero_tateProfinite_of_shortExact (S : CategoryTheory.ShortComplex (Rep k G))
    (hS : S.ShortExact) (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    {n : ℤ} (hn : 1 ≤ n) (h₁ : Limits.IsZero (tateProfinite S.X₁ n))
    (h₃ : Limits.IsZero (tateProfinite S.X₃ n)) : Limits.IsZero (tateProfinite S.X₂ n) :=
  (tateProfiniteLES_exact₂_pos_general S hS hd₁ hd₂ hd₃ n hn).isZero_X₂ (h₁.eq_of_src _ _)
    (h₃.eq_of_tgt _ _)

end ContinuousCohomology

namespace LocalField

open ContinuousCohomology ClassFieldTheory SeparableClosure

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **`Ĥⁱ(G_K, C_K) = 0` for `i ≥ 3`**, for `K` a nonarchimedean local field and
`C_K = (Kˢᵉᵖ)ˣ`. Local Tate–Nakayama duality at the module `ℤ` (`LocalField.tateNakayamaDuality`)
is an isomorphism `Ĥⁱ(G_K, Hom(ℤ, C_K)) ≃ Ĥ²⁻ⁱ(G_K, ℤ)^∨` onto the Pontryagin dual of a group that
vanishes, `2 - i` being negative (`LocalField.isZero_tateProfinite_trivial_of_neg`); and
`Hom(ℤ, C_K) ≅ C_K` (`ClassFieldTheory.ihomTrivialObjIso`). -/
-- blueprint: thm:units-high-degree-vanish
theorem isZero_tateProfinite_unitsRep_of_three_le {i : ℤ} (hi : 3 ≤ i) :
    Limits.IsZero (tateProfinite (unitsRep K) i) := by
  have hneg : Limits.IsZero (tateProfinite (Rep.trivial ℤ G_K ℤ) (2 - i)) :=
    isZero_tateProfinite_trivial_of_neg K (by omega)
  have : Module.Finite ℤ (Rep.trivial ℤ G_K ℤ) := Module.Finite.self ℤ
  have : Module.Free ℤ (Rep.trivial ℤ G_K ℤ) := Module.Free.self ℤ
  have : Subsingleton (tateProfinite (Rep.trivial ℤ G_K ℤ) (2 - i)) :=
    ModuleCat.subsingleton_of_isZero hneg
  have : Subsingleton (tateProfinite ((Rep.trivial ℤ G_K ℤ).ihom.obj (unitsRep K)) i) := by
    let := homTateTopologyAll (Rep.trivial ℤ G_K ℤ) isDiscrete_trivialZ (formationModule K) i
    let := aSideTopology (Rep.trivial ℤ G_K ℤ) (2 - i)
    refine ⟨fun x y =>
      (tateNakayamaDuality K (Rep.trivial ℤ G_K ℤ) isDiscrete_trivialZ i).injective ?_⟩
    ext z
    rw [Subsingleton.elim z 1, map_one, map_one]
  exact (ModuleCat.isZero_of_subsingleton _).of_iso
    (tateProfiniteMapIso (ihomTrivialObjIso _) i).symm

/-- **`Br(K)` is divisible**: for `n ≠ 0`, multiplication by `n` on
`Br(K) = Ĥ²(G_K, C_K)` is onto, since it is so on `ℚ/ℤ` and `LocalField.brauerAddEquiv` is an
additive isomorphism. -/
-- blueprint: thm:brauer-divisible
theorem surjective_nsmul_tateProfinite_unitsRep_two {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun x : tateProfinite (unitsRep K) 2 => n • x) := by
  intro y
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (show QModZ from brauerAddEquiv K y)
  refine ⟨(brauerAddEquiv K).symm (QuotientAddGroup.mk (r / n)), ?_⟩
  apply (brauerAddEquiv K).injective
  rw [map_nsmul, AddEquiv.apply_symm_apply, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hn), hr]

/-- **`Ĥⁱ(G_K, μ_n) = 0` for `i ≥ 3`**, for `K` a nonarchimedean local field and `n` nonzero in
`K`: the `μ_n` case of `cd(G_K) ≤ 2`. In the Tate long exact sequence of the Kummer sequence
`0 → μ_n → C_K →ⁿ C_K → 0`, the stretch `Ĥⁱ⁻¹(C_K) →ⁿ Ĥⁱ⁻¹(C_K) →ᵟ Ĥⁱ(μ_n) → Ĥⁱ(C_K)` is exact,
`Ĥⁱ(C_K) = 0` (`LocalField.isZero_tateProfinite_unitsRep_of_three_le`), and `n` is onto
`Ĥⁱ⁻¹(C_K)`, so that `δ = 0`: for `i = 3` by divisibility of `Br(K)`
(`LocalField.surjective_nsmul_tateProfinite_unitsRep_two`), for `i ≥ 4` because `Ĥⁱ⁻¹(C_K) = 0`. -/
-- blueprint: thm:roots-of-unity-high-degree-vanish
theorem isZero_tateProfinite_rootsOfUnityRep_of_three_le (n : ℕ) [NeZero (n : K)] {i : ℤ}
    (hi : 3 ≤ i) : Limits.IsZero (tateProfinite (rootsOfUnityRep K n) i) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m + 1 := ⟨i - 1, by ring⟩
  have hm : 1 ≤ m := by omega
  have hex₁ := tateProfiniteLES_exact₁_pos_general (kummerSequence K n)
    (kummerSequence_shortExact K n) (isDiscrete_rootsOfUnityRep K n) (isDiscrete_unitsRep K)
    (isDiscrete_unitsRep K) m hm
  have hex₃ := tateProfiniteLES_exact₃_pos_general (kummerSequence K n)
    (kummerSequence_shortExact K n) (isDiscrete_rootsOfUnityRep K n) (isDiscrete_unitsRep K)
    (isDiscrete_unitsRep K) m hm
  have hepi : Epi (tateProfiniteMap (unitsRep K) (unitsRep K) (nPowMap K n) m) := by
    rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
    · rw [ModuleCat.epi_iff_surjective, nPowMap, TateCohomology.tateProfiniteMap_nsmul]
      intro y
      obtain ⟨x, hx⟩ := surjective_nsmul_tateProfinite_unitsRep_two K
        (NeZero.of_neZero_natCast K (n := n)).out y
      exact ⟨x, hx⟩
    · exact (isZero_tateProfinite_unitsRep_of_three_le K hm3).epi _
  exact hex₁.isZero_X₂ (hex₃.epi_f_iff.1 hepi)
    ((isZero_tateProfinite_unitsRep_of_three_le K (by omega)).eq_of_tgt _ _)

/-- **The cohomological dimension of a local field is at most two**: for `K` a nonarchimedean
local field, `A` a finite discrete `G_K`-module and `i ≥ 3`, the profinite Tate cohomology group
`Ĥⁱ(G_K, A) = tateProfinite A i` is zero.

Dévissage (`ContinuousCohomology.isZero_tateProfinite_of_shortExact`) reduces to `A` killed by a
prime `ℓ`. For `ℓ` nonzero in `K` the vanishing in degrees `≥ 3` comes by dimension shifting from
the `μ_ℓ` top (`LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le`, from the Kummer
sequence `0 → μ_n → C_K →ⁿ C_K → 0`, the degree-two anchor `LocalField.h2CohMuIso` and
`Ĥⁱ(G_K, C_K) = 0` for `i ≥ 3`), after restriction to an open subgroup of index prime to `ℓ`; for
`ℓ = char K > 0` the `ℓ`-cohomological dimension of `G_K` is at most one. -/
-- blueprint: thm:cd-two
-- SCAFFOLD (pt-01): statement only; the proof is task `pt-23-cd-two`, whose landed inputs are the
-- lemmas above (the `μ_n` and `C_K` tops, the dévissage step).
theorem isZero_tateProfinite_of_three_le (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) {i : ℤ} (hi : 3 ≤ i) :
    Limits.IsZero (ContinuousCohomology.tateProfinite A i) := by
  sorry

end LocalField
