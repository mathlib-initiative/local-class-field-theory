/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Cyclotomic.H2Cyclotomic
public import LocalClassFieldTheory.TateDuality.NegativeDegrees
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsion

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
* `ContinuousCohomology.isZero_tateProfinite_of_forall_prime`: vanishing in a positive degree for
  all finite discrete modules killed by a prime gives it for all finite discrete modules.
* `LocalField.isZero_tateProfinite_of_three_le_of_prime`: `Ĥⁱ(G_K, A) = 0` for `A` finite,
  discrete and killed by a prime, and `i ≥ 3` (open: the residual of the node).
* `LocalField.isZero_tateProfinite_of_three_le`: `Ĥⁱ(G_K, A) = 0` for `A` finite and discrete and
  `i ≥ 3`.

## Implementation notes

`LocalField.isZero_tateProfinite_of_three_le` is proved from
`LocalField.isZero_tateProfinite_of_three_le_of_prime` by dévissage along short exact sequences of
finite modules (the long exact sequence of `ContinuousCohomology.tateProfinite`): strong induction
on `#A`, splitting off `A / ℓA` for a prime `ℓ ∣ #A`. The prime-killed case is the open part of
the node (task `pt-24-cd-two-prime`, split off from `pt-23-cd-two`). For `ℓ` nonzero in `K` it
dimension-shifts from the `μ_ℓ` top proved here
(`LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le`), after restriction to an open
subgroup of index prime to `ℓ` over which `A` is an iterated extension of copies of `μ_ℓ`; for
`ℓ = char K > 0` the `ℓ`-cohomological dimension is at most one (Artin–Schreier).

The statement is over `Rep ℤ Gal(SeparableClosure K/K)` and CFT_clean's profinite Tate
cohomology `ContinuousCohomology.tateProfinite`, the stack of `SeparableClosure.unitsRep` and
`LocalField.brauerAddEquiv`.

This file formalises the Stage 2 node `thm:cd-two` of blueprint chapter `chap:poitou-tate`, with
its inputs `thm:units-high-degree-vanish`, `thm:brauer-divisible`,
`thm:roots-of-unity-high-degree-vanish`, `thm:tate-profinite-devissage` and `thm:cd-two-prime`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §1
* J.-P. Serre, *Galois Cohomology*, Chapter II, §2.2 and §5.3

## Tags

cohomological dimension, Galois cohomology, local field, Kummer sequence
-/

@[expose] public section

open CategoryTheory

universe u

namespace ContinuousCohomology

section Discrete

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A subrepresentation of a discrete `G`-module is discrete: the stabiliser of `a ∈ W` is the
stabiliser of `a` in `A`. (This is the proof of CFT_clean's
`TateCohomology.isDiscrete_primeToPTorsionSubrep`, generalised from the prime-to-`p` torsion
subrepresentation to any subrepresentation.) -/
-- blueprint: thm:tate-profinite-devissage
theorem isDiscrete_subrepresentation {A : Rep ℤ G} (W : Submodule ℤ A)
    (le_comap : ∀ g, W ≤ W.comap (A.ρ g)) (hA : IsDiscrete A) :
    IsDiscrete (Rep.subrepresentation A W le_comap) := by
  intro a
  have hset : {g : G | (Rep.subrepresentation A W le_comap).ρ g a = a} =
      {g : G | A.ρ g a.val = a.val} := by
    ext g
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
    rfl
  rw [hset]
  exact hA a.val

variable [IsTopologicalGroup G]

/-- The image of a discrete `G`-module under a surjective morphism is discrete: the stabiliser of
`f a` contains the left translates of the open stabiliser of `a` by its own elements. (This is the
argument of CFT_clean's `TateCohomology.isDiscrete_repQuotient`, whose module is not among the
dependencies built for this project, generalised from quotient maps to surjective morphisms.) -/
-- blueprint: thm:tate-profinite-devissage
theorem isDiscrete_of_surjective {A B : Rep ℤ G} (f : A ⟶ B) (hf : Function.Surjective f.hom)
    (hA : IsDiscrete A) : IsDiscrete B := by
  intro b
  obtain ⟨a, rfl⟩ := hf b
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hsub : (fun g => s * g) '' {h : G | A.ρ h a = a} ⊆
      {g : G | B.ρ g (f.hom a) = f.hom a} := by
    rintro _ ⟨h, hh, rfl⟩
    simp only [Set.mem_ofPred_eq] at hh hs ⊢
    rw [map_mul, mul_apply_eq_comp, ← Rep.hom_comm_apply, hh, hs]
  refine Filter.mem_of_superset ?_ hsub
  refine IsOpen.mem_nhds ?_ ⟨1, by simp, by simp⟩
  exact (Homeomorph.mulLeft s).isOpen_image.2 (hA a)

/-- A quotient of a discrete `G`-module by a `G`-stable submodule is discrete, as the image of the
quotient map (`ContinuousCohomology.isDiscrete_of_surjective`). (This is the statement of
CFT_clean's `TateCohomology.isDiscrete_repQuotient`, whose module is not among the dependencies
built for this project.) -/
-- blueprint: thm:tate-profinite-devissage
theorem isDiscrete_quotient {A : Rep ℤ G} (W : Submodule ℤ A)
    (le_comap : ∀ g, W ≤ W.comap (A.ρ g)) (hA : IsDiscrete A) :
    IsDiscrete (Rep.quotient A W le_comap) :=
  isDiscrete_of_surjective (Rep.mkQ A W le_comap) W.mkQ_surjective hA

end Discrete

section Devissage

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

end Devissage

section Prime

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Dévissage to modules killed by a prime**: if, in a degree `n ≥ 1`, `Ĥⁿ(G, B)` vanishes for
every finite discrete `G`-module `B` killed by a prime, then `Ĥⁿ(G, A)` vanishes for every finite
discrete `G`-module `A`. By strong induction on `#A`: for a prime `ℓ` dividing `#A`, the
submodule `ℓA` is proper (by Cauchy's theorem `ℓ • ·` is not injective, hence not onto), and
`0 → ℓA → A → A/ℓA → 0` has `A/ℓA` killed by `ℓ`
(`ContinuousCohomology.isZero_tateProfinite_of_shortExact`). -/
-- blueprint: thm:tate-profinite-devissage
theorem isZero_tateProfinite_of_forall_prime {n : ℤ} (hn : 1 ≤ n)
    (h : ∀ (B : Rep ℤ G) [Finite B], IsDiscrete B → ∀ ℓ : ℕ, ℓ.Prime → (∀ b : B, ℓ • b = 0) →
      Limits.IsZero (tateProfinite B n))
    (A : Rep ℤ G) [Finite A] (hA : IsDiscrete A) : Limits.IsZero (tateProfinite A n) := by
  suffices key : ∀ N (A : Rep ℤ G) [Finite A], IsDiscrete A → Nat.card A = N →
      Limits.IsZero (tateProfinite A n) from key _ A hA rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A _ hA hN
    by_cases h1 : Nat.card A = 1
    · have : Subsingleton A := (Nat.card_eq_one_iff_unique.1 h1).1
      exact h A hA 2 Nat.prime_two fun b => Subsingleton.elim _ _
    obtain ⟨ℓ, hℓ, hℓA⟩ := Nat.exists_prime_and_dvd h1
    let W : Submodule ℤ A := LinearMap.range (ℓ • LinearMap.id)
    have hle : ∀ g, W ≤ W.comap (A.ρ g) := by
      rintro g _ ⟨a, rfl⟩
      exact ⟨A.ρ g a, by simp⟩
    have hW : Finite (Rep.subrepresentation A W hle) := inferInstanceAs (Finite W)
    have hQ : Finite (Rep.quotient A W hle) := Finite.of_surjective W.mkQ W.mkQ_surjective
    refine isZero_tateProfinite_of_shortExact _
      (TateCohomology.subrep_quotient_shortExact A W hle) (isDiscrete_subrepresentation W hle hA)
      hA (isDiscrete_quotient W hle hA) hn ?_ ?_
    · -- `ℓA` is a proper submodule: `ℓ • ·` is not injective by Cauchy, hence not onto
      have : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' ℓ hℓA
      have hnotinj : ¬ Function.Injective (fun x : A => ℓ • x) := by
        intro hinj
        have ha0 : a = 0 := hinj (show ℓ • a = ℓ • 0 by
          rw [smul_zero, ← ha, addOrderOf_nsmul_eq_zero])
        rw [ha0, addOrderOf_zero] at ha
        exact hℓ.one_lt.ne ha
      obtain ⟨x, hx⟩ : ∃ x : A, x ∉ W := by
        by_contra! hall
        exact hnotinj (Finite.injective_iff_surjective.2 fun x => by
          obtain ⟨y, hy⟩ := hall x
          exact ⟨y, by simpa using hy⟩)
      exact ih _ (hN ▸ Finite.card_subtype_lt hx) _ (isDiscrete_subrepresentation W hle hA) rfl
    · refine h _ (isDiscrete_quotient W hle hA) ℓ hℓ fun b => ?_
      obtain ⟨a, rfl⟩ := W.mkQ_surjective b
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨a, by simp⟩

end Prime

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

/-- **The prime-killed case of `cd(G_K) ≤ 2`**: for `K` a nonarchimedean local field, `A` a finite
discrete `G_K`-module killed by a prime `ℓ` and `i ≥ 3`, `Ĥⁱ(G_K, A) = 0`. The general case
reduces to this one by dévissage (`LocalField.isZero_tateProfinite_of_three_le`).

For `ℓ` nonzero in `K`: let `U` be open normal acting trivially on `A` and on `μ_ℓ`, and `H` the
preimage of an `ℓ`-Sylow subgroup of `G_K/U`, with fixed field `K'`. Restriction to `H` is
injective on `Ĥⁱ(G_K, A)` (corestriction after restriction is multiplication by the index, prime
to `ℓ`), `A` is an iterated extension of copies of `ℤ/ℓ ≅ μ_ℓ` as an `H`-module, and
`Ĥⁱ(G_{K'}, μ_ℓ) = 0` (`LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le` over `K'`). For
`ℓ = char K > 0`, the Artin–Schreier sequence `0 → ℤ/ℓ → Kˢᵉᵖ →℘ Kˢᵉᵖ → 0` and the vanishing of
`Ĥⁱ(G_{K'}, Kˢᵉᵖ)` for `i ≥ 1` give `Ĥⁱ(G_{K'}, ℤ/ℓ) = 0` for `i ≥ 2`, and the same restriction
argument applies. -/
-- blueprint: thm:cd-two-prime
-- SCAFFOLD (pt-23): the residual of `thm:cd-two` after the dévissage; the proof is task
-- `pt-24-cd-two-prime`.
theorem isZero_tateProfinite_of_three_le_of_prime (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓA : ∀ a : A, ℓ • a = 0)
    {i : ℤ} (hi : 3 ≤ i) : Limits.IsZero (ContinuousCohomology.tateProfinite A i) := by
  sorry

/-- **The cohomological dimension of a local field is at most two**: for `K` a nonarchimedean
local field, `A` a finite discrete `G_K`-module and `i ≥ 3`, the profinite Tate cohomology group
`Ĥⁱ(G_K, A) = tateProfinite A i` is zero.

Dévissage (`ContinuousCohomology.isZero_tateProfinite_of_forall_prime`) reduces to `A` killed by a
prime `ℓ` (`LocalField.isZero_tateProfinite_of_three_le_of_prime`). For `ℓ` nonzero in `K` the
vanishing in degrees `≥ 3` comes by dimension shifting from the `μ_ℓ` top
(`LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le`, from the Kummer sequence
`0 → μ_n → C_K →ⁿ C_K → 0`, the degree-two anchor `LocalField.h2CohMuIso` and
`Ĥⁱ(G_K, C_K) = 0` for `i ≥ 3`), after restriction to an open subgroup of index prime to `ℓ`; for
`ℓ = char K > 0` the `ℓ`-cohomological dimension of `G_K` is at most one. -/
-- blueprint: thm:cd-two
theorem isZero_tateProfinite_of_three_le (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) {i : ℤ} (hi : 3 ≤ i) :
    Limits.IsZero (ContinuousCohomology.tateProfinite A i) :=
  isZero_tateProfinite_of_forall_prime (by omega)
    (fun B _ hB _ hℓ hℓB => isZero_tateProfinite_of_three_le_of_prime K B hB hℓ hℓB hi) A hA

end LocalField
