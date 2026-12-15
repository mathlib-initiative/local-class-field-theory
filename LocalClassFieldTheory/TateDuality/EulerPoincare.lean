/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Basic
public import LocalClassFieldTheory.Foundations.Layers
public import LocalClassFieldTheory.TateDuality.DegreeZero
public import LocalClassFieldTheory.TateDuality.Finiteness
public import LocalClassFieldTheory.TateDuality.Shapiro
public import LocalClassFieldTheory.TateDuality.TameBounds
public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInvariantsShortExact
public import CFT.RepresentationTheory.Homological.ContCohomology.Tate
public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact

/-!
# The local Euler–Poincaré characteristic

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and `A` a
finite discrete `G_K`-module whose order `#A` is nonzero in `K` (prime to the characteristic of
`K`; automatic in characteristic zero), the Tate groups `Ĥⁱ(G_K, A)` are finite and vanish outside
the degrees `0`, `1`, `2`, and the Euler–Poincaré characteristic
`χ(G_K, A) = #Ĥ⁰(G_K, A) · #Ĥ²(G_K, A) / #Ĥ¹(G_K, A)` is the normalised absolute value of `#A`:
`χ(G_K, A) = ‖#A‖_K = q^(-v_K(#A))`, with `q` the order of the residue field and `v_K` the
normalised valuation (Tate's local Euler–Poincaré characteristic formula, Neukirch–Schmidt–Wingberg
VII 7.3.1).

This file is the Stage 5 part of blueprint chapter `chap:poitou-tate`: the nodes
`def:module-norm`, `thm:tate-euler-char-mul` (the multiplicativity of the Euler–Poincaré
characteristic) and `thm:local-euler-poincare-tame` (the tame case, `χ(G_K, A) = 1` for `#A` prime
to the residue characteristic) are proved; `LocalField.localEulerPoincare` is assembled from the
tame and wild cases, and the proof of the wild case is open (the `sorry` of this file is the
blueprint-anchored frontier of the node `thm:local-euler-poincare-wild`).

## Main definitions

* `LocalField.moduleNorm`: the normalised absolute value `‖#A‖_K = q^(-v_K(#A))` of the order of
  `A`, as a rational number (`0` if `#A` is zero in `K`).
* `LocalField.tateEulerChar`: the Euler–Poincaré characteristic
  `#Ĥ⁰(G_K, A) · #Ĥ²(G_K, A) / #Ĥ¹(G_K, A)`.

## Main statements

* `LocalField.moduleNorm_mul`, `LocalField.tateEulerChar_mul`: both sides of the formula are
  multiplicative in short exact sequences.
* `LocalField.moduleNorm_eq_one`: `‖#A‖_K = 1` when `#A` is prime to the residue characteristic.
* `LocalField.tateEulerChar_eq_one`: `χ(G_K, A) = 1` when `#A` is prime to the residue
  characteristic (the tame case).
* `LocalField.one_le_tateEulerChar_of_prime`, `LocalField.tateEulerChar_le_one_of_prime`,
  `LocalField.tateEulerChar_eq_one_of_prime`: the two bounds of the tame case, for a module killed
  by a prime `ℓ ≠ p`.
* `LocalField.tateEulerChar_coindQuot_eq_pow`: `χ(Coind_H^{G_K} A) = χ(A)^(ℓᵏ)` for `G_K ⧸ H`
  cyclic of order `ℓᵏ` and `A` killed by `ℓ`.
* `LocalField.tateEulerChar_coindQuot`: `χ(G_K, Coind_H^{G_K} A) = χ(G_{K'}, A)`, `K'` the fixed
  field of the open subgroup `H` (Shapiro's lemma).
* `LocalField.tateEulerChar_eq_pow_of_nilpotent`: `χ(Y) = χ(C)ᵐ` along an endomorphism `d` of `Y`
  with `dᵐ = 0` and `ker d ≅ C`, `#Y = #Cᵐ`.
* `LocalField.localEulerPoincare_of_natCard_eq_pow`: `χ(G_K, A) = ‖#A‖_K` when `#A` is a power of
  the residue characteristic `p` and nonzero in `K` (the wild case: then `K` has characteristic `0`
  and `‖p‖_K = p^(-[K : ℚ_p])`).
* `LocalField.localEulerPoincare`: `χ(G_K, A) = ‖#A‖_K` for every finite discrete `A` of order
  nonzero in `K`.
* `LocalField.natCard_tateProfinite_eq_natCard_forgottenContCohomology`: for `A` finite and
  discrete, the Tate groups `Ĥⁱ(G_K, A)`, `i ≥ 0`, have the orders of the continuous cohomology
  groups `Hⁱ(G_K, A)`.
* `CategoryTheory.ShortComplex.Exact.natCard_X₂_eq`: in an exact sequence `X₁ → X₂ → X₃` of
  modules, `#X₂ = #(im f) · #(im g)`.

## Implementation notes

The formula is `χ(G_K, A) = ‖#A‖_K`, not its inverse: for `K = ℚ_p` with `p` odd and `A = ℤ/p`
with trivial action, `#H⁰ = p`, `#H² = #μ_p(ℚ_p) = 1` and `#H¹ = #(ℚ_pˣ / ℚ_pˣᵖ) = p²`, so
`χ = 1/p = ‖p‖_{ℚ_p}`.

`LocalField.tateEulerChar` is the alternating ratio itself, with `Nat.card` of the Tate groups
(which are finite under the hypotheses of the theorems, `LocalField.finite_tateProfinite_of_finite`)
and division in `ℚ`; it needs no hypothesis to be defined. `LocalField.moduleNorm` depends only on
`#A = Nat.card A` (`LocalField.moduleNorm_eq_of_natCard_eq`); it is `q^(-v_K(#A))` through the
normalised valuation `LocalField.addVal` when `#A` is nonzero in `K`
(`LocalField.moduleNorm_eq_zpow`), and `0 = ‖0‖_K` otherwise (`LocalField.moduleNorm_eq_zero`).
It is completely multiplicative in `#A` (`LocalField.moduleNorm_eq_mul_of_natCard_eq_mul`), and
`#X₂ = #X₁ · #X₃` for a short exact sequence of representations
(`Rep.natCard_X₂_eq_mul_of_shortExact`), so `LocalField.moduleNorm_mul` needs no finiteness
hypothesis (`Nat.card X = 0` for `X` infinite).

The order hypothesis `[NeZero (Nat.card A : K)]` is the one of the finiteness theorem, and it is
necessary: for `K` of characteristic `p > 0`, `H¹(G_K, ℤ/p) ≅ K/℘(K)` is infinite. The tame case
assumes instead that `#A` is nonzero in the residue field `𝓀[K]`, which implies it. The wild case
`p ∣ #A` with `K` of characteristic `0` is covered by the main theorem; its node
`LocalField.localEulerPoincare_of_natCard_eq_pow` isolates the modules of `p`-power order.
`LocalField.localEulerPoincare` splits `A` along `0 → mA → A → A/mA → 0`, where `#A = pᵉ · m` with
`p ∤ m`: the submodule `mA` is killed by `pᵉ`, so it has `p`-power order (the wild case), and the
quotient `A/mA` is killed by `m`, so its order is nonzero in `𝓀[K]` (the tame case).

The tame case `LocalField.tateEulerChar_eq_one` reduces by dévissage to a module `A` killed by a
prime `ℓ ≠ p` (`LocalField.tateEulerChar_eq_one_of_prime`), where `χ(A) = 1` comes from two bounds,
with no appeal to local duality, to the structure of the tame Galois group, or to Brauer theory.

* `χ(A) ≥ 1` (`LocalField.one_le_tateEulerChar_of_prime`). For `H ⊴ G_K` the fixing subgroup of
  the unramified extension `K'` of degree `ℓᵏ`, `G_K ⧸ H` is cyclic (generated by `σ`), and in
  `Coind_H^{G_K} A` (functions `G_K ⧸ H → A`) the endomorphism `T_σ - 1`, `T_σ` the right
  translation by `σ`, has kernel the constants `≅ A` and vanishes in power `ℓᵏ` (`A` is killed by
  `ℓ`), so `χ(Coind_H^{G_K} A) = χ(A)^(ℓᵏ)` (`LocalField.tateEulerChar_eq_pow_of_nilpotent`). On
  the other hand `χ(Coind_H^{G_K} A) ≥ 1 / #Ĥ¹(G_K, Coind_H^{G_K} A)`, and by Shapiro's lemma
  (`ContinuousCohomology.nonempty_iso_forgottenContCohomology_coindQuot`) and the transport to the
  absolute Galois group of `K'` this is `1 / #Ĥ¹(G_{K'}, A)`, bounded below by a constant depending
  only on `#A` (`LocalField.natCard_tateProfinite_one_le_of_tame`). As `χ(A) > 0`, this forces
  `χ(A) ≥ 1`.
* `χ(A) ≤ 1` (`LocalField.tateEulerChar_le_one_of_prime`). For `U ≤ G_K` open, acting trivially
  on `A` and fixing the `ℓ`-th roots of unity, with fixed field `L`, in
  `0 → A → Coind_U^{G_K} A → Q → 0` the quotient has `χ(Q) ≥ 1`, and
  `χ(Coind_U^{G_K} A) = χ(G_L, A) ≤ 1` (`LocalField.tateEulerChar_le_one_of_trivial`): over `L` the
  module `A` is an iterated extension of copies of `μ_ℓ`, and `χ(G_L, μ_ℓ) ≤ 1` by the Kummer
  sequence (`LocalField.natCard_tateProfinite_rootsOfUnityRep_mul_le`).

Morphisms between subrepresentations are built over a general commutative ring (`Rep.kerSubrep`,
`Rep.powRangeSubrep`, `Rep.rangeQuotient`, …) and specialised to `ℤ`: over `ℤ` itself, instance
synthesis finds `AddCommGroup.toIntModule` on a submodule rather than its `Submodule.module`.

The local-field instance arguments of `LocalField.moduleNorm` are binders of the definition
itself, which needs them (through `LocalField.addVal` and the residue field); the theorems take
them as section variables. `LocalField.tateEulerChar` needs only the field `K`.

For a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, the multiplicativity
`LocalField.tateEulerChar_mul` counts along the long exact sequence of continuous cohomology
(`ContinuousCohomology.map_forgottenContCochainComplex_shortExact`) rather than along the Tate
sequence of `ContinuousCohomology.tateProfinite`: CFT_clean proves the integral Tate sequence exact
at every term except the two terms `Ĥ⁰(X₃)` and `H¹(X₁)` of its seam `Ĥ⁰(X₃) → H¹(X₁)`. In degrees
`0`, `1`, `2` the Tate groups of a finite discrete module have the orders of the continuous
cohomology groups (in degree `0` both are the invariants, `LocalField.tateProfiniteZeroIso`), and
the sequence `0 → H⁰(X₁) → ⋯ → H²(X₃) → 0` is exact at its ends because `H⁰` is the left exact
functor of invariants and `H³(X₁) ≅ Ĥ³(G_K, X₁)` vanishes (`cd(G_K) ≤ 2`,
`LocalField.isZero_tateProfinite_of_three_le`).

This file formalises the Stage 5 nodes `def:module-norm`, `def:tate-euler-char`,
`thm:tate-euler-char-mul`, `thm:local-euler-poincare-tame`, `thm:local-euler-poincare-wild` and
`thm:local-euler-poincare` of blueprint chapter `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §3
* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.7
* J. S. Milne, *Arithmetic Duality Theorems*, Chapter I, Theorem 2.8

## Tags

Euler–Poincaré characteristic, Galois cohomology, local field, finite module
-/

@[expose] public section

open CategoryTheory ValuativeRel

/-! ### Counting in exact sequences, and discreteness of submodules -/

/-- **The order of the middle term of an exact sequence of modules**: if `X₁ → X₂ → X₃` is exact,
then `#X₂ = #(im f) · #(im g)`, as the kernel of `g` is the image of `f` and `X₂ / ker g ≅ im g`.
The orders are `Nat.card`s: if `X₂` is infinite, then so is `ker g` or `im g`, and both sides are
`0`. At every term of a finite exact sequence of finite modules, it makes the alternating product
of the orders telescope (`LocalField.tateEulerChar_mul`); for a short exact sequence it is
`#X₂ = #X₁ · #X₃` (`Rep.natCard_X₂_eq_mul_of_shortExact`). -/
-- blueprint: def:module-norm
theorem CategoryTheory.ShortComplex.Exact.natCard_X₂_eq {R : Type*} [Ring R]
    {S : ShortComplex (ModuleCat R)} (hS : S.Exact) :
    Nat.card S.X₂ = Nat.card (LinearMap.range S.f.hom) * Nat.card (LinearMap.range S.g.hom) := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker S.g.hom),
    Nat.card_congr (LinearMap.quotKerEquivRange S.g.hom).toEquiv, hS.moduleCat_range_eq_ker]

namespace ContinuousCohomology

universe u

/-- A `G`-module with an injective morphism to a discrete `G`-module is discrete: the stabiliser
of `a` is the stabiliser of its image, as the morphism is injective and equivariant. (The
counterpart of `ContinuousCohomology.isDiscrete_of_surjective`.) -/
-- blueprint: thm:tate-euler-char-mul
theorem isDiscrete_of_injective {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
    {A B : Rep k G} (f : A ⟶ B) (hf : Function.Injective f.hom) (hB : IsDiscrete B) :
    IsDiscrete A := by
  intro a
  have hset : {g : G | A.ρ g a = a} = {g : G | B.ρ g (f.hom a) = f.hom a} := by
    ext g
    simp only [Set.mem_ofPred_eq, ← Rep.hom_comm_apply, hf.eq_iff]
  rw [hset]
  exact hB (f.hom a)

end ContinuousCohomology

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-! ### The normalised absolute value of the order of a module -/

open scoped Classical in
/-- The **module norm** `‖#A‖_K` of a type `A` (a finite `G_K`-module in the applications): the
normalised absolute value `q^(-v_K(#A))` of its cardinality `#A = Nat.card A`, where `q = #𝓀[K]` is
the order of the residue field and `v_K = LocalField.addVal K` the normalised valuation, as a
rational number. It is `0 = ‖0‖_K` when `#A` is zero in `K` (for instance when `A` is infinite). -/
-- blueprint: def:module-norm
noncomputable def moduleNorm [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (A : Type*) : ℚ :=
  if h : (Nat.card A : K) = 0 then 0
  else (Nat.card 𝓀[K] : ℚ) ^ (-addVal K (Additive.ofMul (Units.mk0 (Nat.card A : K) h)))

/-! ### The Euler–Poincaré characteristic -/

/-- The **Euler–Poincaré characteristic** `χ(G_K, A) = #Ĥ⁰(G_K, A) · #Ĥ²(G_K, A) / #Ĥ¹(G_K, A)` of
a `G_K`-module `A`, from the orders of its profinite Tate cohomology groups
(`ContinuousCohomology.tateProfinite`), as a rational number. For `K` a nonarchimedean local field
and `A` finite and discrete of order nonzero in `K` the three groups are finite and the other Tate
groups vanish, so this is the alternating product of the orders of all Tate groups of `A`. -/
-- blueprint: def:tate-euler-char
noncomputable def tateEulerChar (A : Rep ℤ G_K) : ℚ :=
  (Nat.card (ContinuousCohomology.tateProfinite A 0) *
      Nat.card (ContinuousCohomology.tateProfinite A 2) : ℚ) /
    Nat.card (ContinuousCohomology.tateProfinite A 1)

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The module norm through the normalised valuation: if the order `#A` is nonzero in `K`, then
`‖#A‖_K = q^(-v_K(#A))`, with `q = #𝓀[K]` and `v_K = LocalField.addVal K`. -/
-- blueprint: def:module-norm
theorem moduleNorm_eq_zpow {A : Type*} (h : (Nat.card A : K) ≠ 0) :
    moduleNorm K A =
      (Nat.card 𝓀[K] : ℚ) ^ (-addVal K (Additive.ofMul (Units.mk0 (Nat.card A : K) h))) := by
  rw [moduleNorm, dite_eq_right h]

variable {K} in
/-- The module norm `‖#A‖_K` is zero exactly when the order `#A` is zero in `K` (for instance
when `A` is infinite): otherwise it is a power of `q = #𝓀[K] ≠ 0`. -/
-- blueprint: def:module-norm
theorem moduleNorm_eq_zero {A : Type*} : moduleNorm K A = 0 ↔ (Nat.card A : K) = 0 := by
  refine ⟨fun h0 => ?_, fun h => by rw [moduleNorm, dite_eq_left h]⟩
  by_contra h
  rw [moduleNorm_eq_zpow K h] at h0
  exact zpow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne') h0

/-- The module norm `‖#A‖_K` depends only on the order `#A`. -/
-- blueprint: def:module-norm
theorem moduleNorm_eq_of_natCard_eq {A B : Type*} (h : Nat.card A = Nat.card B) :
    moduleNorm K A = moduleNorm K B := by
  rw [moduleNorm, moduleNorm, h]

/-- **The module norm is completely multiplicative in the order**: if `#A = #B · #C`, then
`‖#A‖_K = ‖#B‖_K · ‖#C‖_K`. If `#B` or `#C` is zero in `K`, so is `#A`, and both sides are `0`;
otherwise `v_K` is additive on `Kˣ`. -/
-- blueprint: def:module-norm
theorem moduleNorm_eq_mul_of_natCard_eq_mul {A B C : Type*}
    (h : Nat.card A = Nat.card B * Nat.card C) :
    moduleNorm K A = moduleNorm K B * moduleNorm K C := by
  by_cases hB : (Nat.card B : K) = 0
  · rw [moduleNorm_eq_zero.2 hB, zero_mul, moduleNorm_eq_zero, h, Nat.cast_mul, hB,
      zero_mul]
  by_cases hC : (Nat.card C : K) = 0
  · rw [moduleNorm_eq_zero.2 hC, mul_zero, moduleNorm_eq_zero, h, Nat.cast_mul, hC,
      mul_zero]
  have hA : (Nat.card A : K) ≠ 0 := by
    rw [h, Nat.cast_mul]
    exact mul_ne_zero hB hC
  have hu : Units.mk0 (Nat.card A : K) hA =
      Units.mk0 (Nat.card B : K) hB * Units.mk0 (Nat.card C : K) hC :=
    Units.ext (by rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, h, Nat.cast_mul])
  rw [moduleNorm_eq_zpow K hA, moduleNorm_eq_zpow K hB, moduleNorm_eq_zpow K hC, hu, ofMul_mul,
    map_add, neg_add, zpow_add₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

/-- **The module norm of a direct sum** is the product of the module norms:
`‖#(A × B)‖_K = ‖#A‖_K · ‖#B‖_K`. -/
-- blueprint: def:module-norm
theorem moduleNorm_prod (A B : Type*) : moduleNorm K (A × B) = moduleNorm K A * moduleNorm K B :=
  moduleNorm_eq_mul_of_natCard_eq_mul K (Nat.card_prod A B)

/-- **The order of the middle term of a short exact sequence** of representations is the product
of the orders of the outer terms: for `0 → X₁ → X₂ → X₃ → 0` short exact, `#X₂ = #X₁ · #X₃`, as
`X₁` is the kernel of `X₂ → X₃` and `X₃` its image
(`CategoryTheory.ShortComplex.Exact.natCard_X₂_eq` for the underlying exact sequence of modules,
whose first map is injective and second surjective). With the convention `Nat.card X = 0` for `X`
infinite, no finiteness hypothesis is needed. -/
-- blueprint: def:module-norm
theorem _root_.Rep.natCard_X₂_eq_mul_of_shortExact {k G : Type*} [Ring k] [Monoid G]
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    Nat.card S.X₂ = Nat.card S.X₁ * Nat.card S.X₃ := by
  have hf : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  have hg : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  have h : Nat.card S.X₂ = Nat.card (LinearMap.range S.f.hom.toLinearMap) *
      Nat.card (LinearMap.range S.g.hom.toLinearMap) :=
    (hS.exact.map (forget₂ (Rep k G) (ModuleCat k))).natCard_X₂_eq
  rw [h, Nat.card_congr (LinearEquiv.ofInjective _ hf).toEquiv.symm,
    Nat.card_congr (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hg)).toEquiv]

/-- **The module norm is multiplicative in short exact sequences**: for `0 → X₁ → X₂ → X₃ → 0`
short exact, `‖#X₂‖_K = ‖#X₁‖_K · ‖#X₃‖_K`, since `#X₂ = #X₁ · #X₃`
(`Rep.natCard_X₂_eq_mul_of_shortExact`) and the module norm is completely multiplicative in the
order (`LocalField.moduleNorm_eq_mul_of_natCard_eq_mul`). No finiteness hypothesis is needed: if
`X₂` is infinite, so is `X₁` or `X₃`, and both sides are `0`. -/
-- blueprint: def:module-norm
theorem moduleNorm_mul (S : ShortComplex (Rep ℤ G_K)) (hS : S.ShortExact) :
    moduleNorm K S.X₂ = moduleNorm K S.X₁ * moduleNorm K S.X₃ :=
  moduleNorm_eq_mul_of_natCard_eq_mul K (Rep.natCard_X₂_eq_mul_of_shortExact hS)

/-- **The module norm of a module of order prime to the residue characteristic is `1`**: if `#A`
is nonzero in the residue field `𝓀[K]`, it is a unit of `𝒪[K]`, so `v_K(#A) = 0` and
`‖#A‖_K = 1`. -/
-- blueprint: def:module-norm
theorem moduleNorm_eq_one (A : Type*) [NeZero (Nat.card A : 𝓀[K])] : moduleNorm K A = 1 := by
  have hu : IsUnit (Nat.card A : 𝒪[K]) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    exact NeZero.ne _
  have h : (Nat.card A : K) ≠ 0 := fun h0 => hu.ne_zero (Subtype.ext (by simpa using h0))
  have he : Units.mk0 (Nat.card A : K) h =
      Units.mk0 ((Nat.card A : 𝒪[K]) : K) (by rwa [Subring.coe_natCast]) :=
    Units.ext (by rw [Units.val_mk0, Units.val_mk0, Subring.coe_natCast])
  have h0 : IsDiscreteValuationRing.addVal 𝒪[K] (Nat.card A : 𝒪[K]) = 0 :=
    hu.unit_spec ▸ IsDiscreteValuationRing.addVal_eq_zero_of_unit hu.unit
  rw [moduleNorm_eq_zpow K h, he, addVal_integer K _ hu.ne_zero, h0, ENat.toNat_zero,
    Nat.cast_zero, neg_zero, zpow_zero]

open ContinuousCohomology in
/-- **The Tate groups of a finite module in degrees `i ≥ 0` have the orders of its continuous
cohomology groups**: for `A` finite and discrete, `#Ĥⁱ(G_K, A) = #Hⁱ(G_K, A)`, with `Hⁱ(G_K, A)`
CFT_clean's continuous cohomology `ContinuousCohomology.forgottenContCohomologyFunctor i`. In
degree `0` both groups are the invariants `A^{G_K}` (`LocalField.tateProfiniteZeroIso`,
`ContinuousCohomology.forgottenContCohomologyZeroIso`); in degrees `i ≥ 1` the Tate group is the
continuous cohomology group (`ContinuousCohomology.tateProfiniteForgottenContIso`). -/
-- blueprint: thm:tate-euler-char-mul
theorem natCard_tateProfinite_eq_natCard_forgottenContCohomology (A : Rep ℤ G_K) [Finite A]
    (hA : IsDiscrete A) (i : ℕ) :
    Nat.card (tateProfinite A i) = Nat.card ((forgottenContCohomologyFunctor i).obj A) := by
  rcases i with _ | i
  · exact Nat.card_congr ((tateProfiniteZeroIso K A hA) ≪≫
      (forgottenContCohomologyZeroIso.app A).symm).toLinearEquiv.toEquiv
  · exact Nat.card_congr
      (tateProfiniteForgottenContIso A hA (i + 1 : ℕ) (by omega)).toLinearEquiv.toEquiv

open ContinuousCohomology in
/-- **The Euler–Poincaré characteristic is multiplicative in short exact sequences**: for
`0 → X₁ → X₂ → X₃ → 0` short exact with `X₂` finite, discrete and of order nonzero in `K` (so are
`X₁` and `X₃`), `χ(G_K, X₂) = χ(G_K, X₁) · χ(G_K, X₃)`.

The Tate groups of degrees `0`, `1` and `2` of a finite discrete module have the orders of its
continuous cohomology groups
(`LocalField.natCard_tateProfinite_eq_natCard_forgottenContCohomology`), and the long exact
sequence of continuous cohomology
`0 → H⁰(X₁) → H⁰(X₂) → H⁰(X₃) → H¹(X₁) → ⋯ → H²(X₂) → H²(X₃) → 0` is an exact sequence of
finite groups: it starts with `0` as `H⁰` is the left exact functor of invariants, and it ends
with `0` as the next term `H³(X₁) ≅ Ĥ³(G_K, X₁)` vanishes
(`LocalField.isZero_tateProfinite_of_three_le`). The order of each term is the product of the
orders of the images of the two maps at that term
(`CategoryTheory.ShortComplex.Exact.natCard_X₂_eq`), so the products of the orders of the terms
in odd and in even position agree, which is the multiplicativity of `χ`. -/
-- blueprint: thm:tate-euler-char-mul
theorem tateEulerChar_mul (S : ShortComplex (Rep ℤ G_K)) (hS : S.ShortExact) [Finite S.X₂]
    (hd : ContinuousCohomology.IsDiscrete S.X₂) [NeZero (Nat.card S.X₂ : K)] :
    tateEulerChar K S.X₂ = tateEulerChar K S.X₁ * tateEulerChar K S.X₃ := by
  -- `X₁` and `X₃` are finite, discrete and of order nonzero in `K` (killed by `#X₂`)
  have hf : Function.Injective S.f.hom := (Rep.mono_iff_injective S.f).1 hS.mono_f
  have hg : Function.Surjective S.g.hom := (Rep.epi_iff_surjective S.g).1 hS.epi_g
  have : Finite S.X₁ := Finite.of_injective _ hf
  have : Finite S.X₃ := Finite.of_surjective _ hg
  have hd₁ : IsDiscrete S.X₁ := isDiscrete_of_injective S.f hf hd
  have hd₃ : IsDiscrete S.X₃ := isDiscrete_of_surjective S.g hg hd
  have : NeZero (Nat.card S.X₁ : K) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne (Nat.card S.X₂ : K)) fun a =>
      hf (by rw [map_nsmul, card_nsmul_eq_zero', map_zero])⟩
  have : NeZero (Nat.card S.X₃ : K) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne (Nat.card S.X₂ : K)) fun c => by
      obtain ⟨b, rfl⟩ := hg c
      rw [← map_nsmul, card_nsmul_eq_zero', map_zero]⟩
  -- the orders of the Tate groups in degrees `0, 1, 2` are those of continuous cohomology
  have hc (X : Rep ℤ G_K) [Finite X] (hX : IsDiscrete X) :
      Nat.card (tateProfinite X 0) = Nat.card ((forgottenContCohomologyFunctor 0).obj X) ∧
      Nat.card (tateProfinite X 1) = Nat.card ((forgottenContCohomologyFunctor 1).obj X) ∧
      Nat.card (tateProfinite X 2) = Nat.card ((forgottenContCohomologyFunctor 2).obj X) :=
    ⟨natCard_tateProfinite_eq_natCard_forgottenContCohomology K X hX 0,
      natCard_tateProfinite_eq_natCard_forgottenContCohomology K X hX 1,
      natCard_tateProfinite_eq_natCard_forgottenContCohomology K X hX 2⟩
  obtain ⟨c₁₀, c₁₁, c₁₂⟩ := hc S.X₁ hd₁
  obtain ⟨c₂₀, c₂₁, c₂₂⟩ := hc S.X₂ hd
  obtain ⟨c₃₀, c₃₁, c₃₂⟩ := hc S.X₃ hd₃
  -- the long exact sequence of continuous cohomology, and the orders of the images of its maps
  have hE := map_forgottenContCochainComplex_shortExact hS hd
  set r₁ := Nat.card (LinearMap.range ((forgottenContCohomologyFunctor 0).map S.f).hom)
  set r₂ := Nat.card (LinearMap.range ((forgottenContCohomologyFunctor 0).map S.g).hom)
  set r₃ := Nat.card (LinearMap.range (hE.δ 0 1 rfl).hom)
  set r₄ := Nat.card (LinearMap.range ((forgottenContCohomologyFunctor 1).map S.f).hom)
  set r₅ := Nat.card (LinearMap.range ((forgottenContCohomologyFunctor 1).map S.g).hom)
  set r₆ := Nat.card (LinearMap.range (hE.δ 1 2 rfl).hom)
  set r₇ := Nat.card (LinearMap.range ((forgottenContCohomologyFunctor 2).map S.f).hom)
  set r₈ := Nat.card (LinearMap.range ((forgottenContCohomologyFunctor 2).map S.g).hom)
  -- exactness at `H⁰(X₁)`: the map `H⁰(X₁) → H⁰(X₂)` is `X₁^{G_K} → X₂^{G_K}`, injective
  have e₁ : Nat.card ((forgottenContCohomologyFunctor 0).obj S.X₁) = r₁ := by
    have := hS.mono_f
    have : Mono ((forgottenContCohomologyFunctor 0).map S.f ≫
        forgottenContCohomologyZeroIso.hom.app S.X₂) := by
      rw [forgottenContCohomologyZeroIso.hom.naturality S.f]
      infer_instance
    have : Mono ((forgottenContCohomologyFunctor 0).map S.f) :=
      mono_of_mono _ (forgottenContCohomologyZeroIso.hom.app S.X₂)
    exact Nat.card_congr
      (LinearEquiv.ofInjective _ ((ModuleCat.mono_iff_injective _).1 this)).toEquiv
  -- exactness at the inner terms
  have e₂ : Nat.card ((forgottenContCohomologyFunctor 0).obj S.X₂) = r₁ * r₂ :=
    (hE.homology_exact₂ 0).natCard_X₂_eq
  have e₃ : Nat.card ((forgottenContCohomologyFunctor 0).obj S.X₃) = r₂ * r₃ :=
    (hE.homology_exact₃ 0 1 rfl).natCard_X₂_eq
  have e₄ : Nat.card ((forgottenContCohomologyFunctor 1).obj S.X₁) = r₃ * r₄ :=
    (hE.homology_exact₁ 0 1 rfl).natCard_X₂_eq
  have e₅ : Nat.card ((forgottenContCohomologyFunctor 1).obj S.X₂) = r₄ * r₅ :=
    (hE.homology_exact₂ 1).natCard_X₂_eq
  have e₆ : Nat.card ((forgottenContCohomologyFunctor 1).obj S.X₃) = r₅ * r₆ :=
    (hE.homology_exact₃ 1 2 rfl).natCard_X₂_eq
  have e₇ : Nat.card ((forgottenContCohomologyFunctor 2).obj S.X₁) = r₆ * r₇ :=
    (hE.homology_exact₁ 1 2 rfl).natCard_X₂_eq
  have e₈ : Nat.card ((forgottenContCohomologyFunctor 2).obj S.X₂) = r₇ * r₈ :=
    (hE.homology_exact₂ 2).natCard_X₂_eq
  -- exactness at `H²(X₃)`: the next term `H³(X₁) ≅ Ĥ³(G_K, X₁)` vanishes (`cd(G_K) ≤ 2`)
  have e₉ : Nat.card ((forgottenContCohomologyFunctor 2).obj S.X₃) = r₈ := by
    have hz : Limits.IsZero ((forgottenContCohomologyFunctor 3).obj S.X₁) :=
      (isZero_tateProfinite_of_three_le K S.X₁ hd₁ le_rfl).of_iso
        (tateProfiniteForgottenContIso S.X₁ hd₁ 3 (by norm_num)).symm
    have hsurj := (ModuleCat.epi_iff_surjective _).1
      ((hE.homology_exact₃ 2 3 rfl).epi_f (hz.eq_of_tgt _ _))
    exact (Nat.card_congr (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hsurj)).toEquiv).symm
  -- the alternating product: the orders are positive, and both products telescope
  have p₁ : r₃ * r₄ ≠ 0 := by
    have := finite_tateProfinite_of_finite K S.X₁ hd₁ 1
    rw [← e₄, ← c₁₁]
    exact Nat.card_pos.ne'
  have p₃ : r₅ * r₆ ≠ 0 := by
    have := finite_tateProfinite_of_finite K S.X₃ hd₃ 1
    rw [← e₆, ← c₃₁]
    exact Nat.card_pos.ne'
  have h₃ : (r₃ : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_ne_zero_iff.1 p₁).1
  have h₄ : (r₄ : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_ne_zero_iff.1 p₁).2
  have h₅ : (r₅ : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_ne_zero_iff.1 p₃).1
  have h₆ : (r₆ : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_ne_zero_iff.1 p₃).2
  rw [tateEulerChar, tateEulerChar, tateEulerChar, c₁₀, c₁₁, c₁₂, c₂₀, c₂₁, c₂₂, c₃₀, c₃₁, c₃₂,
    e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉]
  push_cast
  field_simp

/-! ### The tame case: helper lemmas -/

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
open ContinuousCohomology in
/-- The Euler–Poincaré characteristic of isomorphic modules is the same. -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_congr {A B : Rep ℤ G_K} (e : A ≅ B) :
    tateEulerChar K A = tateEulerChar K B := by
  rw [tateEulerChar, tateEulerChar,
    Nat.card_congr (ClassFieldTheory.tateProfiniteMapIso e 0).toLinearEquiv.toEquiv,
    Nat.card_congr (ClassFieldTheory.tateProfiniteMapIso e 1).toLinearEquiv.toEquiv,
    Nat.card_congr (ClassFieldTheory.tateProfiniteMapIso e 2).toLinearEquiv.toEquiv]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
open ContinuousCohomology in
/-- The Euler–Poincaré characteristic of a zero module is `1`: its Tate groups vanish. -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_of_subsingleton (A : Rep ℤ G_K) [Subsingleton A] :
    tateEulerChar K A = 1 := by
  have h (i : ℤ) : Nat.card (tateProfinite A i) = 1 := by
    have := ModuleCat.subsingleton_of_isZero (isZero_tateProfinite_of_subsingleton A i)
    exact Nat.card_unique
  rw [tateEulerChar, h, h, h]
  norm_num

/-- A `G`-isomorphism of representations from a bijective morphism. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.isIso_of_bijective {k G : Type*} [CommRing k] [Monoid G] {A B : Rep k G}
    (f : A ⟶ B) (hf : Function.Bijective f.hom) : IsIso f := by
  have : IsIso ((forget (Rep k G)).map f) := (isIso_iff_bijective _).2 hf
  exact isIso_of_reflects_iso f (forget (Rep k G))

/-- The kernel of a morphism of representations is stable under the action. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.ker_le_comap {k G : Type*} [CommRing k] [Monoid G] {Y Z : Rep k G}
    (f : Y ⟶ Z) (g : G) :
    LinearMap.ker f.hom.toLinearMap ≤ (LinearMap.ker f.hom.toLinearMap).comap (Y.ρ g) :=
  fun y (hy : f.hom y = 0) => show f.hom (Y.ρ g y) = 0 by rw [Rep.hom_comm_apply, hy, map_zero]

/-- The kernel of a morphism of representations, as a subrepresentation. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable abbrev _root_.Rep.kerSubrep {k G : Type*} [CommRing k] [Monoid G] {Y Z : Rep k G}
    (f : Y ⟶ Z) : Rep k G :=
  Rep.subrepresentation Y (LinearMap.ker f.hom.toLinearMap) (Rep.ker_le_comap f)

/-- **The kernel sequence of a surjective morphism** `0 → ker f → Y → Z → 0` is short exact. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.kerSubrep_shortExact {k G : Type*} [CommRing k] [Monoid G] {Y Z : Rep k G}
    (f : Y ⟶ Z) (hf : Function.Surjective f.hom) :
    (ShortComplex.mk (Rep.subtype Y (LinearMap.ker f.hom.toLinearMap) (Rep.ker_le_comap f)) f
      (by apply Rep.hom_ext; ext y; exact y.property)).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply Functor.reflects_exact_of_faithful (forget₂ (Rep k G) (ModuleCat k))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro y
    exact ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.property⟩
  · rw [Rep.mono_iff_injective]
    exact Subtype.val_injective
  · rw [Rep.epi_iff_surjective]
    exact hf

open ContinuousCohomology in
/-- **Multiplicativity along a surjection**: for `f : Y → Z` a surjective morphism with `Y` finite,
discrete and of order nonzero in `K`, `χ(Y) = χ(ker f) · χ(Z)`
(`LocalField.tateEulerChar_mul` on `0 → ker f → Y → Z → 0`). -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_eq_mul_of_surjective {Y Z : Rep ℤ G_K} [Finite Y] (hY : IsDiscrete Y)
    [NeZero (Nat.card Y : K)] (f : Y ⟶ Z) (hf : Function.Surjective f.hom) :
    tateEulerChar K Y = tateEulerChar K (Rep.kerSubrep f) * tateEulerChar K Z := by
  have hS := Rep.kerSubrep_shortExact f hf
  have h := tateEulerChar_mul K _ hS hY
  exact h

/-- For an additive homomorphism `f`, `#M = #(ker f) · #(range f)`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.AddMonoidHom.natCard_eq_mul_natCard_ker_range {M N : Type*} [AddGroup M]
    [AddGroup N] (f : M →+ N) : Nat.card M = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

/-- The powers of an endomorphism of a representation are equivariant. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.pow_toLinearMap_comm {k G : Type*} [CommRing k] [Monoid G] {Y : Rep k G}
    (d : Y ⟶ Y) (j : ℕ) (g : G) (y : Y) :
    (d.hom.toLinearMap ^ j) (Y.ρ g y) = Y.ρ g ((d.hom.toLinearMap ^ j) y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp]
    exact Rep.hom_comm_apply d g _

/-- The image of the `j`-th power of an endomorphism `d` of a representation, as a
subrepresentation. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable abbrev _root_.Rep.powRangeSubrep {k G : Type*} [CommRing k] [Monoid G]
    {Y : Rep k G} (d : Y ⟶ Y) (j : ℕ) : Rep k G :=
  Rep.subrepresentation Y (LinearMap.range (d.hom.toLinearMap ^ j)) fun g => by
    rintro _ ⟨z, rfl⟩
    exact ⟨Y.ρ g z, Rep.pow_toLinearMap_comm d j g z⟩

/-- An endomorphism `d` maps the image of `dʲ` onto the image of `dʲ⁺¹`. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable def _root_.Rep.powRangeSubrepMap {k G : Type*} [CommRing k] [Monoid G]
    {Y : Rep k G} (d : Y ⟶ Y) (j : ℕ) : Rep.powRangeSubrep d j ⟶ Rep.powRangeSubrep d (j + 1) :=
  Rep.ofHom ⟨{ toFun := fun y => ⟨d.hom y.val, by
                obtain ⟨z, hz⟩ := y.property
                exact ⟨z, by rw [pow_succ', mul_apply_eq_comp, hz]; rfl⟩⟩,
               map_add' := fun y y' => Subtype.ext (map_add d.hom y.val y'.val),
               map_smul' := fun r y => Subtype.ext (map_smul d.hom r y.val) },
    fun g => LinearMap.ext fun y => Subtype.ext (Rep.hom_comm_apply d g y.val)⟩

/-- `Rep.powRangeSubrepMap d j` is `d` on elements. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.powRangeSubrepMap_apply {k G : Type*} [CommRing k] [Monoid G]
    {Y : Rep k G} (d : Y ⟶ Y) (j : ℕ) (y : Rep.powRangeSubrep d j) :
    ((Rep.powRangeSubrepMap d j).hom y).val = d.hom y.val :=
  rfl

/-- `Rep.powRangeSubrepMap d j` is onto. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.powRangeSubrepMap_surjective {k G : Type*} [CommRing k] [Monoid G]
    {Y : Rep k G} (d : Y ⟶ Y) (j : ℕ) : Function.Surjective (Rep.powRangeSubrepMap d j).hom := by
  rintro ⟨_, z, rfl⟩
  refine ⟨⟨(d.hom.toLinearMap ^ j) z, z, rfl⟩, Subtype.ext ?_⟩
  rw [Rep.powRangeSubrepMap_apply]
  change d.hom.toLinearMap ((d.hom.toLinearMap ^ j) z) = _
  rw [← mul_apply_eq_comp, ← pow_succ']

/-- The kernel of `Rep.powRangeSubrepMap d j` receives a morphism from `C` when `ι : C → Y`
lands in `ker d` and in the image of `dʲ`. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable def _root_.Rep.toKerPowRangeSubrepMap {k G : Type*} [CommRing k] [Monoid G]
    {Y C : Rep k G} (d : Y ⟶ Y) (j : ℕ) (ι : C ⟶ Y) (h₁ : ∀ c, d.hom (ι.hom c) = 0)
    (h₂ : ∀ c, ι.hom c ∈ LinearMap.range (d.hom.toLinearMap ^ j)) :
    C ⟶ Rep.kerSubrep (Rep.powRangeSubrepMap d j) :=
  Rep.ofHom ⟨{ toFun := fun c => ⟨⟨ι.hom c, h₂ c⟩, Subtype.ext (h₁ c)⟩,
               map_add' := fun c c' => Subtype.ext (Subtype.ext (map_add ι.hom c c')),
               map_smul' := fun r c => Subtype.ext (Subtype.ext (map_smul ι.hom r c)) },
    fun g => LinearMap.ext fun c => Subtype.ext (Subtype.ext (Rep.hom_comm_apply ι g c))⟩

/-- `Rep.toKerPowRangeSubrepMap` is `ι` on elements. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.toKerPowRangeSubrepMap_apply {k G : Type*} [CommRing k] [Monoid G]
    {Y C : Rep k G} (d : Y ⟶ Y) (j : ℕ) (ι : C ⟶ Y) (h₁ : ∀ c, d.hom (ι.hom c) = 0)
    (h₂ : ∀ c, ι.hom c ∈ LinearMap.range (d.hom.toLinearMap ^ j)) (c : C) :
    (((Rep.toKerPowRangeSubrepMap d j ι h₁ h₂).hom c).val).val = ι.hom c :=
  rfl

/-- The inclusion of `Y` as the image of `d⁰ = 1`. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable def _root_.Rep.toPowRangeSubrepZero {k G : Type*} [CommRing k] [Monoid G]
    {Y : Rep k G} (d : Y ⟶ Y) : Y ⟶ Rep.powRangeSubrep d 0 :=
  Rep.ofHom ⟨{ toFun := fun y => ⟨y, y, by rw [pow_zero, one_apply_eq_self]⟩,
               map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl },
    fun _ => rfl⟩

/-- `Rep.toPowRangeSubrepZero d` is bijective. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.toPowRangeSubrepZero_bijective {k G : Type*} [CommRing k] [Monoid G]
    {Y : Rep k G} (d : Y ⟶ Y) : Function.Bijective (Rep.toPowRangeSubrepZero d).hom :=
  ⟨fun _ _ h => congrArg Subtype.val h, fun z => ⟨z.val, rfl⟩⟩

open ContinuousCohomology in
/-- **The Euler–Poincaré characteristic along a nilpotent endomorphism**: let `d` be an
endomorphism of a finite discrete `G_K`-module `Y` of order nonzero in `K`, with `dᵐ = 0`, whose
kernel is the image of an injective morphism `ι : C → Y`, and with `#Y = #Cᵐ`. Then
`χ(Y) = χ(C)ᵐ`.

The kernel of `dʲ` has at most `#Cʲ` elements (`d` maps it to the kernel of `dʲ⁻¹` with kernel
`ker d`), so the image of `dᵐ⁻¹`, contained in `ker d`, has at least `#Y / #Cᵐ⁻¹ = #C` elements:
it is `ker d`, which therefore lies in the image of every `dʲ`, `j < m`. In the filtration of `Y`
by the images of the `dʲ` (`Rep.powRangeSubrep`), `d` maps the image of `dʲ` onto that of
`dʲ⁺¹` with kernel `ker d ≅ C` (`LocalField.tateEulerChar_eq_mul_of_surjective`), and the image of
`dᵐ` is `0`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_eq_pow_of_nilpotent {Y C : Rep ℤ G_K} [Finite Y] (hY : IsDiscrete Y)
    [NeZero (Nat.card Y : K)] (d : Y ⟶ Y) (ι : C ⟶ Y) (hι : Function.Injective ι.hom)
    (hker : ∀ y, d.hom y = 0 ↔ y ∈ Set.range ι.hom) {m : ℕ}
    (hm : ∀ y, (d.hom.toLinearMap ^ m) y = 0) (hcard : Nat.card Y = Nat.card C ^ m) :
    tateEulerChar K Y = tateEulerChar K C ^ m := by
  set D : Module.End ℤ Y := d.hom.toLinearMap with hD
  have : Finite C := Finite.of_injective _ hι
  have hDy (y : Y) : D y = d.hom y := rfl
  -- `ker D ≅ C`
  have hC : Nat.card {y : Y // D y = 0} = Nat.card C := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun c => (⟨ι.hom c, (hker _).2 ⟨c, rfl⟩⟩ : {y : Y // D y = 0}))
      ⟨fun c c' h => hι (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩)).symm
    obtain ⟨c, rfl⟩ := (hker y).1 hy
    exact ⟨c, rfl⟩
  -- `#ker Dʲ ≤ #Cʲ`
  have hkerpow (j : ℕ) : Nat.card (D ^ j).toAddMonoidHom.ker ≤ Nat.card C ^ j := by
    induction j with
    | zero =>
      rw [pow_zero]
      refine Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.val = 0 := a.property
      have hb : b.val = 0 := b.property
      rw [ha, hb]
    | succ j ih =>
      let f : (D ^ (j + 1)).toAddMonoidHom.ker →+ (D ^ j).toAddMonoidHom.ker :=
        { toFun := fun y => ⟨D y.val, show (D ^ j) (D y.val) = 0 by
            rw [← mul_apply_eq_comp, ← pow_succ]
            exact y.property⟩
          map_zero' := Subtype.ext (map_zero D)
          map_add' := fun y y' => Subtype.ext (map_add D y.val y'.val) }
      rw [f.natCard_eq_mul_natCard_ker_range, pow_succ' (Nat.card C) j]
      refine Nat.mul_le_mul ?_ ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans ih)
      rw [← hC]
      refine Nat.card_le_card_of_injective (fun z => (⟨z.val.val, ?_⟩ : {y : Y // D y = 0})) ?_
      · exact congrArg Subtype.val z.property
      · intro z z' h
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h')
  -- `ker D` lies in the image of every `Dʲ`, `j < m`
  have hsub : ∀ y, D y = 0 → ∀ j < m, y ∈ LinearMap.range (D ^ j) := by
    intro y hy j hj
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    let incl : (D ^ m').toAddMonoidHom.range → {y : Y // D y = 0} := fun z => ⟨z.val, by
      obtain ⟨w, hw⟩ := z.property
      rw [← hw]
      change D ((D ^ m') w) = 0
      rw [← mul_apply_eq_comp, ← pow_succ']
      exact hm w⟩
    have h2 : Nat.card {y : Y // D y = 0} ≤ Nat.card (D ^ m').toAddMonoidHom.range := by
      have h := (D ^ m').toAddMonoidHom.natCard_eq_mul_natCard_ker_range
      rw [hcard, pow_succ] at h
      rw [hC]
      refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (Nat.card_pos (α := C)) m')
      rw [h]
      exact Nat.mul_le_mul_right _ (hkerpow m')
    have hinj : Function.Injective incl := fun z z' h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    obtain ⟨⟨z, w, hw⟩, hz⟩ := (hinj.bijective_of_nat_card_le h2).2 ⟨y, hy⟩
    have hzy : z = y := congrArg Subtype.val hz
    refine ⟨(D ^ (m' - j)) w, ?_⟩
    rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' (by omega), ← hzy]
    exact hw
  -- the filtration by the images of the `Dʲ`
  have hRfin (j : ℕ) : Finite (Rep.powRangeSubrep d j) :=
    inferInstanceAs (Finite (LinearMap.range (D ^ j)))
  have hRd (j : ℕ) : IsDiscrete (Rep.powRangeSubrep d j) :=
    isDiscrete_subrepresentation _ _ hY
  have hRne (j : ℕ) : NeZero (Nat.card (Rep.powRangeSubrep d j) : K) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne (Nat.card Y : K)) fun z =>
      Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact card_nsmul_eq_zero')⟩
  -- the kernel of `d` on the image of `dʲ` is `C`, for `j < m`
  have hkerF (j : ℕ) (hj : j < m) :
      tateEulerChar K (Rep.kerSubrep (Rep.powRangeSubrepMap d j)) = tateEulerChar K C := by
    have h₁ (c : C) : d.hom (ι.hom c) = 0 := (hker _).2 ⟨c, rfl⟩
    let ψ := Rep.toKerPowRangeSubrepMap d j ι h₁ fun c => hsub _ (h₁ c) j hj
    have hψ : Function.Bijective ψ.hom := by
      refine ⟨fun c c' h => hι ?_, fun ⟨⟨y, hy⟩, hy'⟩ => ?_⟩
      · rw [← Rep.toKerPowRangeSubrepMap_apply d j ι h₁ (fun c => hsub _ (h₁ c) j hj) c,
          ← Rep.toKerPowRangeSubrepMap_apply d j ι h₁ (fun c => hsub _ (h₁ c) j hj) c']
        exact congrArg (fun z => z.val.val) h
      · obtain ⟨c, rfl⟩ := (hker y).1 (congrArg Subtype.val hy')
        exact ⟨c, rfl⟩
    have := Rep.isIso_of_bijective ψ hψ
    exact (tateEulerChar_congr K (asIso ψ)).symm
  -- induction from the top of the filtration
  have hstep : ∀ i ≤ m, tateEulerChar K (Rep.powRangeSubrep d (m - i)) =
      tateEulerChar K C ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      have : Subsingleton (Rep.powRangeSubrep d m) := ⟨fun x y => Subtype.ext (by
        obtain ⟨a, ha⟩ := x.property
        obtain ⟨b, hb⟩ := y.property
        rw [← ha, ← hb, hm a, hm b])⟩
      rw [Nat.sub_zero, tateEulerChar_of_subsingleton, pow_zero]
    | succ i ih =>
      intro hi
      have := hRfin (m - (i + 1))
      have := hRne (m - (i + 1))
      have h := tateEulerChar_eq_mul_of_surjective K (hRd (m - (i + 1)))
        (Rep.powRangeSubrepMap d (m - (i + 1))) (Rep.powRangeSubrepMap_surjective d _)
      have h' : tateEulerChar K (Rep.powRangeSubrep d (m - (i + 1) + 1)) =
          tateEulerChar K C ^ i := by
        rw [show m - (i + 1) + 1 = m - i by omega]
        exact ih (by omega)
      rw [h, h', hkerF _ (by omega), pow_succ']
  -- `Y` is the image of `d⁰`
  have := Rep.isIso_of_bijective _ (Rep.toPowRangeSubrepZero_bijective d)
  rw [tateEulerChar_congr K (asIso (Rep.toPowRangeSubrepZero d)), ← hstep m le_rfl,
    Nat.sub_self]

/-- **`(t - 1)^(ℓᵏ) = t^(ℓᵏ) - 1` on a module killed by a prime `ℓ`**: the polynomial
`(X - 1)^(ℓᵏ) - (X^(ℓᵏ) - 1)` vanishes modulo `ℓ`, so it is `ℓ` times an integer polynomial. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Module.End.sub_one_pow_prime_pow_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {ℓ : ℕ} (hℓ : ℓ.Prime) (hM : ∀ m : M, ℓ • m = 0) (t : Module.End R M) (k : ℕ)
    (m : M) :
    ((t - 1) ^ (ℓ ^ k)) m = (t ^ (ℓ ^ k)) m - m := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  open Polynomial in
  set P : ℤ[X] := (X - 1) ^ (ℓ ^ k) - (X ^ (ℓ ^ k) - 1) with hP
  have hmap : P.map (Int.castRingHom (ZMod ℓ)) = 0 := by
    rw [hP, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, sub_pow_char_pow, one_pow,
      sub_self]
  obtain ⟨Q, hQ⟩ : Polynomial.C (ℓ : ℤ) ∣ P := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by
    have := congrArg (·.coeff i) hmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  have h := congrArg (fun p => (Polynomial.aeval t p) m) hQ
  simp only [hP, map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul, map_natCast,
    LinearMap.sub_apply, mul_apply_eq_comp, natCast_apply_eq_smul, hM] at h
  rw [sub_eq_zero, one_apply_eq_self] at h
  exact h

universe w in
/-- Right translation by `σ ∈ G ⧸ H` on the coinduced module `coindQuot H A`, for `H` normal:
`(T f)(x) = f(x σ)`; it commutes with the action. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable def _root_.ContinuousCohomology.coindQuotTranslate {k G : Type w} [CommRing k]
    [Group G] (H : Subgroup G) [H.Normal] (A : Rep k G) (σ : G ⧸ H) :
    ContinuousCohomology.coindQuot H A ⟶ ContinuousCohomology.coindQuot H A :=
  Rep.ofHom ⟨{ toFun := fun f x => f (x * σ),
               map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl },
    fun g => LinearMap.ext fun f => funext fun x => by
      change A.ρ g (f (g⁻¹ • (x * σ))) = A.ρ g (f (g⁻¹ • x * σ))
      induction x using QuotientGroup.induction_on with | H x => ?_
      induction σ using QuotientGroup.induction_on with | H s => ?_
      simp only [← QuotientGroup.mk_mul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]⟩

universe w in
/-- The inclusion of `A` into `coindQuot H A` as the constant functions. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable def _root_.ContinuousCohomology.coindQuotConst {k G : Type w} [CommRing k]
    [Group G] (H : Subgroup G) (A : Rep k G) : A ⟶ ContinuousCohomology.coindQuot H A :=
  Rep.ofHom ⟨{ toFun := fun a _ => a,
               map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl },
    fun _ => rfl⟩

universe w in
/-- `T_σ - 1` vanishes exactly on the constant functions when `σ` generates `G ⧸ H`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.ContinuousCohomology.coindQuotTranslate_sub_id_eq_zero_iff {k G : Type w}
    [CommRing k] [Group G] (H : Subgroup G) [H.Normal] (A : Rep k G) (σ : G ⧸ H)
    (hσ : ∀ x : G ⧸ H, ∃ i : ℕ, σ ^ i = x) (f : ContinuousCohomology.coindQuot H A) :
    (ContinuousCohomology.coindQuotTranslate H A σ - 𝟙 _).hom f = 0 ↔
      f ∈ Set.range (ContinuousCohomology.coindQuotConst H A).hom := by
  change (fun x => f (x * σ)) - f = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro hf
    have hpow (j : ℕ) (x : G ⧸ H) : f (x * σ ^ j) = f x := by
      induction j with
      | zero => rw [pow_zero, mul_one]
      | succ j ih => rw [pow_succ, ← mul_assoc, congrFun hf (x * σ ^ j), ih]
    refine ⟨f 1, funext fun x => ?_⟩
    obtain ⟨i, hi⟩ := hσ x
    change f 1 = f x
    rw [← hpow i 1, one_mul, hi]
  · rintro ⟨a, rfl⟩
    rfl

universe w in
/-- `(T_σ - 1)^(ℓᵏ) = 0` on `coindQuot H A` when `σ^(ℓᵏ) = 1` and `A` is killed by the prime `ℓ`
(`Module.End.sub_one_pow_prime_pow_apply`). -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.ContinuousCohomology.coindQuotTranslate_sub_id_pow_apply {k G : Type w}
    [CommRing k] [Group G] (H : Subgroup G) [H.Normal] (A : Rep k G) (σ : G ⧸ H) {ℓ n : ℕ}
    (hℓ : ℓ.Prime) (hσn : σ ^ (ℓ ^ n) = 1) (hℓA : ∀ a : A, ℓ • a = 0)
    (f : ContinuousCohomology.coindQuot H A) :
    ((ContinuousCohomology.coindQuotTranslate H A σ - 𝟙 _).hom.toLinearMap ^ (ℓ ^ n)) f = 0 := by
  set T := ContinuousCohomology.coindQuotTranslate H A σ
  have hTpow (j : ℕ) (f : ContinuousCohomology.coindQuot H A) (x : G ⧸ H) :
      ((T.hom.toLinearMap ^ j) f) x = f (x * σ ^ j) := by
    induction j generalizing f with
    | zero => rw [pow_zero, pow_zero, mul_one]; rfl
    | succ j ih =>
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, ← mul_assoc]
      rfl
  have hT1 : (T - 𝟙 _).hom.toLinearMap = T.hom.toLinearMap - 1 := rfl
  rw [hT1, Module.End.sub_one_pow_prime_pow_apply hℓ (fun f => funext fun x => hℓA (f x)),
    sub_eq_zero]
  exact funext fun x => by rw [hTpow, hσn, mul_one]

open ContinuousCohomology in
/-- **The Euler–Poincaré characteristic of a coinduced module along a cyclic `ℓ`-group**: for
`H ⊴ G_K` open with `G_K ⧸ H` cyclic of order `ℓᵏ` (`ℓ` prime, generated by `σ`), and `A` finite,
discrete, killed by `ℓ` and of order nonzero in `K`, `χ(Coind_H^{G_K} A) = χ(A)^(ℓᵏ)`. The
endomorphism `d = T_σ - 1` of `Coind_H^{G_K} A` has kernel the constant functions, `≅ A` (`σ`
generates `G_K ⧸ H`), and `d^(ℓᵏ) = T_σ^(ℓᵏ) - 1 = 0` (`A` is killed by `ℓ`), so
`LocalField.tateEulerChar_eq_pow_of_nilpotent` applies, with `#Coind_H^{G_K} A = #A^(ℓᵏ)`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_coindQuot_eq_pow (H : Subgroup G_K) [H.Normal] (hH : IsOpen (H : Set G_K))
    (σ : G_K ⧸ H) (hσ : ∀ x : G_K ⧸ H, ∃ i : ℕ, σ ^ i = x) {ℓ k : ℕ} (hℓ : ℓ.Prime)
    (hn : Nat.card (G_K ⧸ H) = ℓ ^ k) (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A)
    (hℓA : ∀ a : A, ℓ • a = 0) [NeZero (Nat.card A : K)] :
    tateEulerChar K (coindQuot H A) = tateEulerChar K A ^ (ℓ ^ k) := by
  have : Finite (G_K ⧸ H) := H.quotient_finite_of_isOpen hH
  have : Finite (coindQuot H A) := inferInstanceAs (Finite (G_K ⧸ H → A))
  have hcard : Nat.card (coindQuot H A) = Nat.card A ^ ℓ ^ k := by
    rw [← hn]
    exact Nat.card_fun
  have : NeZero (Nat.card (coindQuot H A) : K) := ⟨by
    rw [hcard, Nat.cast_pow]
    exact pow_ne_zero _ (NeZero.ne _)⟩
  have hσn : σ ^ (ℓ ^ k) = 1 := by rw [← hn]; exact pow_card_eq_one'
  exact tateEulerChar_eq_pow_of_nilpotent K (isDiscrete_coindQuot H hH hA)
    (coindQuotTranslate H A σ - 𝟙 _) (coindQuotConst H A)
    (fun a a' h => congrFun h (QuotientGroup.mk 1))
    (coindQuotTranslate_sub_id_eq_zero_iff H A σ hσ)
    (coindQuotTranslate_sub_id_pow_apply H A σ hℓ hσn hℓA) hcard

open IntermediateField in
/-- **`G_K` has cyclic quotients of every order**: for `n ≠ 0`, the fixing subgroup `H` of the
unramified extension `Kₙ` of degree `n` is open and normal, and `G_K ⧸ H ≅ Gal(Kₙ/K)` is cyclic
of order `n` (`LocalField.IsUnramified.isCyclic`), generated by some `σ`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem exists_isOpen_normal_isCyclic_quotient {n : ℕ} (hn : n ≠ 0) :
    ∃ W : OpenNormalSubgroup G_K, Nat.card (G_K ⧸ (W : Subgroup G_K)) = n ∧
      ∃ σ : G_K ⧸ (W : Subgroup G_K), ∀ x : G_K ⧸ (W : Subgroup G_K), ∃ i : ℕ, σ ^ i = x := by
  set E := unramifiedOfDegree K (SeparableClosure K) n
  obtain ⟨W, hW⟩ := SeparableClosure.exists_openNormalSubgroup_coe_eq K E
  refine ⟨W, ?_, ?_⟩
  · change (W : Subgroup G_K).index = n
    rw [hW, ← IntermediateField.finrank_eq_fixingSubgroup_index, finrank_unramifiedOfDegree K _ hn]
  · -- `G_K ⧸ W ≅ Gal(E/K)`, which is cyclic
    let := valuativeRelOfFinite K E
    let := ValuativeRel.topologicalSpace E
    have := isNonarchimedeanLocalField_of_finite K E
    have := valuativeExtension_valuativeRelOfFinite K E
    have hcyc : IsCyclic Gal(E/K) := (isUnramified_unramifiedOfDegree K _ hn).isCyclic
    have hker : (AlgEquiv.restrictNormalHom E : G_K →* Gal(E/K)).ker = W := by
      rw [IntermediateField.restrictNormalHom_ker E, hW]
    let e : G_K ⧸ (W : Subgroup G_K) ≃* Gal(E/K) :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ (AlgEquiv.restrictNormalHom_surjective _))
    have : IsCyclic (G_K ⧸ (W : Subgroup G_K)) :=
      isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
    have : Finite (G_K ⧸ (W : Subgroup G_K)) :=
      (W : Subgroup G_K).quotient_finite_of_isOpen W.isOpen
    obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G_K ⧸ (W : Subgroup G_K))
    exact ⟨σ, fun x => Submonoid.mem_powers_iff _ _ |>.1
      ((isOfFinOrder_of_finite σ).mem_powers_iff_mem_zpowers.2 (hσ x))⟩

open ContinuousCohomology SeparableClosure IntermediateField in
/-- **Shapiro's lemma and transport for `G_K`**: for `H ≤ G_K` open with fixed field `K'` (a local
field, with `G_{K'} ≅ H`, `SeparableClosure.absGalContinuousMulEquiv`) and `A` finite and
discrete, the Tate groups of `Coind_H^{G_K} A` over `G_K` have the orders of those of `A` over
`G_{K'}`: in degrees `≥ 0` the Tate groups of finite discrete modules have the orders of the
continuous cohomology groups (`LocalField.natCard_tateProfinite_eq_natCard_forgottenContCohomology`,
over `K` and over `K'`), Shapiro's lemma
(`ContinuousCohomology.nonempty_iso_forgottenContCohomology_coindQuot`) passes from `G_K` to `H`,
and continuous cohomology is invariant under `G_{K'} ≅ H`
(`ContinuousCohomology.natCard_forgottenContCohomology_res_continuousMulEquiv`). -/
-- blueprint: thm:local-euler-poincare-tame
theorem natCard_tateProfinite_coindQuot (H : Subgroup G_K) (hH : IsOpen (H : Set G_K))
    (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A) (i : ℕ) :
    Nat.card (tateProfinite (coindQuot H A) i) =
      Nat.card (tateProfinite (Rep.res (absGalContinuousMulEquiv H
        (H.isClosed_of_isOpen hH)).toMulEquiv.toMonoidHom (Rep.res H.subtype A)) i) := by
  have hHc := H.isClosed_of_isOpen hH
  have : CompactSpace H := isCompact_iff_compactSpace.mp hHc.isCompact
  have : Finite (G_K ⧸ H) := H.quotient_finite_of_isOpen hH
  have : FiniteDimensional K (fixedField H) := finiteDimensional_fixedField K ⟨H, hH⟩
  let := valuativeRelOfFinite K (IntermediateType (fixedField H))
  let := ValuativeRel.topologicalSpace (IntermediateType (fixedField H))
  have := isNonarchimedeanLocalField_of_finite K (IntermediateType (fixedField H))
  set φ := absGalContinuousMulEquiv H hHc
  have : Finite (coindQuot H A) := inferInstanceAs (Finite (G_K ⧸ H → A))
  have hdX : IsDiscrete (coindQuot H A) := isDiscrete_coindQuot H hH hA
  have hdR : IsDiscrete (Rep.res H.subtype A) := isDiscrete_res A H hA
  have hdB := isDiscrete_res_continuousMulEquiv φ hdR
  have : Finite (Rep.res φ.toMulEquiv.toMonoidHom (Rep.res H.subtype A)) := ‹Finite A›
  obtain ⟨e⟩ := nonempty_iso_forgottenContCohomology_coindQuot H hH i A hA
  rw [natCard_tateProfinite_eq_natCard_forgottenContCohomology K _ hdX i,
    Nat.card_congr e.toLinearEquiv.toEquiv,
    natCard_tateProfinite_eq_natCard_forgottenContCohomology (IntermediateType (fixedField H)) _
      hdB i,
    natCard_forgottenContCohomology_res_continuousMulEquiv φ _ hdR i]

open ContinuousCohomology SeparableClosure IntermediateField in
/-- **The Euler–Poincaré characteristic of a coinduced module** is that of the module over the
fixed field of the subgroup (`LocalField.natCard_tateProfinite_coindQuot`). -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_coindQuot (H : Subgroup G_K) (hH : IsOpen (H : Set G_K)) (A : Rep ℤ G_K)
    [Finite A] (hA : IsDiscrete A) :
    tateEulerChar K (coindQuot H A) = tateEulerChar (IntermediateType (fixedField H))
      (Rep.res (absGalContinuousMulEquiv H (H.isClosed_of_isOpen hH)).toMulEquiv.toMonoidHom
        (Rep.res H.subtype A)) := by
  have h0 := natCard_tateProfinite_coindQuot K H hH A hA 0
  have h1 := natCard_tateProfinite_coindQuot K H hH A hA 1
  have h2 := natCard_tateProfinite_coindQuot K H hH A hA 2
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  rw [tateEulerChar, tateEulerChar, h0, h1, h2]

open ContinuousCohomology in
/-- The Euler–Poincaré characteristic of a finite discrete module of order nonzero in `K` is at
least `1 / #Ĥ¹(G_K, A)`, its Tate groups being finite
(`LocalField.finite_tateProfinite_of_finite`). -/
-- blueprint: thm:local-euler-poincare-tame
theorem one_div_le_tateEulerChar (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A)
    [NeZero (Nat.card A : K)] :
    (1 : ℚ) / Nat.card (tateProfinite A 1) ≤ tateEulerChar K A := by
  have h (i : ℤ) : 0 < Nat.card (tateProfinite A i) := by
    have := finite_tateProfinite_of_finite K A hA i
    exact Nat.card_pos
  rw [tateEulerChar]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (h 0).ne' (h 2).ne')

open ContinuousCohomology in
/-- The Euler–Poincaré characteristic of a finite discrete module of order nonzero in `K` is
positive. -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_pos (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A)
    [NeZero (Nat.card A : K)] : 0 < tateEulerChar K A :=
  lt_of_lt_of_le (by
    have := finite_tateProfinite_of_finite K A hA 1
    exact div_pos one_pos (Nat.cast_pos.2 Nat.card_pos)) (one_div_le_tateEulerChar K A hA)

open ContinuousCohomology SeparableClosure IntermediateField in
/-- **The lower bound of the tame case**: for `A` a finite discrete `G_K`-module killed by a prime
`ℓ` different from the residue characteristic, `χ(G_K, A) ≥ 1`.

For `k ≥ 0` let `H ⊴ G_K` be the fixing subgroup of the unramified extension `K'` of degree `ℓᵏ`,
with `G_K ⧸ H` cyclic. Then `χ(A)^(ℓᵏ) = χ(Coind_H^{G_K} A)`
(`LocalField.tateEulerChar_coindQuot_eq_pow`) `≥ 1 / #Ĥ¹(G_K, Coind_H^{G_K} A)`, and
`#Ĥ¹(G_K, Coind_H^{G_K} A) = #Ĥ¹(G_{K'}, A)` (`LocalField.natCard_tateProfinite_coindQuot`) is at
most a constant `C` depending only on `#A` (`LocalField.natCard_tateProfinite_one_le_of_tame`).
As `χ(A) > 0`, `χ(A)^(ℓᵏ) ≥ 1 / C` for every `k` forces `χ(A) ≥ 1`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem one_le_tateEulerChar_of_prime (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h : (ℓ : 𝓀[K]) ≠ 0) (hℓA : ∀ a : A, ℓ • a = 0) : 1 ≤ tateEulerChar K A := by
  have hA𝓀 : (Nat.card A : 𝓀[K]) ≠ 0 := natCast_natCard_ne_zero_of_nsmul_eq_zero h hℓA
  have hu := isUnit_natCast_integer_of_ne_zero K hA𝓀
  have : NeZero (Nat.card A : K) := ⟨fun h0 => hu.ne_zero (Subtype.ext (by simpa using h0))⟩
  set C : ℕ := Nat.card A ^ Nat.card A ^ Nat.card A * Nat.card A ^ (Nat.card A * Nat.card A)
  have hCpos : 0 < C := Nat.mul_pos (pow_pos Nat.card_pos _) (pow_pos Nat.card_pos _)
  -- `χ(A)^(ℓᵏ) ≥ 1 / C` for every `k`
  have key (k : ℕ) : (1 : ℚ) / C ≤ tateEulerChar K A ^ (ℓ ^ k) := by
    obtain ⟨W, hWcard, σ, hσ⟩ :=
      exists_isOpen_normal_isCyclic_quotient K (pow_ne_zero k hℓ.ne_zero)
    have hWc := (W : Subgroup G_K).isClosed_of_isOpen W.isOpen
    rw [← tateEulerChar_coindQuot_eq_pow K W W.isOpen σ hσ hℓ hWcard A hA hℓA]
    have : Finite (G_K ⧸ (W : Subgroup G_K)) :=
      (W : Subgroup G_K).quotient_finite_of_isOpen W.isOpen
    have : Finite (coindQuot (W : Subgroup G_K) A) :=
      inferInstanceAs (Finite (G_K ⧸ (W : Subgroup G_K) → A))
    have : NeZero (Nat.card (coindQuot (W : Subgroup G_K) A) : K) := ⟨by
      rw [show Nat.card (coindQuot (W : Subgroup G_K) A) = Nat.card A ^ Nat.card (G_K ⧸
        (W : Subgroup G_K)) from Nat.card_fun, Nat.cast_pow]
      exact pow_ne_zero _ (NeZero.ne _)⟩
    refine le_trans ?_ (one_div_le_tateEulerChar K _ (isDiscrete_coindQuot _ W.isOpen hA))
    -- `#Ĥ¹(G_K, Coind A) = #Ĥ¹(G_{K'}, A) ≤ C`
    have h1 := natCard_tateProfinite_coindQuot K W W.isOpen A hA 1
    simp only [Nat.cast_one] at h1
    rw [h1]
    have : FiniteDimensional K (fixedField (W : Subgroup G_K)) :=
      finiteDimensional_fixedField K W.toOpenSubgroup
    let := valuativeRelOfFinite K (IntermediateType (fixedField (W : Subgroup G_K)))
    let := ValuativeRel.topologicalSpace (IntermediateType (fixedField (W : Subgroup G_K)))
    have := isNonarchimedeanLocalField_of_finite K
      (IntermediateType (fixedField (W : Subgroup G_K)))
    have := valuativeExtension_valuativeRelOfFinite K
      (IntermediateType (fixedField (W : Subgroup G_K)))
    have : Finite (Rep.res (absGalContinuousMulEquiv (W : Subgroup G_K) hWc).toMulEquiv.toMonoidHom
        (Rep.res (W : Subgroup G_K).subtype A)) := ‹Finite A›
    have hB : IsDiscrete (Rep.res (absGalContinuousMulEquiv (W : Subgroup G_K)
        hWc).toMulEquiv.toMonoidHom (Rep.res (W : Subgroup G_K).subtype A)) :=
      isDiscrete_res_continuousMulEquiv _ (isDiscrete_res A _ hA)
    have hbound := natCard_tateProfinite_one_le_of_tame _ _ hB
      (natCast_ne_zero_residueField_of_valuativeExtension K _ hA𝓀)
    have hpos : 0 < Nat.card (tateProfinite (Rep.res (absGalContinuousMulEquiv
        (W : Subgroup G_K) hWc).toMulEquiv.toMonoidHom
          (Rep.res (W : Subgroup G_K).subtype A)) 1) := by
      have : NeZero (Nat.card (Rep.res (absGalContinuousMulEquiv (W : Subgroup G_K)
          hWc).toMulEquiv.toMonoidHom (Rep.res (W : Subgroup G_K).subtype A)) :
          IntermediateType (fixedField (W : Subgroup G_K))) := ⟨by
        rw [← map_natCast (algebraMap K (IntermediateType (fixedField (W : Subgroup G_K))))]
        exact (map_ne_zero _).2 (NeZero.ne (Nat.card A : K))⟩
      have := finite_tateProfinite_of_finite _ _ hB 1
      exact Nat.card_pos
    exact one_div_le_one_div_of_le (Nat.cast_pos.2 hpos) (by exact_mod_cast hbound)
  -- conclusion
  by_contra hlt
  rw [not_le] at hlt
  have hχ := tateEulerChar_pos K A hA
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (Nat.cast_pos.2 hCpos)) hlt
  have hle : tateEulerChar K A ^ (ℓ ^ k) ≤ tateEulerChar K A ^ k :=
    pow_le_pow_of_le_one hχ.le hlt.le (Nat.lt_pow_self hℓ.one_lt).le
  exact absurd (key k) (not_le.2 (hle.trans_lt hk))

/-- The image of an injective morphism is stable under the action. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.range_le_comap {k G : Type*} [CommRing k] [Monoid G] {A B : Rep k G}
    (f : A ⟶ B) (g : G) :
    LinearMap.range f.hom.toLinearMap ≤ (LinearMap.range f.hom.toLinearMap).comap (B.ρ g) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨A.ρ g a, Rep.hom_comm_apply f g a⟩

/-- The quotient of a representation by the image of a morphism. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable abbrev _root_.Rep.rangeQuotient {k G : Type*} [CommRing k] [Monoid G] {A B : Rep k G}
    (f : A ⟶ B) : Rep k G :=
  Rep.quotient B (LinearMap.range f.hom.toLinearMap) (Rep.range_le_comap f)

/-- **The cokernel sequence of an injective morphism** `0 → A → B → B / A → 0` is short exact. -/
-- blueprint: thm:local-euler-poincare-tame
theorem _root_.Rep.mkQ_range_shortExact {k G : Type*} [CommRing k] [Monoid G] {A B : Rep k G}
    (f : A ⟶ B) (hf : Function.Injective f.hom) :
    (ShortComplex.mk f (Rep.mkQ B (LinearMap.range f.hom.toLinearMap) (Rep.range_le_comap f))
      (by apply Rep.hom_ext; ext a; exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩)).ShortExact
    := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply Functor.reflects_exact_of_faithful (forget₂ (Rep k G) (ModuleCat k))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro b
    exact (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl
  · rw [Rep.mono_iff_injective]
    exact hf
  · rw [Rep.epi_iff_surjective]
    exact Submodule.mkQ_surjective _

open ContinuousCohomology SeparableClosure in
/-- **`χ ≤ 1` for the modules of exponent `ℓ` with trivial action**, when `G_K` fixes the `ℓ`-th
roots of unity (`ℓ ≠ p` prime): by induction on `#B`, a nonzero such `B` maps onto `μ_ℓ` (a
character `B → μ_ℓ` not vanishing at some `b ≠ 0`,
`SeparableClosure.exists_linearMap_rootsOfUnityRep_apply_ne_zero`; `μ_ℓ` has prime order and
trivial action), with a smaller kernel of the same kind, and
`χ(μ_ℓ) ≤ 1` (`LocalField.natCard_tateProfinite_rootsOfUnityRep_mul_le`). -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_le_one_of_trivial {ℓ : ℕ} (hℓ : ℓ.Prime) (h : (ℓ : 𝓀[K]) ≠ 0)
    (hμ : ∀ σ : G_K, ∀ ζ : SeparableClosure K, ζ ^ ℓ = 1 → σ ζ = ζ) :
    ∀ (B : Rep ℤ G_K) [Finite B], (∀ (g : G_K) (b : B), B.ρ g b = b) → (∀ b : B, ℓ • b = 0) →
      tateEulerChar K B ≤ 1 := by
  have hu := isUnit_natCast_integer_of_ne_zero K h
  have hℓK : (ℓ : K) ≠ 0 := fun h0 => hu.ne_zero (Subtype.ext (by simpa using h0))
  have : NeZero (ℓ : K) := ⟨hℓK⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Finite (rootsOfUnityRep K ℓ) := finite_rootsOfUnityRep K ℓ
  have hcardμ := natCard_rootsOfUnityRep K ℓ
  have htrivμ (g : G_K) (z : rootsOfUnityRep K ℓ) : (rootsOfUnityRep K ℓ).ρ g z = z :=
    rootsOfUnityRep_ρ_apply_of_forall K (hμ g) z
  have : NeZero (Nat.card (rootsOfUnityRep K ℓ) : K) := by rw [hcardμ]; infer_instance
  -- `χ(μ_ℓ) ≤ 1`
  have hμle : tateEulerChar K (rootsOfUnityRep K ℓ) ≤ 1 := by
    have := finite_tateProfinite_of_finite K _ (isDiscrete_rootsOfUnityRep K ℓ) 1
    rw [tateEulerChar]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast natCard_tateProfinite_rootsOfUnityRep_mul_le K hℓ h
  intro B _ htriv hℓB
  suffices key : ∀ N (B : Rep ℤ G_K) [Finite B], (∀ (g : G_K) (b : B), B.ρ g b = b) →
      (∀ b : B, ℓ • b = 0) → Nat.card B = N → tateEulerChar K B ≤ 1 from key _ B htriv hℓB rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro B _ htriv hℓB hN
    by_cases hsub : Subsingleton B
    · rw [tateEulerChar_of_subsingleton]
    have : Nontrivial B := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨b, hb⟩ := exists_ne (0 : B)
    have hB0 : (Nat.card B : K) ≠ 0 := natCast_natCard_ne_zero_of_nsmul_eq_zero hℓK hℓB
    have : NeZero (Nat.card B : K) := ⟨hB0⟩
    have hdB : IsDiscrete B := isDiscrete_of_forall_ρ_apply_eq B htriv
    -- a character `B → μ_ℓ` not vanishing at `b` is onto
    obtain ⟨χ, hχ⟩ := exists_linearMap_rootsOfUnityRep_apply_ne_zero K hℓB hb
    let f : B ⟶ rootsOfUnityRep K ℓ := ConcreteCategory.ofHom (C := Rep ℤ G_K) ⟨χ, fun g =>
      LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, htriv, htrivμ]⟩
    have hf : Function.Surjective f.hom := fun z => by
      obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1
        (mem_zmultiples_of_prime_card hcardμ (g' := z) hχ)
      exact ⟨i • b, by rw [← hi]; exact map_zsmul χ i b⟩
    have hdec := tateEulerChar_eq_mul_of_surjective K hdB f hf
    -- the kernel is smaller, with trivial action and exponent `ℓ`
    have hcardK : Nat.card B = Nat.card (Rep.kerSubrep f) * ℓ := by
      have h₀ : Nat.card B = Nat.card (Rep.kerSubrep f) * Nat.card (rootsOfUnityRep K ℓ) :=
        Rep.natCard_X₂_eq_mul_of_shortExact (Rep.kerSubrep_shortExact f hf)
      rw [hcardμ] at h₀
      exact h₀
    have : Finite (Rep.kerSubrep f) := inferInstanceAs (Finite (LinearMap.ker f.hom.toLinearMap))
    have hK := ih (Nat.card (Rep.kerSubrep f)) (by
        rw [← hN, hcardK]
        exact lt_mul_of_one_lt_right Nat.card_pos hℓ.one_lt) (Rep.kerSubrep f)
      (fun g x => Subtype.ext (htriv g x.val))
      (fun x => Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact hℓB x.val)) rfl
    have : NeZero (Nat.card (Rep.kerSubrep f) : K) :=
      ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero hℓK fun x =>
        Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact hℓB x.val)⟩
    have hKpos := tateEulerChar_pos K _ (isDiscrete_subrepresentation _ (Rep.ker_le_comap f) hdB)
    rw [hdec]
    calc tateEulerChar K (Rep.kerSubrep f) * tateEulerChar K (rootsOfUnityRep K ℓ)
        ≤ 1 * 1 := mul_le_mul hK hμle (tateEulerChar_pos K _
          (isDiscrete_rootsOfUnityRep K ℓ)).le zero_le_one
      _ = 1 := one_mul 1

open ContinuousCohomology SeparableClosure IntermediateField in
/-- **The upper bound of the tame case**: for `A` a finite discrete `G_K`-module killed by a prime
`ℓ` different from the residue characteristic, `χ(G_K, A) ≤ 1`.

Let `U ≤ G_K` be an open subgroup acting trivially on `A` and fixing the `ℓ`-th roots of unity,
with fixed field `K'`. In `0 → A → Coind_U^{G_K} A → Q → 0` (constant functions), `χ(Q) ≥ 1`
(`LocalField.one_le_tateEulerChar_of_prime`), and `χ(Coind_U^{G_K} A) = χ(G_{K'}, A)`
(`LocalField.tateEulerChar_coindQuot`) `≤ 1` (`LocalField.tateEulerChar_le_one_of_trivial`, `A`
having trivial action over `K'`, which contains the `ℓ`-th roots of unity). -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_le_one_of_prime (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h : (ℓ : 𝓀[K]) ≠ 0) (hℓA : ∀ a : A, ℓ • a = 0) : tateEulerChar K A ≤ 1 := by
  have hA𝓀 : (Nat.card A : 𝓀[K]) ≠ 0 := natCast_natCard_ne_zero_of_nsmul_eq_zero h hℓA
  have hu := isUnit_natCast_integer_of_ne_zero K hA𝓀
  have : NeZero (Nat.card A : K) := ⟨fun h0 => hu.ne_zero (Subtype.ext (by simpa using h0))⟩
  -- `U`: an open subgroup acting trivially on `A` and fixing the `ℓ`-th roots of unity
  obtain ⟨U₁, hU₁⟩ := exists_openNormal_fixed A hA
  let S : Finset (SeparableClosure K) := Polynomial.nthRootsFinset ℓ (1 : SeparableClosure K)
  let U₀ : Subgroup G_K := ⨅ ζ ∈ S, MulAction.stabilizer G_K ζ
  have hU₀ : IsOpen (U₀ : Set G_K) := by
    simp only [U₀, Subgroup.coe_iInf]
    exact S.finite_toSet.isOpen_biInter fun ζ _ => stabilizer_isOpen_of_isIntegral ζ
  let U : Subgroup G_K := (U₁ : Subgroup G_K) ⊓ U₀
  have hU : IsOpen (U : Set G_K) := U₁.isOpen.inter hU₀
  have hUc := U.isClosed_of_isOpen hU
  have : Finite (G_K ⧸ U) := U.quotient_finite_of_isOpen hU
  -- `0 → A → Coind_U A → Q → 0`
  have hι : Function.Injective (coindQuotConst U A).hom := fun a a' h =>
    congrFun h (QuotientGroup.mk 1)
  have hS := Rep.mkQ_range_shortExact (coindQuotConst U A) hι
  have : Finite (coindQuot U A) := inferInstanceAs (Finite (G_K ⧸ U → A))
  have hdX : IsDiscrete (coindQuot U A) := isDiscrete_coindQuot U hU hA
  have : NeZero (Nat.card (coindQuot U A) : K) := ⟨by
    rw [show Nat.card (coindQuot U A) = Nat.card A ^ Nat.card (G_K ⧸ U) from Nat.card_fun,
      Nat.cast_pow]
    exact pow_ne_zero _ (NeZero.ne _)⟩
  have hmul := tateEulerChar_mul K _ hS hdX
  -- `χ(Q) ≥ 1`
  have hπ := (Rep.epi_iff_surjective _).1 hS.epi_g
  have hQ : 1 ≤ tateEulerChar K (Rep.rangeQuotient (coindQuotConst U A)) := by
    have : Finite (Rep.rangeQuotient (coindQuotConst U A)) := Finite.of_surjective _ hπ
    refine one_le_tateEulerChar_of_prime K _ (isDiscrete_of_surjective _ hπ hdX) hℓ h
      fun q => ?_
    obtain ⟨f, rfl⟩ := hπ q
    rw [← map_nsmul, show ℓ • f = 0 from funext fun x => hℓA (f x), map_zero]
  -- `χ(Coind_U A) ≤ 1`
  have hX : tateEulerChar K (coindQuot U A) ≤ 1 := by
    rw [tateEulerChar_coindQuot K U hU A hA]
    have : FiniteDimensional K (fixedField U) := finiteDimensional_fixedField K ⟨U, hU⟩
    let := valuativeRelOfFinite K (IntermediateType (fixedField U))
    let := ValuativeRel.topologicalSpace (IntermediateType (fixedField U))
    have := isNonarchimedeanLocalField_of_finite K (IntermediateType (fixedField U))
    have := valuativeExtension_valuativeRelOfFinite K (IntermediateType (fixedField U))
    have : Finite (Rep.res (absGalContinuousMulEquiv U hUc).toMulEquiv.toMonoidHom
        (Rep.res U.subtype A)) := ‹Finite A›
    refine tateEulerChar_le_one_of_trivial _ hℓ
      (natCast_ne_zero_residueField_of_valuativeExtension K _ h) (fun τ ζ hζ => ?_) _
      (fun g b => hU₁ b ⟨_, ((absGalContinuousMulEquiv U hUc) g).property.1⟩) hℓA
    set e := IsSepClosure.equiv (IntermediateType (fixedField U))
      (SeparableClosure (IntermediateType (fixedField U))) (SeparableClosure K)
    apply e.injective
    have hσ : ((absGalContinuousMulEquiv U hUc) τ : G_K) ∈ U₀ :=
      ((absGalContinuousMulEquiv U hUc) τ).property.2
    have hζS : e ζ ∈ S := (Polynomial.mem_nthRootsFinset hℓ.pos 1).2 (by
      rw [← map_pow, hζ, map_one])
    have h' := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hσ (e ζ)) hζS
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, coe_absGalContinuousMulEquiv_apply,
      e.symm_apply_apply] at h'
    exact h'
  -- conclusion: `χ(A) ≤ χ(A) χ(Q) = χ(Coind_U A) ≤ 1`
  calc tateEulerChar K A ≤ tateEulerChar K A * tateEulerChar K
        (Rep.rangeQuotient (coindQuotConst U A)) :=
        le_mul_of_one_le_right (tateEulerChar_pos K A hA).le hQ
    _ = tateEulerChar K (coindQuot U A) := hmul.symm
    _ ≤ 1 := hX

/-- **The local Euler–Poincaré characteristic for a module killed by a prime `ℓ ≠ p`**:
`χ(G_K, A) = 1` (`LocalField.tateEulerChar_le_one_of_prime`,
`LocalField.one_le_tateEulerChar_of_prime`). -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_eq_one_of_prime (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) {ℓ : ℕ} (hℓ : ℓ.Prime) (h : (ℓ : 𝓀[K]) ≠ 0)
    (hℓA : ∀ a : A, ℓ • a = 0) : tateEulerChar K A = 1 :=
  le_antisymm (tateEulerChar_le_one_of_prime K A hA hℓ h hℓA)
    (one_le_tateEulerChar_of_prime K A hA hℓ h hℓA)

open ContinuousCohomology in
/-- **The local Euler–Poincaré characteristic, tame case**: for `A` a finite discrete
`G_K`-module whose order is prime to the residue characteristic (nonzero in `𝓀[K]`),
`χ(G_K, A) = 1`.

By strong induction on `#A`: for a prime `ℓ ∣ #A` (so `ℓ ≠ p`), `0 → ℓA → A → A/ℓA → 0` has
`ℓA` smaller (Cauchy) and `A/ℓA` killed by `ℓ`, where `χ = 1`
(`LocalField.tateEulerChar_eq_one_of_prime`); conclude by multiplicativity
(`LocalField.tateEulerChar_mul`). -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_eq_one (A : Rep ℤ G_K) [Finite A] (hA : ContinuousCohomology.IsDiscrete A)
    [NeZero (Nat.card A : 𝓀[K])] : tateEulerChar K A = 1 := by
  suffices key : ∀ N (A : Rep ℤ G_K) [Finite A], IsDiscrete A → (Nat.card A : 𝓀[K]) ≠ 0 →
      Nat.card A = N → tateEulerChar K A = 1 from key _ A hA (NeZero.ne _) rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A _ hA hA𝓀 hN
    by_cases h1 : Nat.card A = 1
    · have : Subsingleton A := (Nat.card_eq_one_iff_unique.1 h1).1
      exact tateEulerChar_of_subsingleton K A
    obtain ⟨ℓ, hℓ, hℓA⟩ := Nat.exists_prime_and_dvd h1
    have hℓ𝓀 : (ℓ : 𝓀[K]) ≠ 0 := fun h0 => hA𝓀 (by
      obtain ⟨c, hc⟩ := hℓA
      rw [hc, Nat.cast_mul, h0, zero_mul])
    have hu := isUnit_natCast_integer_of_ne_zero K hA𝓀
    have : NeZero (Nat.card A : K) := ⟨fun h0 => hu.ne_zero (Subtype.ext (by simpa using h0))⟩
    -- `0 → ℓA → A → A/ℓA → 0`
    let W : Submodule ℤ A := LinearMap.range (ℓ • LinearMap.id)
    have hle : ∀ g, W ≤ W.comap (A.ρ g) := by
      rintro g _ ⟨a, rfl⟩
      exact ⟨A.ρ g a, by simp⟩
    have hS := TateCohomology.subrep_quotient_shortExact A W hle
    have : Finite (Rep.subrepresentation A W hle) := inferInstanceAs (Finite W)
    have : Finite (Rep.quotient A W hle) := Finite.of_surjective W.mkQ W.mkQ_surjective
    rw [tateEulerChar_mul K _ hS hA]
    -- `A/ℓA` is killed by `ℓ`
    have hQ : tateEulerChar K (Rep.quotient A W hle) = 1 := by
      refine tateEulerChar_eq_one_of_prime K _ (isDiscrete_quotient W hle hA) hℓ hℓ𝓀 fun b => ?_
      obtain ⟨a, rfl⟩ := W.mkQ_surjective b
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨a, by simp⟩
    -- `ℓA` is smaller: `ℓ • ·` is not injective by Cauchy, hence not onto
    have hW : tateEulerChar K (Rep.subrepresentation A W hle) = 1 := by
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
      refine ih _ (hN ▸ Finite.card_subtype_lt hx) _ (isDiscrete_subrepresentation W hle hA)
        (natCast_natCard_ne_zero_of_nsmul_eq_zero hA𝓀 fun w => Subtype.ext ?_) rfl
      rw [Submodule.coe_smul_of_tower]
      exact card_nsmul_eq_zero'
    rw [hW, hQ, one_mul]

/-- **The local Euler–Poincaré characteristic, wild case**: for `A` a finite discrete
`G_K`-module whose order is a power of the residue characteristic `p` and nonzero in `K` (so `K`
has characteristic `0`, unless `A = 0`), `χ(G_K, A) = ‖#A‖_K`. For `A = ℤ/p` this is
`‖p‖_K = p^(-[K : ℚ_p])`. -/
-- blueprint: thm:local-euler-poincare-wild
theorem localEulerPoincare_of_natCard_eq_pow (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) [NeZero (Nat.card A : K)] {n : ℕ}
    (hn : Nat.card A = ringChar 𝓀[K] ^ n) : tateEulerChar K A = moduleNorm K A :=
  sorry

/-- **Tate's local Euler–Poincaré characteristic formula** (Neukirch–Schmidt–Wingberg VII 7.3.1):
for `K` a nonarchimedean local field and `A` a finite discrete `G_K`-module whose order is nonzero
in `K`, `χ(G_K, A) = #Ĥ⁰(G_K, A) · #Ĥ²(G_K, A) / #Ĥ¹(G_K, A) = ‖#A‖_K`. Write `A` as the direct
sum of its `p`-primary part and its prime-to-`p` part, `p` the residue characteristic; both sides
are multiplicative (`LocalField.tateEulerChar_mul`, `LocalField.moduleNorm_mul`), the prime-to-`p`
part is the tame case (`LocalField.tateEulerChar_eq_one`, `LocalField.moduleNorm_eq_one`) and the
`p`-primary part the wild case (`LocalField.localEulerPoincare_of_natCard_eq_pow`). -/
-- blueprint: thm:local-euler-poincare
theorem localEulerPoincare (A : Rep ℤ G_K) [Finite A] (hA : ContinuousCohomology.IsDiscrete A)
    [NeZero (Nat.card A : K)] : tateEulerChar K A = moduleNorm K A := by
  -- `p` the residue characteristic, `#A = pᵉ · m` with `p ∤ m`
  have hp : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  set m := ordCompl[ringChar 𝓀[K]] (Nat.card A) with hm
  have hpm : ¬ ringChar 𝓀[K] ∣ m :=
    (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_ordCompl hp Nat.card_pos.ne')
  -- `W = mA` is the `p`-primary part of `A`, killed by `pᵉ`; `A / W` is killed by `m`
  let W : Submodule ℤ A := LinearMap.range (m • LinearMap.id)
  have hle : ∀ g, W ≤ W.comap (A.ρ g) := by
    rintro g _ ⟨a, rfl⟩
    exact ⟨A.ρ g a, by simp⟩
  have hS := TateCohomology.subrep_quotient_shortExact A W hle
  have : Finite (Rep.subrepresentation A W hle) := inferInstanceAs (Finite W)
  have : Finite (Rep.quotient A W hle) := Finite.of_surjective W.mkQ W.mkQ_surjective
  have hW : ∀ w : Rep.subrepresentation A W hle,
      ordProj[ringChar 𝓀[K]] (Nat.card A) • w = 0 := by
    rintro ⟨_, a, rfl⟩
    refine Subtype.ext ?_
    change ordProj[ringChar 𝓀[K]] (Nat.card A) • (m • a) = 0
    rw [smul_smul, hm, Nat.ordProj_mul_ordCompl_eq_self, card_nsmul_eq_zero']
  have hQ : ∀ b : Rep.quotient A W hle, m • b = 0 := by
    intro b
    obtain ⟨a, rfl⟩ := W.mkQ_surjective b
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨a, by simp⟩
  have : NeZero (Nat.card (Rep.subrepresentation A W hle) : K) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne (Nat.card A : K)) fun w =>
      Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact card_nsmul_eq_zero')⟩
  have : NeZero (Nat.card (Rep.quotient A W hle) : 𝓀[K]) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (by rwa [ne_eq, CharP.cast_eq_zero_iff 𝓀[K]
      (ringChar 𝓀[K])]) hQ⟩
  -- the order of `W` is a power of `p`: a prime dividing it is the order of an element killed
  -- by `pᵉ` (Cauchy)
  have hcard : Nat.card (Rep.subrepresentation A W hle) = ringChar 𝓀[K] ^
      (Nat.card (Rep.subrepresentation A W hle)).primeFactorsList.length := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hqW => ?_
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨w, hw⟩ := exists_prime_addOrderOf_dvd_card' q hqW
    have hdvd : q ∣ ringChar 𝓀[K] ^ (Nat.card A).factorization (ringChar 𝓀[K]) :=
      hw ▸ addOrderOf_dvd_of_nsmul_eq_zero (hW w)
    exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hdvd)
  -- both sides are multiplicative; the `p`-primary part is the wild case, the quotient the tame
  rw [tateEulerChar_mul K _ hS hA, moduleNorm_mul K _ hS,
    localEulerPoincare_of_natCard_eq_pow K _
      (ContinuousCohomology.isDiscrete_subrepresentation W hle hA) hcard,
    tateEulerChar_eq_one K _ (ContinuousCohomology.isDiscrete_quotient W hle hA),
    moduleNorm_eq_one K (Rep.quotient A W hle)]

end LocalField
