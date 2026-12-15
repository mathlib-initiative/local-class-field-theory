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

This file is the Stage 5 scaffold of blueprint chapter `chap:poitou-tate`: the statements are in
place, and the nodes `def:module-norm` and `thm:tate-euler-char-mul` (the multiplicativity of the
Euler–Poincaré characteristic) are proved; `LocalField.localEulerPoincare` is assembled from the
tame and wild cases, whose proofs are open (the `sorry`s of this file are the blueprint-anchored
frontier of the nodes named below).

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

/-- **The local Euler–Poincaré characteristic, tame case**: for `A` a finite discrete
`G_K`-module whose order is prime to the residue characteristic (nonzero in `𝓀[K]`),
`χ(G_K, A) = 1`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem tateEulerChar_eq_one (A : Rep ℤ G_K) [Finite A] (hA : ContinuousCohomology.IsDiscrete A)
    [NeZero (Nat.card A : 𝓀[K])] : tateEulerChar K A = 1 :=
  sorry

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
