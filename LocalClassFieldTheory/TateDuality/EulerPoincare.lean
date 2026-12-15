/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Basic
public import LocalClassFieldTheory.Foundations.Layers
public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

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
place, and the node `def:module-norm` is proved; the proofs of the other nodes are open (the
`sorry`s of this file are the blueprint-anchored frontier of the nodes named below).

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

The local-field instance arguments of `LocalField.moduleNorm` are binders of the definition
itself, which needs them (through `LocalField.addVal` and the residue field); the theorems take
them as section variables. `LocalField.tateEulerChar` needs only the field `K`.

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
`X₁` is the kernel of `X₂ → X₃` and `X₃` its image. With the convention `Nat.card X = 0` for `X`
infinite, no finiteness hypothesis is needed. -/
-- blueprint: def:module-norm
theorem _root_.Rep.natCard_X₂_eq_mul_of_shortExact {k G : Type*} [Ring k] [Monoid G]
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    Nat.card S.X₂ = Nat.card S.X₁ * Nat.card S.X₃ := by
  have hf : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  have hg : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  have hfg : LinearMap.range S.f.hom.toLinearMap = LinearMap.ker S.g.hom.toLinearMap :=
    (hS.exact.map (forget₂ (Rep k G) (ModuleCat k))).moduleCat_range_eq_ker
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker S.g.hom.toLinearMap),
    Nat.card_congr (LinearMap.quotKerEquivOfSurjective _ hg).toEquiv, ← hfg,
    Nat.card_congr (LinearEquiv.ofInjective _ hf).toEquiv.symm]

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

/-- **The Euler–Poincaré characteristic is multiplicative in short exact sequences**: for
`0 → X₁ → X₂ → X₃ → 0` short exact with `X₂` finite, discrete and of order nonzero in `K` (so are
`X₁` and `X₃`), `χ(G_K, X₂) = χ(G_K, X₁) · χ(G_K, X₃)`. The long exact Tate sequence
`0 → Ĥ⁰(X₁) → Ĥ⁰(X₂) → Ĥ⁰(X₃) → Ĥ¹(X₁) → ⋯ → Ĥ²(X₃) → 0` is an exact sequence of finite groups
(the Tate groups vanish in degrees `< 0` and `≥ 3`), so the alternating product of the orders of
its terms is `1`. -/
-- blueprint: thm:tate-euler-char-mul
theorem tateEulerChar_mul (S : ShortComplex (Rep ℤ G_K)) (hS : S.ShortExact) [Finite S.X₂]
    (hd : ContinuousCohomology.IsDiscrete S.X₂) [NeZero (Nat.card S.X₂ : K)] :
    tateEulerChar K S.X₂ = tateEulerChar K S.X₁ * tateEulerChar K S.X₃ :=
  sorry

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
    [NeZero (Nat.card A : K)] : tateEulerChar K A = moduleNorm K A :=
  sorry

end LocalField
