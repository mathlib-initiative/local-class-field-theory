/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Unramified.Basic

/-!
# Local fields and their finite extensions

Blueprint chapter `chap:foundations`, section "Local fields and their finite extensions".

A nonarchimedean local field is `K : Type` with
`[Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]` (Mathlib).
A finite extension `L / K` is, throughout this development, a field `L` carrying its own
local-field structure together with
`[Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]`.
Such a structure always exists (`LocalField.valuativeRelOfFinite`,
`LocalField.isNonarchimedeanLocalField_of_finite`) and is unique
(`LocalField.valuativeRel_eq_valuativeRelOfFinite`), so stating results for an arbitrary
compatible structure loses no generality.

## Main declarations

* `LocalField.addVal`: the normalised valuation `v_K : Kˣ → ℤ` (`def:normalized-valuation`).
* `LocalField.valuativeRelOfFinite`: the extension of the valuation to a finite extension
  (`def:extension-valuation`).
* `LocalField.ramificationIdx`, `LocalField.inertiaDeg`: `e(L/K)`, `f(L/K)` (`def:ram-inertia`).
* `LocalField.IsUnramified`: unramified extensions (`def:unramified`).
-/

@[expose] public section

open ValuativeRel Module

/-- A valuative extension `K → L` makes the canonical valuation of `L` an extension of the
canonical valuation of `K` in the sense of `Valuation.HasExtension`. This provides Mathlib's
algebra structure `𝒪[K] → 𝒪[L]` (`Valuation.HasExtension.instAlgebraInteger`). -/
-- blueprint: def:extension-valuation
instance ValuativeExtension.hasExtension_valuation (K L : Type*) [Field K] [Field L]
    [ValuativeRel K] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] :
    (valuation K).HasExtension (valuation L) where
  val_isEquiv_comap r s := by
    simp only [Valuation.comap_apply, ← Valuation.vle_iff_le, ValuativeExtension.vle_iff_vle]

namespace LocalField

section Valuation

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The normalised additive valuation `v_K : Kˣ → ℤ`, `v_K(x) = n` iff `x ∈ πⁿ 𝒪_Kˣ`.
It is the extension of `IsDiscreteValuationRing.addVal 𝒪[K]` to `Kˣ = Frac(𝒪[K])ˣ`,
`v_K(a / b) = addVal a - addVal b`; this defining compatibility is `LocalField.addVal_integer`. -/
-- blueprint: def:normalized-valuation
noncomputable def addVal (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Additive Kˣ →+ ℤ :=
  sorry

/-- The defining compatibility of `LocalField.addVal`: on a nonzero integer `x ∈ 𝒪[K]` it is
Mathlib's `IsDiscreteValuationRing.addVal 𝒪[K]` (which is finite on `x ≠ 0`). -/
-- blueprint: def:normalized-valuation
theorem addVal_integer (x : 𝒪[K]) (hx : x ≠ 0) :
    addVal K (Additive.ofMul (Units.mk0 (x : K) (by simpa using hx))) =
      ((IsDiscreteValuationRing.addVal 𝒪[K] x).toNat : ℤ) :=
  sorry

/-- The normalised valuation is surjective. -/
-- blueprint: thm:addVal-surjective-ker
theorem addVal_surjective : Function.Surjective (addVal K) :=
  sorry

/-- The kernel of the normalised valuation is the unit group `𝒪_Kˣ`, i.e.
`1 → 𝒪_Kˣ → Kˣ → ℤ → 0` is exact. -/
-- blueprint: thm:addVal-surjective-ker
theorem ker_addVal :
    (addVal K).ker = Subgroup.toAddSubgroup (Units.map (𝒪[K].subtype : 𝒪[K] →* K)).range :=
  sorry

end Valuation

section Extension

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The valuative relation on a finite extension `L / K` extending that of `K`: the one given by
`|x|_L = |N_{L/K}(x)|_K ^ (1 / [L : K])`. -/
-- blueprint: def:extension-valuation
@[instance_reducible]
noncomputable def valuativeRelOfFinite (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] :
    ValuativeRel L :=
  sorry

/-- `LocalField.valuativeRelOfFinite` extends the valuative relation of `K`. -/
-- blueprint: def:extension-valuation
theorem valuativeExtension_valuativeRelOfFinite :
    letI := valuativeRelOfFinite K L
    ValuativeExtension K L :=
  sorry

/-- Uniqueness of the extension: every valuative relation on a finite extension `L` of `K`
extending that of `K` is `LocalField.valuativeRelOfFinite K L`. -/
-- blueprint: thm:extension-valuation-unique
theorem valuativeRel_eq_valuativeRelOfFinite (R : ValuativeRel L)
    (h : @ValuativeExtension K L _ _ _ R _) : R = valuativeRelOfFinite K L :=
  sorry

/-- Finite extensions of local fields are local fields: `L` with the extended valuative relation
and its valuation topology is a nonarchimedean local field (and `K → L` is a valuative
extension, `LocalField.valuativeExtension_valuativeRelOfFinite`). -/
-- blueprint: thm:finite-ext-local-field
theorem isNonarchimedeanLocalField_of_finite :
    letI := valuativeRelOfFinite K L
    letI := ValuativeRel.topologicalSpace L
    IsNonarchimedeanLocalField L :=
  sorry

end Extension

section FiniteExtension

variable (K : Type) [Field K] [ValuativeRel K]
variable (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]

/-- Every `K`-automorphism of a finite extension `L` preserves the (unique) extended valuative
relation. -/
-- blueprint: thm:extension-valuation-unique
theorem algEquiv_vle_iff [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (x y : L) : σ x ≤ᵥ σ y ↔ x ≤ᵥ y :=
  sorry

/-- The ramification index `e(L / K)`, defined as Mathlib's `Ideal.ramificationIdx` of the maximal
ideal `𝓂[L]` over `𝒪[K]`, for the algebra `𝒪[K] → 𝒪[L]` given by the valuative extension. -/
-- blueprint: def:ram-inertia
noncomputable def ramificationIdx : ℕ :=
  (𝓂[L]).ramificationIdx 𝒪[K]

/-- The inertia degree `f(L / K)`, defined as Mathlib's `Ideal.inertiaDeg` of the maximal ideal
`𝓂[L]` over `𝒪[K]`, i.e. the degree of the residue field extension. -/
-- blueprint: def:ram-inertia
noncomputable def inertiaDeg : ℕ :=
  (𝓂[L]).inertiaDeg 𝒪[K]

/-- `L / K` is *unramified* if `𝒪[L]` is an unramified `𝒪[K]`-algebra; defined as
`Algebra.Unramified 𝒪[K] 𝒪[L]`. -/
-- blueprint: def:unramified
def IsUnramified : Prop :=
  Algebra.Unramified 𝒪[K] 𝒪[L]

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [FiniteDimensional K L]

/-- The fundamental identity for local fields: `e(L / K) f(L / K) = [L : K]`. -/
-- blueprint: thm:ef-eq-n
theorem ramificationIdx_mul_inertiaDeg :
    ramificationIdx K L * inertiaDeg K L = finrank K L :=
  sorry

/-- Valuations in a finite extension: `v_L(x) = e(L / K) v_K(x)` for `x ∈ Kˣ`. -/
-- blueprint: thm:addVal-algebraMap
theorem addVal_algebraMap (x : Kˣ) :
    addVal L (Additive.ofMul (Units.map (algebraMap K L : K →* L) x)) =
      ramificationIdx K L * addVal K (Additive.ofMul x) :=
  sorry

/-- `L / K` is unramified iff `e(L / K) = 1`. -/
-- blueprint: thm:isUnramified-iff
theorem isUnramified_iff_ramificationIdx_eq_one :
    IsUnramified K L ↔ ramificationIdx K L = 1 :=
  sorry

/-- `L / K` is unramified iff `f(L / K) = [L : K]`. -/
-- blueprint: thm:isUnramified-iff
theorem isUnramified_iff_inertiaDeg_eq_finrank :
    IsUnramified K L ↔ inertiaDeg K L = finrank K L :=
  sorry

variable (M : Type) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M] [ValuativeExtension K M]
  [ValuativeExtension L M] [FiniteDimensional K M] [FiniteDimensional L M]

/-- The ramification index is multiplicative in towers `K ⊆ L ⊆ M`. -/
-- blueprint: thm:ef-eq-n
theorem ramificationIdx_tower :
    ramificationIdx K M = ramificationIdx K L * ramificationIdx L M :=
  sorry

/-- The inertia degree is multiplicative in towers `K ⊆ L ⊆ M`. -/
-- blueprint: thm:ef-eq-n
theorem inertiaDeg_tower :
    inertiaDeg K M = inertiaDeg K L * inertiaDeg L M :=
  sorry

end FiniteExtension

end LocalField
