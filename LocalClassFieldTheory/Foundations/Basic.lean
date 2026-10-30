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

/-- Mathlib's `IsDiscreteValuationRing.addVal 𝒪[K]` is finite off zero. -/
private lemma dvrAddVal_ne_top {x : 𝒪[K]} (hx : x ≠ 0) :
    IsDiscreteValuationRing.addVal 𝒪[K] x ≠ ⊤ :=
  (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hx

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Every unit of `K` is a fraction `a / b` of nonzero integers. -/
private lemma exists_div_eq (z : Kˣ) : ∃ a b : 𝒪[K], a ≠ 0 ∧ b ≠ 0 ∧ (a : K) / b = z := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝒪[K]) (z : K)
  refine ⟨a, b, ?_, nonZeroDivisors.ne_zero hb, hab⟩
  rintro rfl
  exact z.ne_zero (by rw [← hab, map_zero, zero_div])

/-- Well-definedness of `LocalField.addVal`: the integer `addVal a - addVal b` depends only on
the fraction `a / b`. -/
-- blueprint: def:normalized-valuation
theorem addVal_sub_addVal_eq {a b c d : 𝒪[K]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (h : (a : K) / b = c / d) :
    ((IsDiscreteValuationRing.addVal 𝒪[K] a).toNat : ℤ) -
        (IsDiscreteValuationRing.addVal 𝒪[K] b).toNat =
      ((IsDiscreteValuationRing.addVal 𝒪[K] c).toNat : ℤ) -
        (IsDiscreteValuationRing.addVal 𝒪[K] d).toNat := by
  have hb' : (b : K) ≠ 0 := by simpa using hb
  have hd' : (d : K) ≠ 0 := by simpa using hd
  have h' : a * d = c * b := Subtype.ext (by
    rw [div_eq_div_iff hb' hd'] at h
    simpa using h)
  have key := congrArg (IsDiscreteValuationRing.addVal 𝒪[K]) h'
  simp only [IsDiscreteValuationRing.addVal_mul] at key
  have := congrArg ENat.toNat key
  rw [ENat.toNat_add (dvrAddVal_ne_top K ha) (dvrAddVal_ne_top K hd),
    ENat.toNat_add (dvrAddVal_ne_top K hc) (dvrAddVal_ne_top K hb)] at this
  omega

/-- The underlying function `Kˣ → ℤ` of `LocalField.addVal`: on `x = a / b`, with the
representative `(a, b)` chosen by `IsFractionRing.div_surjective`, it is
`addVal a - addVal b`. It does not depend on the representative (`LocalField.addValFun_div`). -/
-- blueprint: def:normalized-valuation
noncomputable def addValFun (x : Kˣ) : ℤ :=
  let h := IsFractionRing.div_surjective (A := 𝒪[K]) (x : K)
  ((IsDiscreteValuationRing.addVal 𝒪[K] h.choose).toNat : ℤ) -
    (IsDiscreteValuationRing.addVal 𝒪[K] h.choose_spec.choose).toNat

/-- `LocalField.addValFun` computed on any fraction: `v_K(a / b) = addVal a - addVal b`. -/
-- blueprint: def:normalized-valuation
theorem addValFun_div {a b : 𝒪[K]} (ha : a ≠ 0) (hb : b ≠ 0) (x : Kˣ) (h : (a : K) / b = x) :
    addValFun K x =
      ((IsDiscreteValuationRing.addVal 𝒪[K] a).toNat : ℤ) -
        (IsDiscreteValuationRing.addVal 𝒪[K] b).toNat := by
  have hx := IsFractionRing.div_surjective (A := 𝒪[K]) (x : K)
  obtain ⟨hd, hcd⟩ := hx.choose_spec.choose_spec
  refine addVal_sub_addVal_eq K ?_ (nonZeroDivisors.ne_zero hd) ha hb (hcd.trans h.symm)
  rintro h0
  exact x.ne_zero (by rw [← hcd]; simp only [h0, map_zero, zero_div])

/-- The normalised additive valuation `v_K : Kˣ → ℤ`, `v_K(x) = n` iff `x ∈ πⁿ 𝒪_Kˣ`.
It is the extension of `IsDiscreteValuationRing.addVal 𝒪[K]` to `Kˣ = Frac(𝒪[K])ˣ`,
`v_K(a / b) = addVal a - addVal b`; this defining compatibility is `LocalField.addVal_integer`.
The underlying function is `LocalField.addValFun`; its value does not depend on the chosen
representative (`LocalField.addVal_sub_addVal_eq`, `LocalField.addVal_div`). -/
-- blueprint: def:normalized-valuation
noncomputable def addVal (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Additive Kˣ →+ ℤ :=
  AddMonoidHom.mk' (fun x ↦ addValFun K x.toMul) <| by
    intro x y
    obtain ⟨a, b, ha, hb, hab⟩ := exists_div_eq K x.toMul
    obtain ⟨c, d, hc, hd, hcd⟩ := exists_div_eq K y.toMul
    have hxy : ((a * c : 𝒪[K]) : K) / (b * d : 𝒪[K]) = (x + y).toMul := by
      rw [toMul_add, Units.val_mul, ← hab, ← hcd]
      push_cast
      ring
    rw [addValFun_div K ha hb _ hab, addValFun_div K hc hd _ hcd,
      addValFun_div K (mul_ne_zero ha hc) (mul_ne_zero hb hd) _ hxy,
      IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
      ENat.toNat_add (dvrAddVal_ne_top K ha) (dvrAddVal_ne_top K hc),
      ENat.toNat_add (dvrAddVal_ne_top K hb) (dvrAddVal_ne_top K hd)]
    push_cast
    ring

/-- `LocalField.addVal` computed on any fraction: `v_K(a / b) = addVal a - addVal b`. -/
-- blueprint: def:normalized-valuation
theorem addVal_div {a b : 𝒪[K]} (ha : a ≠ 0) (hb : b ≠ 0) (x : Kˣ) (h : (a : K) / b = x) :
    addVal K (Additive.ofMul x) =
      ((IsDiscreteValuationRing.addVal 𝒪[K] a).toNat : ℤ) -
        (IsDiscreteValuationRing.addVal 𝒪[K] b).toNat :=
  addValFun_div K ha hb x h

/-- The defining compatibility of `LocalField.addVal`: on a nonzero integer `x ∈ 𝒪[K]` it is
Mathlib's `IsDiscreteValuationRing.addVal 𝒪[K]` (which is finite on `x ≠ 0`). -/
-- blueprint: def:normalized-valuation
theorem addVal_integer (x : 𝒪[K]) (hx : x ≠ 0) :
    addVal K (Additive.ofMul (Units.mk0 (x : K) (by simpa using hx))) =
      ((IsDiscreteValuationRing.addVal 𝒪[K] x).toNat : ℤ) := by
  rw [addVal_div K hx one_ne_zero _ (by simp), IsDiscreteValuationRing.addVal_one]
  simp

/-- The normalised valuation is surjective. -/
-- blueprint: thm:addVal-surjective-ker
theorem addVal_surjective : Function.Surjective (addVal K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have h1 := addVal_integer K ϖ hϖ.ne_zero
  rw [IsDiscreteValuationRing.addVal_uniformizer hϖ] at h1
  intro n
  refine ⟨n • Additive.ofMul (Units.mk0 (ϖ : K) (by simpa using hϖ.ne_zero)), ?_⟩
  rw [map_zsmul, h1]
  simp

/-- The kernel of the normalised valuation is the unit group `𝒪_Kˣ`, i.e.
`1 → 𝒪_Kˣ → Kˣ → ℤ → 0` is exact. -/
-- blueprint: thm:addVal-surjective-ker
theorem ker_addVal :
    (addVal K).ker = Subgroup.toAddSubgroup (Units.map (𝒪[K].subtype : 𝒪[K] →* K)).range := by
  ext x
  rw [AddMonoidHom.mem_ker, Additive.mem_toAddSubgroup, MonoidHom.mem_range]
  obtain ⟨a, b, ha0, hb0, hab⟩ := exists_div_eq K x.toMul
  have hv := addVal_div K ha0 hb0 x.toMul hab
  rw [ofMul_toMul] at hv
  rw [hv]
  constructor
  · intro h0
    have heq : IsDiscreteValuationRing.addVal 𝒪[K] a = IsDiscreteValuationRing.addVal 𝒪[K] b := by
      rw [← ENat.natCast_toNat (dvrAddVal_ne_top K ha0),
        ← ENat.natCast_toNat (dvrAddVal_ne_top K hb0)]
      exact congrArg _ (by omega)
    obtain ⟨u, hu⟩ := (IsDiscreteValuationRing.addVal_eq_iff_associated a b).mp heq
    refine ⟨u⁻¹, Units.ext ?_⟩
    have hu' : ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) * b = a := by
      rw [← hu, mul_comm a, ← mul_assoc, Units.inv_mul, one_mul]
    have hbK : (b : K) ≠ 0 := by simpa using hb0
    rw [Units.coe_map, ← hab]
    exact (eq_div_iff hbK).2 (congrArg ((↑) : 𝒪[K] → K) hu')
  · rintro ⟨u, hu⟩
    have := addVal_div K u.ne_zero one_ne_zero x.toMul (by rw [← hu]; simp)
    rw [ofMul_toMul] at this
    rw [← hv, this]
    simp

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
