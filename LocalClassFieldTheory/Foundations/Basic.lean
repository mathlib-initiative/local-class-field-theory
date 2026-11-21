/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Local fields and their finite extensions

A nonarchimedean local field is `K : Type` with
`[Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]` (Mathlib).
A finite extension `L / K` is, throughout this development, a field `L` carrying its own
local-field structure together with
`[Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]`.
Such a structure always exists (`LocalField.valuativeRelOfFinite`,
`LocalField.isNonarchimedeanLocalField_of_finite`) and is unique
(`LocalField.valuativeRel_eq_valuativeRelOfFinite`), so stating results for an arbitrary
compatible structure loses no generality.

This file defines the normalised valuation, the ramification index, the inertia degree and
unramified extensions, and proves the fundamental identity `e(L / K) f(L / K) = [L : K]`.

## Main definitions

* `LocalField.addVal`: the normalised valuation `v_K : Kˣ → ℤ`.
* `LocalField.valuativeRelOfFinite`: the extension of the valuation of `K` to a finite
  extension `L`.
* `LocalField.ramificationIdx`, `LocalField.inertiaDeg`: the ramification index `e(L / K)` and
  the inertia degree `f(L / K)`.
* `LocalField.IsUnramified`: `L / K` is unramified.

## Main statements

* `LocalField.addVal_surjective`, `LocalField.ker_addVal`: `v_K` is surjective, with kernel
  `𝒪_Kˣ`.
* `LocalField.valuativeRel_eq_valuativeRelOfFinite`: the extension of the valuation is unique.
* `LocalField.isNonarchimedeanLocalField_of_finite`: a finite extension of a local field is a
  local field.
* `LocalField.ramificationIdx_mul_inertiaDeg`: `e(L / K) f(L / K) = [L : K]`.
* `LocalField.addVal_algebraMap`: `v_L(x) = e(L / K) v_K(x)` for `x ∈ Kˣ`.
* `LocalField.isUnramified_iff_ramificationIdx_eq_one`: `L / K` is unramified iff
  `e(L / K) = 1`.

## Implementation notes

`LocalField.addVal`, `LocalField.ramificationIdx`, `LocalField.inertiaDeg` and
`LocalField.IsUnramified` are defined from Mathlib's notions for the discrete valuation ring
`𝒪[K]` and the algebra `𝒪[K] → 𝒪[L]`: `IsDiscreteValuationRing.addVal`, `Ideal.ramificationIdx`
and `Ideal.inertiaDeg` of `𝓂[L]` over `𝒪[K]`, and `Algebra.Unramified 𝒪[K] 𝒪[L]`. The algebra
`𝒪[K] → 𝒪[L]` is the one given by the valuative extension
(`ValuativeExtension.hasExtension_valuation`).

Three lemmas of the file do not involve local fields: `spectralNorm_pow_finrank` (over a complete
nonarchimedean field, `‖x‖_sp ^ [L : K] = |N_{L/K}(x)|`), `ValuativeRel.vle_one_of_eval_eq_zero`
(the integers of a valuative relation are integrally closed) and
`Subgroup.isOpen_of_forall_valuation_sub_one_lt` (a subgroup containing every `g` with
`v(f g - 1) < γ`, for some `γ ≠ 0` and a continuous `f` with `f 1 = 1` into a ring with a
valuative topology, is open). The instance `LocalField.isAdicComplete_maximalIdeal` gives
`IsAdicComplete 𝓂[K] 𝒪[K]` for a bare `[TopologicalSpace K]`: Mathlib's instance assumes a
compatible uniform structure, which the statement does not mention, so this instance can go once
Mathlib's is stated without it.

This file formalises blueprint chapter `chap:foundations`, section "Local fields and their finite
extensions".

## Tags

local field, finite extension, normalised valuation, ramification index, inertia degree,
unramified extension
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

open IntermediateField in
/-- Over a complete nonarchimedean field `K`, the `[L : K]`-th power of the spectral norm on a
finite extension `L` is the absolute value of the field norm: `‖x‖_sp ^ [L : K] = |N_{L/K}(x)|`. -/
theorem spectralNorm_pow_finrank {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field L] [Algebra K L] [FiniteDimensional K L] (x : L) :
    spectralNorm K L x ^ finrank K L = ‖Algebra.norm K x‖ := by
  have hint : IsIntegral K x := .of_finite K x
  have hd : (minpoly K x).natDegree ≠ 0 := (minpoly.natDegree_pos hint).ne'
  rw [Algebra.norm_eq_norm_adjoin K x, norm_pow, ← adjoin.powerBasis_gen hint,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, adjoin.powerBasis_gen hint, minpoly_gen,
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, ← finrank_mul_finrank K K⟮x⟯ L,
    adjoin.finrank hint, pow_mul, ← Real.rpow_natCast _ (minpoly K x).natDegree,
    ← Real.rpow_mul (norm_nonneg _)]
  field_simp
  simp

open Polynomial in
/-- A root of a monic polynomial whose coefficients are all `≤ᵥ 1` is itself `≤ᵥ 1` (the integer
ring of a valuative relation is integrally closed). -/
theorem ValuativeRel.vle_one_of_eval_eq_zero {L : Type*} [Field L] [ValuativeRel L]
    {p : L[X]} (hp : p.Monic) (hc : ∀ n, p.coeff n ≤ᵥ 1) {x : L} (hx : p.eval x = 0) :
    x ≤ᵥ 1 := by
  set v := valuation L
  rw [v.vle_one_iff]
  by_contra! h
  have hn : p.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    rw [Monic, leadingCoeff_C] at hp
    simp [hp] at hx
  rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hx
  apply_fun v at hx
  rw [Valuation.map_neg, map_pow] at hx
  refine ne_of_lt (v.map_sum_lt ?_ ?_) hx
  · exact pow_ne_zero _ (zero_lt_one.trans h).ne'
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    exact mul_lt_of_le_one_of_lt ((v.vle_one_iff).mp (hc i)) (pow_lt_pow_right₀ h hi)

/-- A subgroup `H` of a topological group `G` is open if it contains every `g` with
`v(f g - 1) < γ`, for some `γ ≠ 0` and some continuous `f : G → R` with `f 1 = 1` (`R` a ring
with a valuative topology): the ball `{z | v(z - 1) < γ}` is a neighbourhood of `1` in `R`. For
`G = Kˣ` take `f = Units.val`; for `G = 𝒪[K]ˣ`, `u ↦ ((u : 𝒪[K]) : K)`. -/
-- blueprint: def:local-field
theorem Subgroup.isOpen_of_forall_valuation_sub_one_lt {G R : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [Ring R] [ValuativeRel R]
    [TopologicalSpace R] [IsValuativeTopology R] (H : Subgroup G) {f : G → R}
    (hf : Continuous f) (hf1 : f 1 = 1) {γ : ValueGroupWithZero R} (hγ : γ ≠ 0)
    (hH : ∀ g, valuation R (f g - 1) < γ → g ∈ H) : IsOpen (H : Set G) := by
  refine H.isOpen_of_mem_nhds (g := 1) ?_
  have hB : {z : R | valuation R (z - 1) < γ} ∈ nhds (f 1) := by
    rw [hf1]
    exact (IsValuativeTopology.hasBasis_nhds' (1 : R)).mem_of_mem hγ
  exact Filter.mem_of_superset (hf.continuousAt.preimage_mem_nhds hB) fun g hg => hH g hg

namespace LocalField

/-- The ring of integers of a nonarchimedean local field is `𝓂[K]`-adically complete.
Mathlib's instance (in `Mathlib.NumberTheory.LocalField.Basic`) assumes a uniform structure on `K`
compatible with its topology. The statement does not involve one, so the proof installs the
canonical one, `IsTopologicalAddGroup.rightUniformSpace K`. -/
-- blueprint: def:local-field
instance isAdicComplete_maximalIdeal (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : IsAdicComplete 𝓂[K] 𝒪[K] := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  infer_instance

/-- **Krull's intersection theorem** for the units of `𝒪[K]`: a unit `u ≠ 1` is not congruent to
`1` modulo every power of `𝓂[K]`, as `⋂ₘ 𝓂[K]ᵐ = 0` in the noetherian local ring `𝒪[K]`. -/
-- blueprint: def:local-field
theorem exists_sub_one_notMem_maximalIdeal_pow (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {u : 𝒪[K]ˣ} (hu : u ≠ 1) :
    ∃ m : ℕ, (u : 𝒪[K]) - 1 ∉ 𝓂[K] ^ m := by
  by_contra! h
  have h' : (u : 𝒪[K]) - 1 ∈ ⨅ m : ℕ, 𝓂[K] ^ m := Submodule.mem_iInf _ |>.2 h
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot, sub_eq_zero] at h'
  exact hu (Units.ext h')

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

/-- The spectral norm on a finite extension `L` of a local field `K`, packaged abstractly: there is
a nonarchimedean absolute value `f` on `L` with `f(x) ^ [L : K] = |N_{L/K}(x)|_K` (so comparing `f`
is comparing norms), extending the absolute value of `K`, and such that `f(x) ≤ 1` forces the
minimal polynomial of `x` to have integral coefficients (Hensel). The witness is Mathlib's
`spectralNorm`, for the complete nontrivially normed structure on `K` given by its rank-one
valuation. -/
theorem exists_spectralNorm_of_finite :
    ∃ f : L → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ x = 0) ∧ f 1 = 1 ∧
      (∀ x y, f (x * y) = f x * f y) ∧ (∀ x y, f (x + y) ≤ max (f x) (f y)) ∧
      (∀ x y, Algebra.norm K x ≤ᵥ Algebra.norm K y ↔ f x ≤ f y) ∧
      (∀ a b : K, f (algebraMap K L a) ≤ f (algebraMap K L b) ↔ a ≤ᵥ b) ∧
      (∀ x, f x ≤ 1 → ∀ n, (minpoly K x).coeff n ≤ᵥ 1) ∧
      (∃ π : K, 0 < f (algebraMap K L π) ∧ f (algebraMap K L π) < 1) := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  let hr : (Valued.v (R := K)).RankOne :=
  { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  have : IsUltrametricDist K := Valued.instIsUltrametricDist K (ValueGroupWithZero K)
  have hK : ∀ a b : K, a ≤ᵥ b ↔ ‖a‖ ≤ ‖b‖ := fun a b => by
    rw [Valued.toNormedField.norm_le_iff]; exact (valuation K).vle_iff_le
  have hn : finrank K L ≠ 0 := finrank_pos.ne'
  refine ⟨spectralNorm K L, fun x => spectralNorm_nonneg x, fun x => ⟨fun h =>
    eq_zero_of_map_spectralNorm_eq_zero h (Algebra.IsAlgebraic.isAlgebraic x),
    fun h => h ▸ spectralNorm_zero⟩, spectralNorm_one, spectralAlgNorm_mul,
    isNonarchimedean_spectralNorm, fun x y => ?_, fun a b => ?_, fun x hx n => ?_, ?_⟩
  · rw [hK, ← spectralNorm_pow_finrank, ← spectralNorm_pow_finrank,
      pow_le_pow_iff_left₀ (spectralNorm_nonneg x) (spectralNorm_nonneg y) hn]
  · rw [spectralNorm_extends, spectralNorm_extends, hK]
  · rw [hK, norm_one]
    exact (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral x))).mp hx n
  · obtain ⟨π, h0, h1⟩ := NormedField.exists_norm_lt_one K
    exact ⟨π, by rwa [spectralNorm_extends], by rwa [spectralNorm_extends]⟩

/-- The valuative relation on a finite extension `L / K` extending that of `K`: the one given by
`|x|_L = |N_{L/K}(x)|_K ^ (1 / [L : K])`. As the exponent `1 / [L : K]` is common to both sides,
`x ≤ᵥ y` is defined as `N_{L/K}(x) ≤ᵥ N_{L/K}(y)`; the ultrametric inequality is the
nonarchimedean property of the spectral norm (`LocalField.exists_spectralNorm_of_finite`). -/
-- blueprint: def:extension-valuation
@[instance_reducible]
noncomputable def valuativeRelOfFinite (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] :
    ValuativeRel L where
  vle x y := Algebra.norm K x ≤ᵥ Algebra.norm K y
  vle_total _ _ := vle_total _ _
  vle_trans := vle_trans
  vle_add {x y z} hx hy := by
    obtain ⟨f, -, -, -, -, hadd, hf, -⟩ := exists_spectralNorm_of_finite K L
    rw [hf] at hx hy ⊢
    exact (hadd x y).trans (max_le hx hy)
  mul_vle_mul_left {x y} h z := by
    simp only [map_mul]
    exact mul_vle_mul_left h _
  vle_mul_cancel {x y z} hz h := by
    simp only [map_mul] at h
    exact vle_mul_cancel (by simpa using hz) h
  not_vle_one_zero := by simp
  vle_mul_comm {x y} := by simp only [mul_comm]; exact vle_rfl

/-- The defining property of `LocalField.valuativeRelOfFinite`. -/
theorem vle_valuativeRelOfFinite_iff (x y : L) :
    @ValuativeRel.vle L _ (valuativeRelOfFinite K L) x y ↔
      Algebra.norm K x ≤ᵥ Algebra.norm K y :=
  Iff.rfl

/-- `LocalField.valuativeRelOfFinite` extends the valuative relation of `K`. -/
-- blueprint: def:extension-valuation
theorem valuativeExtension_valuativeRelOfFinite :
    letI := valuativeRelOfFinite K L
    ValuativeExtension K L := by
  let := valuativeRelOfFinite K L
  obtain ⟨f, -, -, -, -, -, hf, halg, -⟩ := exists_spectralNorm_of_finite K L
  exact ⟨fun {a b} => (hf _ _).trans (halg a b)⟩

/-- Uniqueness of the extension: every valuative relation on a finite extension `L` of `K`
extending that of `K` is `LocalField.valuativeRelOfFinite K L`. -/
-- blueprint: thm:extension-valuation-unique
theorem valuativeRel_eq_valuativeRelOfFinite (R : ValuativeRel L)
    (h : @ValuativeExtension K L _ _ _ R _) : R = valuativeRelOfFinite K L := by
  obtain ⟨f, hf0, hfz, hf1, hmul, -, hf, halg, hcoeff, π, hπ0, hπ1⟩ :=
    exists_spectralNorm_of_finite K L
  have halg1 : ∀ a : K, algebraMap K L a ≤ᵥ 1 ↔ a ≤ᵥ 1 := fun a => by
    simpa using ValuativeExtension.vle_iff_vle (A := K) (B := L) (a := a) (b := 1)
  have hinv : ∀ y : L, y ≠ 0 → f y⁻¹ = (f y)⁻¹ := fun y hy =>
    eq_inv_of_mul_eq_one_left (by rw [← hmul, inv_mul_cancel₀ hy, hf1])
  have hpow : ∀ (x : L) (m : ℕ), f (x ^ m) = f x ^ m := fun x m => by
    induction m with
    | zero => simp [hf1]
    | succ m ih => rw [pow_succ, hmul, ih, pow_succ]
  -- `f u ≤ 1` makes `u` integral over `𝒪[K]`, hence `u ≤ᵥ 1` for any extension `R`.
  have key₁ : ∀ u : L, f u ≤ 1 → u ≤ᵥ 1 := fun u hu =>
    vle_one_of_eval_eq_zero ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) u)).map _)
      (fun n => by rw [Polynomial.coeff_map, halg1]; exact hcoeff u hu n)
      (by rw [Polynomial.eval_map_algebraMap, minpoly.aeval])
  -- Conversely, if `u ≤ᵥ 1` but `f u > 1`, then a power of `u⁻¹` is `f`-smaller than some
  -- `π ∈ K` with `|π| < 1`, which forces `1 ≤ᵥ π` in `K`.
  have key : ∀ u : L, u ≤ᵥ 1 ↔ f u ≤ 1 := by
    refine fun u => ⟨fun hu => ?_, key₁ u⟩
    by_contra! hlt
    have hu0 : u ≠ 0 := by rintro rfl; linarith [(hfz 0).mpr rfl]
    have hw : f u⁻¹ < 1 := by rw [hinv u hu0]; exact inv_lt_one_of_one_lt₀ hlt
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hπ0 hw
    have hπne : algebraMap K L π ≠ 0 := fun h0 => by
      rw [h0, (hfz 0).mpr rfl] at hπ0; exact hπ0.false
    have h1 : u⁻¹ ^ m / algebraMap K L π ≤ᵥ 1 := by
      apply key₁
      rw [div_eq_mul_inv, hmul, hinv _ hπne, ← div_eq_mul_inv, div_le_one hπ0, hpow]
      exact hm.le
    rw [div_vle_one_iff hπne] at h1
    have h2 : (1 : L) ≤ᵥ algebraMap K L π := by
      have := mul_vle_mul (by simpa using pow_vle_pow hu m) h1
      rwa [← mul_pow, mul_inv_cancel₀ hu0, one_pow, one_mul] at this
    have h3 : (1 : K) ≤ᵥ π := by
      simpa using
        (ValuativeExtension.vle_iff_vle (A := K) (B := L) (a := 1) (b := π)).mp (by simpa using h2)
    have := (halg 1 π).mpr h3
    rw [map_one, hf1] at this
    linarith
  ext x y
  rw [vle_valuativeRelOfFinite_iff, hf]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [vle_zero_iff, (hfz 0).mpr rfl, ← hfz]
    exact ⟨fun h => h ▸ le_rfl, fun h => le_antisymm h (hf0 x)⟩
  · have hy' : 0 < f y := lt_of_le_of_ne (hf0 y) (Ne.symm ((hfz y).not.mpr hy))
    rw [← div_vle_one_iff hy, key, div_eq_mul_inv, hmul, hinv y hy, ← div_eq_mul_inv,
      div_le_one hy']

/-- Finite extensions of local fields are local fields: `L` with the extended valuative relation
and its valuation topology is a nonarchimedean local field (and `K → L` is a valuative
extension, `LocalField.valuativeExtension_valuativeRelOfFinite`). -/
-- blueprint: thm:finite-ext-local-field
theorem isNonarchimedeanLocalField_of_finite :
    letI := valuativeRelOfFinite K L
    letI := ValuativeRel.topologicalSpace L
    IsNonarchimedeanLocalField L := by
  let := valuativeRelOfFinite K L
  unfold ValuativeRel.topologicalSpace
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  let hr : (Valued.v (R := K)).RankOne :=
  { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  have : IsUltrametricDist K := Valued.instIsUltrametricDist K (ValueGroupWithZero K)
  have hK : ∀ a b : K, a ≤ᵥ b ↔ ‖a‖ ≤ ‖b‖ := fun a b => by
    rw [Valued.toNormedField.norm_le_iff]; exact (valuation K).vle_iff_le
  have hn : finrank K L ≠ 0 := finrank_pos.ne'
  -- the extended relation is the order of the spectral norm
  have hL : ∀ x y : L, x ≤ᵥ y ↔ spectralNorm K L x ≤ spectralNorm K L y := fun x y => by
    rw [vle_valuativeRelOfFinite_iff, hK, ← spectralNorm_pow_finrank, ← spectralNorm_pow_finrank,
      pow_le_pow_iff_left₀ (spectralNorm_nonneg x) (spectralNorm_nonneg y) hn]
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one K
  have hπne : π ≠ 0 := norm_pos_iff.mp hπ0
  -- `L` normed by the spectral norm: a finite-dimensional normed `K`-space
  let NL := spectralNorm.normedField K L
  -- its topology is the valuation topology of the extended relation
  have hval : @IsValuativeTopology L _ _ NL.toUniformSpace.toTopologicalSpace := by
    let := NL
    refine IsValuativeTopology.of_zero fun s => ?_
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, hs⟩
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hπ1
      refine ⟨Units.mk0 (valuation L (algebraMap K L (π ^ m))) (by simp [hπne]),
        fun z hz => hs ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      rw [Set.mem_ofPred_eq, Units.val_mk0, ← (valuation L).vlt_iff_lt, vlt, hL,
        spectralNorm_extends, norm_pow, not_le] at hz
      exact hz.trans hm
    · rintro ⟨γ, hγ⟩
      obtain ⟨y, hy⟩ := valuation_surjective (γ : ValueGroupWithZero L)
      have hy0 : y ≠ 0 := by rintro rfl; exact γ.ne_zero (by rw [← hy, map_zero])
      refine ⟨spectralNorm K L y, spectralNorm_zero_lt hy0 (Algebra.IsAlgebraic.isAlgebraic y),
        fun z hz => hγ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Set.mem_ofPred_eq, ← hy, ← (valuation L).vlt_iff_lt, vlt, hL, not_le]
      exact hz
  -- finite-dimensional over the locally compact `K`, hence proper
  have hlc : @LocallyCompactSpace L NL.toUniformSpace.toTopologicalSpace := by
    let := NL
    let := spectralNorm.normedSpace K L
    have : ProperSpace L := FiniteDimensional.proper K L
    infer_instance
  have hnt : ValuativeRel.IsNontrivial L := by
    refine ⟨⟨valuation L (algebraMap K L π), by simp [hπne], fun h1 => ?_⟩⟩
    rw [← map_one (valuation L), ← (valuation L).veq_iff_eq] at h1
    have := (hL _ _).mp h1.2
    rw [spectralNorm_one, spectralNorm_extends] at this
    linarith
  rw [← Valuation.toTopologicalSpace_eq (_t := NL.toUniformSpace.toTopologicalSpace)
    (valuation L)]
  exact { toIsValuativeTopology := hval, toLocallyCompactSpace := hlc, toIsNontrivial := hnt }

end Extension

section FiniteExtension

variable (K : Type) [Field K] [ValuativeRel K]
variable (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]

/-- Every `K`-automorphism of a finite extension `L` preserves the (unique) extended valuative
relation. -/
-- blueprint: thm:extension-valuation-unique
theorem algEquiv_vle_iff [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (x y : L) : σ x ≤ᵥ σ y ↔ x ≤ᵥ y := by
  have h := valuativeRel_eq_valuativeRelOfFinite K L ‹ValuativeRel L› ‹ValuativeExtension K L›
  subst h
  rw [vle_valuativeRelOfFinite_iff, vle_valuativeRelOfFinite_iff, Algebra.norm_eq_of_algEquiv,
    Algebra.norm_eq_of_algEquiv]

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

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The coordinates of integers of `L` in a `K`-basis have bounded denominators: there is
`c ∈ Kˣ` with `c · b.repr x i ∈ 𝒪[K]` for all `x ∈ 𝒪[L]`. Indeed `𝒪[L]` is the closed unit ball
of the spectral norm, and the coordinate map of `b` is a continuous linear map of
finite-dimensional normed `K`-spaces, hence bounded. -/
-- blueprint: thm:ef-eq-n
theorem exists_mul_repr_mem_integer {ι : Type*} [Finite ι] (b : Basis ι K L) :
    ∃ c : K, c ≠ 0 ∧ ∀ x ∈ 𝒪[L], ∀ i, c * b.repr x i ∈ 𝒪[K] := by
  have := Fintype.ofFinite ι
  have h := valuativeRel_eq_valuativeRelOfFinite K L ‹ValuativeRel L› ‹ValuativeExtension K L›
  subst h
  let := valuativeRelOfFinite K L
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  let hr : (Valued.v (R := K)).RankOne :=
  { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  have : IsUltrametricDist K := Valued.instIsUltrametricDist K (ValueGroupWithZero K)
  have hK : ∀ a b : K, a ≤ᵥ b ↔ ‖a‖ ≤ ‖b‖ := fun a b => by
    rw [Valued.toNormedField.norm_le_iff]; exact (valuation K).vle_iff_le
  have hn : finrank K L ≠ 0 := finrank_pos.ne'
  let := spectralNorm.normedField K L
  let := spectralNorm.normedSpace K L
  -- `𝒪[L]` is the closed unit ball of the spectral norm, `𝒪[K]` that of the norm of `K`
  have hL : ∀ x : L, x ∈ 𝒪[L] ↔ spectralNorm K L x ≤ 1 := fun x => by
    rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff, vle_valuativeRelOfFinite_iff, map_one,
      hK, ← spectralNorm_pow_finrank, norm_one, pow_le_one_iff_of_nonneg (spectralNorm_nonneg x) hn]
  have hO : ∀ a : K, a ∈ 𝒪[K] ↔ ‖a‖ ≤ 1 := fun a => by
    rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff, hK, norm_one]
  -- the coordinate map is a continuous linear map, of norm `C`
  let e := (b.equivFun).toContinuousLinearEquiv
  set C := ‖(e : L →L[K] (ι → K))‖
  have hC : 0 ≤ C := norm_nonneg _
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : (0 : ℝ) < C + 1)) hπ1
  refine ⟨π ^ m, pow_ne_zero _ (norm_pos_iff.mp hπ0), fun x hx i => ?_⟩
  rw [hO, norm_mul, norm_pow]
  have h1 : ‖b.repr x i‖ ≤ C := by
    calc ‖b.repr x i‖ = ‖e x i‖ := rfl
      _ ≤ ‖e x‖ := norm_le_pi_norm _ i
      _ ≤ C * ‖x‖ := (e : L →L[K] (ι → K)).le_opNorm x
      _ ≤ C * 1 := by gcongr; exact (hL x).mp hx
      _ = C := mul_one C
  calc ‖π‖ ^ m * ‖b.repr x i‖ ≤ (C + 1)⁻¹ * C := by gcongr
    _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The integers `𝒪[L]` of a finite extension form a finite `𝒪[K]`-module: by
`LocalField.exists_mul_repr_mem_integer`, `x ↦ (c · b.repr x i)_i` embeds `𝒪[L]` into
`𝒪[K]ⁿ`, and `𝒪[K]` is Noetherian. No separability is needed. -/
-- blueprint: thm:ef-eq-n
instance moduleFinite_integer : Module.Finite 𝒪[K] 𝒪[L] := by
  let b := Module.Free.chooseBasis K L
  obtain ⟨c, hc0, hc⟩ := exists_mul_repr_mem_integer K L b
  let f : 𝒪[L] →ₗ[𝒪[K]] (Module.Free.ChooseBasisIndex K L → 𝒪[K]) :=
    { toFun x i := ⟨c * b.repr x i, hc x x.property i⟩
      map_add' x y := by ext i; simp [mul_add]
      map_smul' r x := by
        ext i
        simp only [Valuation.HasExtension.val_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
          RingHom.id_apply, Pi.smul_apply, Subring.coe_mul]
        ring }
  refine Module.Finite.of_injective f fun x y hxy => Subtype.ext (b.repr.injective ?_)
  ext i
  have := congrArg (fun g => (g i : K)) hxy
  simpa [f, hc0] using this

/-- The fundamental identity for local fields: `e(L / K) f(L / K) = [L : K]`. -/
-- blueprint: thm:ef-eq-n
theorem ramificationIdx_mul_inertiaDeg :
    ramificationIdx K L * inertiaDeg K L = finrank K L := by
  -- `𝓂[L]` is the only prime of `𝒪[L]` over `𝓂[K]` (primes over a maximal ideal in an integral
  -- extension are maximal, and `𝒪[L]` is local)
  let : Unique ((𝓂[K]).primesOver 𝒪[L]) :=
    { default := ⟨𝓂[L], inferInstance, inferInstance⟩
      uniq q := Subtype.ext (IsLocalRing.eq_maximalIdeal (Ideal.primesOver.isMaximal q)) }
  let : Fintype ((𝓂[K]).primesOver 𝒪[L]) := Fintype.ofFinite _
  rw [IsFractionRing.finrank_eq 𝒪[K] K 𝒪[L] L,
    ← Ideal.sum_ramification_inertia_eq_finrank 𝓂[K] 𝒪[L], Fintype.sum_unique]
  rfl

omit [FiniteDimensional K L] in
/-- The ramification index is the valuation in `𝒪[L]` of a uniformiser of `K`: if `ϖ` is
irreducible in `𝒪[K]`, then `ϖ = u ϖ_L ^ e(L / K)` with `u ∈ 𝒪[L]ˣ`, since
`𝓂[K] 𝒪[L] = 𝓂[L] ^ e(L / K)`. -/
-- blueprint: thm:addVal-algebraMap
theorem ramificationIdx_eq_addVal {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    (ramificationIdx K L : ℕ∞) =
      IsDiscreteValuationRing.addVal 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] ϖ) := by
  obtain ⟨ϖL, hϖL⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have h0 : algebraMap 𝒪[K] 𝒪[L] ϖ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hϖ.ne_zero
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖL
  have hmap : (𝓂[K]).map (algebraMap 𝒪[K] 𝒪[L]) = 𝓂[L] ^ n := by
    rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hu,
      Ideal.span_singleton_mul_left_unit u.isUnit, hϖL.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hbot : 𝓂[K] ≠ ⊥ := by
    rw [hϖ.maximalIdeal_eq, Ne, Ideal.span_singleton_eq_bot]; exact hϖ.ne_zero
  rw [ramificationIdx, ← Ideal.ramificationIdx'_eq_ramificationIdx 𝓂[K] 𝓂[L] hbot,
    hu, IsDiscreteValuationRing.addVal_def' u hϖL n]
  congr 1
  refine Ideal.ramificationIdx'_spec (by rw [hmap]) ?_
  rw [hmap]
  intro hle
  rw [hϖL.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_span_singleton, ← IsDiscreteValuationRing.addVal_le_iff_dvd,
    hϖL.addVal_pow, hϖL.addVal_pow] at hle
  norm_cast at hle
  omega

omit [FiniteDimensional K L] in
/-- `v_L(x) = e(L / K) v_K(x)` on integers, for Mathlib's `IsDiscreteValuationRing.addVal`. -/
-- blueprint: thm:addVal-algebraMap
theorem addVal_algebraMap_integer (x : 𝒪[K]) :
    IsDiscreteValuationRing.addVal 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] x) =
      ramificationIdx K L * IsDiscreteValuationRing.addVal 𝒪[K] x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have he : ramificationIdx K L ≠ 0 := by
    intro h0
    have := ramificationIdx_eq_addVal K L hϖ
    rw [h0, Nat.cast_zero, eq_comm, IsDiscreteValuationRing.addVal_eq_zero_iff] at this
    exact hϖ.not_isUnit ((isUnit_map_iff (algebraMap 𝒪[K] 𝒪[L]) ϖ).mp this)
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, IsDiscreteValuationRing.addVal_zero]
    rw [ENat.mul_top (by exact_mod_cast he)]
  obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
  rw [map_mul, map_pow, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
    ← ramificationIdx_eq_addVal K L hϖ, IsDiscreteValuationRing.addVal_uniformizer hϖ,
    IsDiscreteValuationRing.addVal_eq_zero_of_unit,
    show algebraMap 𝒪[K] 𝒪[L] v = ((Units.map (algebraMap 𝒪[K] 𝒪[L] : 𝒪[K] →* 𝒪[L]) v : 𝒪[L]ˣ) :
      𝒪[L]) from rfl, IsDiscreteValuationRing.addVal_eq_zero_of_unit]
  simp only [zero_add, nsmul_eq_mul, mul_one]
  ring

omit [FiniteDimensional K L] in
/-- Valuations in a finite extension: `v_L(x) = e(L / K) v_K(x)` for `x ∈ Kˣ`. -/
-- blueprint: thm:addVal-algebraMap
theorem addVal_algebraMap (x : Kˣ) :
    addVal L (Additive.ofMul (Units.map (algebraMap K L : K →* L) x)) =
      ramificationIdx K L * addVal K (Additive.ofMul x) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_div_eq K x
  have hinj := FaithfulSMul.algebraMap_injective 𝒪[K] 𝒪[L]
  have hL : ((algebraMap 𝒪[K] 𝒪[L] a : 𝒪[L]) : L) / (algebraMap 𝒪[K] 𝒪[L] b : 𝒪[L]) =
      (Units.map (algebraMap K L : K →* L) x : L) := by
    rw [Units.coe_map, ← hab, Valuation.HasExtension.val_algebraMap,
      Valuation.HasExtension.val_algebraMap]
    exact (map_div₀ (algebraMap K L) _ _).symm
  rw [addVal_div L ((map_ne_zero_iff _ hinj).mpr ha) ((map_ne_zero_iff _ hinj).mpr hb) _ hL,
    addVal_div K ha hb x hab, addVal_algebraMap_integer, addVal_algebraMap_integer,
    ENat.toNat_mul, ENat.toNat_mul, ENat.toNat_natCast]
  push_cast
  ring

omit [FiniteDimensional K L] in
/-- `𝓂[K] 𝒪[L] = 𝓂[L] ^ e(L / K)`. -/
-- blueprint: thm:isUnramified-iff
theorem map_maximalIdeal_eq_pow :
    (𝓂[K]).map (algebraMap 𝒪[K] 𝒪[L]) = 𝓂[L] ^ ramificationIdx K L := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨ϖL, hϖL⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have h0 : algebraMap 𝒪[K] 𝒪[L] ϖ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hϖ.ne_zero
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖL
  have he := ramificationIdx_eq_addVal K L hϖ
  rw [hu, IsDiscreteValuationRing.addVal_def' u hϖL n, Nat.cast_inj] at he
  rw [he, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hu,
    Ideal.span_singleton_mul_left_unit u.isUnit, hϖL.maximalIdeal_eq, Ideal.span_singleton_pow]

/-- `L / K` is unramified iff `e(L / K) = 1`. -/
-- blueprint: thm:isUnramified-iff
theorem isUnramified_iff_ramificationIdx_eq_one :
    IsUnramified K L ↔ ramificationIdx K L = 1 := by
  -- `𝒪[L]` is finite over `𝒪[K]`, so unramified means formally unramified; for the local
  -- homomorphism `𝒪[K] → 𝒪[L]` with finite (hence separable) residue extension, this means
  -- `𝓂[K] 𝒪[L] = 𝓂[L]`
  rw [IsUnramified]
  trans Algebra.FormallyUnramified 𝒪[K] 𝒪[L]
  · exact ⟨fun h => h.formallyUnramified, fun h => ⟨h, inferInstance⟩⟩
  rw [Algebra.FormallyUnramified.iff_map_maximalIdeal_eq, map_maximalIdeal_eq_pow]
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨inferInstance, by rw [h, pow_one]⟩⟩
  obtain ⟨ϖL, hϖL⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  rw [hϖL.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton,
    ← IsDiscreteValuationRing.addVal_eq_iff_associated, hϖL.addVal_pow,
    IsDiscreteValuationRing.addVal_uniformizer hϖL] at h
  simpa using h

/-- `L / K` is unramified iff `f(L / K) = [L : K]`. -/
-- blueprint: thm:isUnramified-iff
theorem isUnramified_iff_inertiaDeg_eq_finrank :
    IsUnramified K L ↔ inertiaDeg K L = finrank K L := by
  have hef := ramificationIdx_mul_inertiaDeg K L
  have hf : inertiaDeg K L ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hef
    exact finrank_pos.ne' hef.symm
  rw [isUnramified_iff_ramificationIdx_eq_one, ← hef]
  exact ⟨fun h => by rw [h, one_mul], fun h => (Nat.mul_eq_right hf).mp h.symm⟩

/-- The algebra maps of integers induced by valuative extensions `K → L → M` form a scalar
tower `𝒪[K] → 𝒪[L] → 𝒪[M]`. -/
-- blueprint: thm:ef-eq-n
instance _root_.ValuativeExtension.isScalarTower_integer (K L M : Type*) [Field K] [Field L]
    [Field M] [ValuativeRel K] [ValuativeRel L] [ValuativeRel M] [Algebra K L] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] [ValuativeExtension K L] [ValuativeExtension L M]
    [ValuativeExtension K M] : IsScalarTower 𝒪[K] 𝒪[L] 𝒪[M] :=
  IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply K L M x)

variable (M : Type) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M] [ValuativeExtension K M]
  [ValuativeExtension L M] [FiniteDimensional K M] [FiniteDimensional L M]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K L]
  [FiniteDimensional K M] in
/-- The ramification index is multiplicative in towers `K ⊆ L ⊆ M`. -/
-- blueprint: thm:ef-eq-n
theorem ramificationIdx_tower :
    ramificationIdx K M = ramificationIdx K L * ramificationIdx L M :=
  -- `𝒪[M]` is torsion-free, hence flat, over the DVR `𝒪[L]`; `𝓂[M]` lies over `𝓂[L]`
  Ideal.ramificationIdx_tower 𝓂[L] 𝓂[M]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K L]
  [FiniteDimensional K M] in
/-- The inertia degree is multiplicative in towers `K ⊆ L ⊆ M`. -/
-- blueprint: thm:ef-eq-n
theorem inertiaDeg_tower :
    inertiaDeg K M = inertiaDeg K L * inertiaDeg L M :=
  Ideal.inertiaDeg_tower 𝓂[L] 𝓂[M]

end FiniteExtension

end LocalField
