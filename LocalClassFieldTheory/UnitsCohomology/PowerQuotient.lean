/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Existence.Kummer
public import LocalClassFieldTheory.RepresentationTheory.IdempotentImage

/-!
# The Galois module `Lˣ / Lˣⁿ` up to idempotents

For `L / K` a finite Galois extension of nonarchimedean local fields with group `G`, `n` nonzero
in `L`, and `e ∈ ℤ[G]` with `e² ≡ e mod n`, the orders `#(e ·)` of the images of `e`
(`Representation.natCardRange`) on `Lˣ / Lˣⁿ`, on the `n`-th roots of unity, on `ℤ / n` and on
the `n`-reduction of the regular module `(𝒪_K / n)[G]` satisfy
`#e(Lˣ / Lˣⁿ) = #e(μ_n(L)) · #e(ℤ / n) · #e((𝒪_K / n)[G])`: in the Grothendieck group of
`(ℤ / n)[G]`-modules, `[Lˣ / Lˣⁿ] - [μ_n] = [ℤ / n] + [(𝒪_K / n)[G]]`.

## Main statements

* `LocalField.natCardRange_integerUnits_quotient`: `#e(𝒪_Lˣ / 𝒪_Lˣⁿ) = #e(μ_n) · #e(𝓂_L / n 𝓂_L)`.

## Implementation notes

The units are compared with the maximal ideal through `V₁ = 1 + nϖ𝒪_L` and
`V₂ = 1 + n²ϖ𝒪_L` (`ϖ` a uniformiser of `L`): the `n`-th power map is a bijection `V₁ ≅ V₂`
(Hensel's lemma, as in `LocalField.index_range_powMonoidHom_integerUnits`), and
`1 + nx ↦ x` identifies `V₁ / V₂` with `𝓂_L / n 𝓂_L`, `Gal(L/K)`-equivariantly. The finite
module `𝒪_Lˣ / V₂` then gives `#e(𝒪_Lˣ / n) = #e({x | xⁿ ∈ V₂} / V₂) = #e(μ_n) · #e(V₁ / V₂)`
(`Subrepresentation.natCardRange_subquotient_eq_of_finite`).

This file formalises the blueprint node `thm:units-mod-powers-idempotent` of chapter
`chap:poitou-tate`, an input of `thm:local-euler-poincare-wild-coprime`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.7

## Tags

local field, units, Galois module, Kummer theory
-/

@[expose] public section

open ValuativeRel Polynomial Representation Subrepresentation

namespace LocalField

section Hensel

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- **`n`-th powers of `1 + nϖ𝒪`**: if `nϖ ∣ u - 1`, then `n²ϖ ∣ uⁿ - 1`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem dvd_pow_sub_one_of_dvd_sub_one {n : ℕ} {ϖ u : 𝒪[F]} (hu : (n : 𝒪[F]) * ϖ ∣ u - 1) :
    (n : 𝒪[F]) * ((n : 𝒪[F]) * ϖ) ∣ u ^ n - 1 := by
  rcases n with _ | n
  · simp
  obtain ⟨y, hy⟩ := hu
  rw [sub_eq_iff_eq_add'.1 hy, one_add_mul_pow_succ]
  refine ⟨y + ϖ * (X ^ 2 * ∑ i ∈ Finset.range n,
    C (((n + 1).choose (i + 2) : 𝒪[F]) * ((((n + 1 : ℕ) : 𝒪[F]) * ϖ)) ^ i) * X ^ i).eval y, ?_⟩
  ring

/-- **Hensel's lemma for `n`-th roots in `1 + n²ϖ𝒪`**: for `n ≠ 0` in `F` and `ϖ` a uniformiser,
every `w ≡ 1 mod n²ϖ` is `(1 + nϖy)ⁿ` for some `y ∈ 𝒪[F]`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem exists_pow_eq_of_dvd_sub_one {n : ℕ} (hn : (n : F) ≠ 0) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
    {w : 𝒪[F]} (hw : (n : 𝒪[F]) * ((n : 𝒪[F]) * ϖ) ∣ w - 1) :
    ∃ y : 𝒪[F], (1 + (n : 𝒪[F]) * ϖ * y) ^ n = w := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
  set N : 𝒪[F] := ((n' + 1 : ℕ) : 𝒪[F])
  have hϖm : ϖ ∈ 𝓂[F] := (IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  set c : 𝒪[F] := N * ϖ with hcdef
  set h : 𝒪[F][X] := X ^ 2 * ∑ i ∈ Finset.range n',
    C (((n' + 1).choose (i + 2) : 𝒪[F]) * c ^ i) * X ^ i
  have hpow (y : 𝒪[F]) : (1 + c * y) ^ (n' + 1) = 1 + N * c * (y + ϖ * h.eval y) := by
    rw [one_add_mul_pow_succ, hcdef]
    ring
  obtain ⟨t, ht⟩ := hw
  obtain ⟨y, hy⟩ := IsAdicComplete.exists_eq_add_mul_eval 𝓂[F] h t (neg_mem hϖm)
  refine ⟨y, ?_⟩
  rw [hpow]
  linear_combination (N * c) * hy - ht

/-- **`n`-th powers are injective on `1 + nϖ𝒪`**: for `n ≠ 0` in `F` and `ϖ` a uniformiser, if
`nϖ ∣ u - 1` and `uⁿ = 1`, then `u = 1`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem eq_one_of_pow_eq_one_of_dvd_sub_one {n : ℕ} (hn : (n : F) ≠ 0) {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) {u : 𝒪[F]} (hu : (n : 𝒪[F]) * ϖ ∣ u - 1) (h1 : u ^ n = 1) : u = 1 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
  set N : 𝒪[F] := ((n' + 1 : ℕ) : 𝒪[F])
  have hN : N ≠ 0 := fun h => hn (by simpa [N] using congrArg Subtype.val h)
  have hϖm : ϖ ∈ 𝓂[F] := (IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  set c : 𝒪[F] := N * ϖ with hcdef
  have hc : c ≠ 0 := mul_ne_zero hN hϖ.ne_zero
  set h : 𝒪[F][X] := X ^ 2 * ∑ i ∈ Finset.range n',
    C (((n' + 1).choose (i + 2) : 𝒪[F]) * c ^ i) * X ^ i with hhdef
  have hpow (y : 𝒪[F]) : (1 + c * y) ^ (n' + 1) = 1 + N * c * (y + ϖ * h.eval y) := by
    rw [one_add_mul_pow_succ, hcdef]
    ring
  have hunit {a : 𝒪[F]} (ha : a ∈ 𝓂[F]) : IsUnit (1 + a) := by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-a)
      (by rwa [← IsLocalRing.mem_maximalIdeal, neg_mem_iff])
  obtain ⟨y, hy⟩ := hu
  rw [sub_eq_iff_eq_add'.1 hy, hpow, add_eq_left, mul_eq_zero] at h1
  have h2 := h1.resolve_left (mul_ne_zero hN hc)
  have h3 : y * (1 + ϖ * (y * (∑ i ∈ Finset.range n',
      C (((n' + 1).choose (i + 2) : 𝒪[F]) * c ^ i) * X ^ i).eval y)) = 0 := by
    rw [← h2, hhdef]
    simp only [eval_mul, eval_pow, eval_X]
    ring
  have hy0 : y = 0 := (mul_eq_zero.1 h3).resolve_right
    (hunit (Ideal.mul_mem_right _ _ hϖm)).ne_zero
  rw [sub_eq_iff_eq_add'.1 hy, hy0, mul_zero, add_zero]

end Hensel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

/-- Divisibility in `𝒪[L]` is `Gal(L/K)`-invariant: `σ` preserves the valuation. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem dvd_smul_of_dvd {a x : 𝒪[L]} (σ : Gal(L/K)) (h : a ∣ x) : a ∣ σ • x := by
  rcases eq_or_ne a 0 with rfl | -
  · rw [zero_dvd_iff] at h ⊢
    rw [h, smul_zero]
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, dvrAddVal_smul K L]
  exact IsDiscreteValuationRing.addVal_le_iff_dvd.2 h

/-- The underlying additive group of `LocalField.integerUnitsRep K L` is `Additive 𝒪[L]ˣ`. -/
-- blueprint: thm:units-mod-powers-idempotent
noncomputable def integerUnitsRepEquiv : integerUnitsRep K L ≃+ Additive 𝒪[L]ˣ :=
  AddEquiv.refl _

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- `σ ∈ Gal(L/K)` acts on `LocalField.integerUnitsRep K L` through its action on `𝒪[L]`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem coe_integerUnitsRepEquiv_ρ_apply (σ : Gal(L/K)) (u : integerUnitsRep K L) :
    ((Additive.toMul (integerUnitsRepEquiv K L ((integerUnitsRep K L).ρ σ u)) : 𝒪[L]ˣ) :
      𝒪[L]) = σ • ((Additive.toMul (integerUnitsRepEquiv K L u) : 𝒪[L]ˣ) : 𝒪[L]) :=
  rfl

/-- The subgroup `1 + a 𝒪[L]` of the units `𝒪[L]ˣ`, a subrepresentation of
`LocalField.integerUnitsRep K L`. -/
-- blueprint: thm:units-mod-powers-idempotent
noncomputable def unitsDvdSubrep (a : 𝒪[L]) : Subrepresentation (integerUnitsRep K L).ρ where
  toSubmodule := (Subgroup.toAddSubgroup
    (Units.map (Ideal.Quotient.mk (Ideal.span {a}) : 𝒪[L] →* 𝒪[L] ⧸ Ideal.span {a})).ker)
      |>.toIntSubmodule
  apply_mem_toSubmodule σ u hu := by
    have key : ∀ v w : 𝒪[L]ˣ, (w : 𝒪[L]) = σ • (v : 𝒪[L]) →
        Units.map (Ideal.Quotient.mk (Ideal.span {a}) : 𝒪[L] →* 𝒪[L] ⧸ Ideal.span {a}) v = 1 →
        Units.map (Ideal.Quotient.mk (Ideal.span {a}) : 𝒪[L] →* 𝒪[L] ⧸ Ideal.span {a}) w = 1 := by
      intro v w hw hv
      rw [Ideal.Quotient.units_map_mk_eq_one_iff, Ideal.mem_span_singleton] at hv ⊢
      rw [hw, ← smul_one σ, ← smul_sub]
      exact dvd_smul_of_dvd K L σ hv
    exact key _ _ rfl hu

/-- `u ∈ 1 + a 𝒪[L]` iff the image of `u` in `(𝒪[L] ⧸ a)ˣ` is `1` (the definition of
`LocalField.unitsDvdSubrep`). -/
-- blueprint: thm:units-mod-powers-idempotent
theorem mem_unitsDvdSubrep_iff_units_map_eq_one {a : 𝒪[L]} {u : integerUnitsRep K L} :
    u ∈ unitsDvdSubrep K L a ↔
      Units.map (Ideal.Quotient.mk (Ideal.span {a}) : 𝒪[L] →* 𝒪[L] ⧸ Ideal.span {a})
        (Additive.toMul (integerUnitsRepEquiv K L u)) = 1 :=
  Iff.rfl

/-- `u ∈ 1 + a 𝒪[L]` iff `a ∣ u - 1`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem mem_unitsDvdSubrep {a : 𝒪[L]} {u : integerUnitsRep K L} :
    u ∈ unitsDvdSubrep K L a ↔
      a ∣ ((Additive.toMul (integerUnitsRepEquiv K L u) : 𝒪[L]ˣ) : 𝒪[L]) - 1 := by
  rw [mem_unitsDvdSubrep_iff_units_map_eq_one, Ideal.Quotient.units_map_mk_eq_one_iff,
    Ideal.mem_span_singleton]

/-- The maximal ideal `𝓂[L]`, a subrepresentation of the Galois module `𝒪[L]`. -/
-- blueprint: thm:units-mod-powers-idempotent
noncomputable def maximalIdealSubrep :
    Subrepresentation (Representation.ofDistribMulAction ℤ Gal(L/K) 𝒪[L]) where
  toSubmodule := (𝓂[L]).restrictScalars ℤ
  apply_mem_toSubmodule σ x hx := by
    have h := smul_mem_maximalIdeal_pow K L σ (i := 1) (by rwa [pow_one])
    rwa [pow_one] at h

/-- `x ∈ 𝓂[L]` as a subrepresentation iff `x ∈ 𝓂[L]`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem mem_maximalIdealSubrep {x : 𝒪[L]} : x ∈ maximalIdealSubrep K L ↔ x ∈ 𝓂[L] :=
  Iff.rfl

/-- **The units modulo `n`-th powers, up to an idempotent**: for `n` nonzero in `L` and
`e ∈ ℤ[Gal(L/K)]` with `e² ≡ e mod n`, `#e(𝒪_Lˣ / 𝒪_Lˣⁿ) = #e(μ_n(L)) · #e(𝓂_L / n 𝓂_L)`.

With `ϖ` a uniformiser of `L`, `V₁ = 1 + nϖ𝒪_L` and `V₂ = 1 + n²ϖ𝒪_L`, the `n`-th power map is a
bijection `V₁ ≅ V₂` (`LocalField.exists_pow_eq_of_dvd_sub_one`,
`LocalField.eq_one_of_pow_eq_one_of_dvd_sub_one`), so in the finite module `F = 𝒪_Lˣ / V₂`,
`F / nF = 𝒪_Lˣ / 𝒪_Lˣⁿ` and `F[n] = μ_n V₁ / V₂`, an extension of `μ_n` by `V₁ / V₂`; then
`#e(F / nF) = #e(F[n])` (`Subrepresentation.natCardRange_subquotient_eq_of_finite`), and
`1 + nx ↦ x` identifies `V₁ / V₂` with `𝓂_L / n 𝓂_L`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem natCardRange_integerUnits_quotient {n : ℕ} (hn : (n : L) ≠ 0)
    {e : MonoidAlgebra ℤ Gal(L/K)} (he : ∃ c, e * e - e = (n : MonoidAlgebra ℤ Gal(L/K)) * c) :
    natCardRange ((⊤ : Subrepresentation (integerUnitsRep K L).ρ).subquotient
        ((⊤ : Subrepresentation (integerUnitsRep K L).ρ).nsmul n)) e =
      natCardRange
          (((⊥ : Subrepresentation (integerUnitsRep K L).ρ).comapNsmul n).subquotient ⊥) e *
        natCardRange ((maximalIdealSubrep K L).subquotient ((maximalIdealSubrep K L).nsmul n))
          e := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  set N : 𝒪[L] := (n : 𝒪[L])
  have hN : N ≠ 0 := fun h => hn (by simpa [N] using congrArg Subtype.val h)
  have hNϖ : N * ϖ ≠ 0 := mul_ne_zero hN hϖ.ne_zero
  have hϖm : ϖ ∈ 𝓂[L] := (IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  have hunit {a : 𝒪[L]} (ha : a ∈ 𝓂[L]) : IsUnit (1 + a) := by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-a)
      (by rwa [← IsLocalRing.mem_maximalIdeal, neg_mem_iff])
  set V₁ := unitsDvdSubrep K L (N * ϖ)
  set V₂ := unitsDvdSubrep K L (N * (N * ϖ))
  set μ := (⊥ : Subrepresentation (integerUnitsRep K L).ρ).comapNsmul n
  set E := integerUnitsRepEquiv K L
  have hval (u : integerUnitsRep K L) :
      ((Additive.toMul (E (n • u)) : 𝒪[L]ˣ) : 𝒪[L]) =
        ((Additive.toMul (E u) : 𝒪[L]ˣ) : 𝒪[L]) ^ n := by
    rw [map_nsmul, toMul_nsmul, Units.val_pow_eq_pow_val]
  have hE0 {u : integerUnitsRep K L} : u = 0 ↔ ((Additive.toMul (E u) : 𝒪[L]ˣ) : 𝒪[L]) = 1 := by
    rw [← E.map_eq_zero_iff, ← Additive.toMul.injective.eq_iff, toMul_zero, Units.ext_iff,
      Units.val_one]
  -- `n`-th powers map `V₁` bijectively onto `V₂`
  have hF1 {u : integerUnitsRep K L} (hu : u ∈ V₁) : n • u ∈ V₂ := by
    rw [mem_unitsDvdSubrep, hval]
    exact dvd_pow_sub_one_of_dvd_sub_one L ((mem_unitsDvdSubrep K L).1 hu)
  have hF2 {w : integerUnitsRep K L} (hw : w ∈ V₂) : ∃ u ∈ V₁, n • u = w := by
    obtain ⟨y, hy⟩ := exists_pow_eq_of_dvd_sub_one L hn hϖ ((mem_unitsDvdSubrep K L).1 hw)
    have hu := hunit (Ideal.mul_mem_right y _ (Ideal.mul_mem_left _ N hϖm))
    refine ⟨E.symm (Additive.ofMul hu.unit), (mem_unitsDvdSubrep K L).2 ⟨y, ?_⟩, ?_⟩
    · rw [AddEquiv.apply_symm_apply, toMul_ofMul, IsUnit.unit_spec]
      ring
    · apply E.injective
      apply Additive.toMul.injective
      apply Units.ext
      rw [hval, AddEquiv.apply_symm_apply, toMul_ofMul, IsUnit.unit_spec, hy]
  have hF3 {u : integerUnitsRep K L} (hu : u ∈ V₁) (h0 : n • u = 0) : u = 0 := by
    have h1 : ((Additive.toMul (E u) : 𝒪[L]ˣ) : 𝒪[L]) ^ n = 1 := by
      rw [← hval, hE0.1 h0]
    exact hE0.2 (eq_one_of_pow_eq_one_of_dvd_sub_one L hn hϖ ((mem_unitsDvdSubrep K L).1 hu) h1)
  have hF4 : V₂ ≤ V₁ := fun u hu =>
    (mem_unitsDvdSubrep K L).2 (dvd_trans (dvd_mul_left _ _) ((mem_unitsDvdSubrep K L).1 hu))
  -- `𝒪_Lˣ / V₂` is finite
  have hF5 : Finite ((⊤ : Subrepresentation (integerUnitsRep K L).ρ).toSubmodule ⧸
      V₂.toSubmodule.comap
        (⊤ : Subrepresentation (integerUnitsRep K L).ρ).toSubmodule.subtype) := by
    set I := Ideal.span {N * (N * ϖ)}
    have : Finite (𝒪[L] ⧸ I) := Nat.finite_of_card_ne_zero (by
      rw [IsDiscreteValuationRing.natCard_quotient_span_singleton (mul_ne_zero hN hNϖ)]
      exact pow_ne_zero _ Nat.card_pos.ne')
    let ψ := ((Units.map (Ideal.Quotient.mk I : 𝒪[L] →* 𝒪[L] ⧸ I)).toAdditive.comp
      (E.toAddMonoidHom.comp
        (⊤ : Subrepresentation (integerUnitsRep K L).ρ).toSubmodule.subtype.toAddMonoidHom))
      |>.toIntLinearMapOfModule
    refine Finite.of_injective _ (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ ψ
      (fun x hx => ?_) (fun x hx => ?_)))
    · rw [LinearMap.mem_ker, AddMonoidHom.toIntLinearMapOfModule_apply]
      have h := (mem_unitsDvdSubrep K L).1 hx
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.units_map_mk_eq_one_iff] at h
      exact congrArg Additive.ofMul h
    · rw [LinearMap.mem_ker, AddMonoidHom.toIntLinearMapOfModule_apply] at hx
      have h : Units.map (Ideal.Quotient.mk I : 𝒪[L] →* 𝒪[L] ⧸ I)
          (Additive.toMul (E (x : integerUnitsRep K L))) = 1 := congrArg Additive.toMul hx
      rw [Ideal.Quotient.units_map_mk_eq_one_iff, Ideal.mem_span_singleton] at h
      exact (mem_unitsDvdSubrep K L).2 h
  -- `V₂ ⊆ 𝒪_Lˣⁿ`, and `{x | xⁿ ∈ V₂} = V₁ μ_n`
  have hF6 : V₂ ⊔ (⊤ : Subrepresentation (integerUnitsRep K L).ρ).nsmul n =
      (⊤ : Subrepresentation (integerUnitsRep K L).ρ).nsmul n := by
    refine sup_eq_right.2 fun w hw => ?_
    obtain ⟨u, -, hu⟩ := hF2 hw
    exact mem_nsmul.2 ⟨u, Submodule.mem_top, hu⟩
  have hF8 {x : integerUnitsRep K L} (hx : x ∈ V₁ ⊔ μ) : n • x ∈ V₂ := by
    obtain ⟨u, hu, ζ, hζ, rfl⟩ := (Submodule.mem_sup (p := V₁.toSubmodule)
      (p' := μ.toSubmodule)).1 hx
    have hζ0 : n • ζ = 0 := (Submodule.mem_bot ℤ).1 (mem_comapNsmul.1 hζ)
    rw [smul_add, hζ0, add_zero]
    exact hF1 hu
  have hF7 : (⊤ : Subrepresentation (integerUnitsRep K L).ρ) ⊓ V₂.comapNsmul n = V₁ ⊔ μ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨u, hu, hux⟩ := hF2 (mem_comapNsmul.1 hx.2)
      refine (Submodule.mem_sup (p := V₁.toSubmodule) (p' := μ.toSubmodule)).2
        ⟨u, hu, x - u, mem_comapNsmul.2 ((Submodule.mem_bot ℤ).2 ?_), by abel⟩
      rw [smul_sub, hux, sub_self]
    · intro x hx
      exact ⟨Submodule.mem_top, mem_comapNsmul.2 (hF8 hx)⟩
  -- `μ_n ≅ V₁ μ_n / V₁`
  have hF9 : natCardRange (μ.subquotient ⊥) e = natCardRange ((V₁ ⊔ μ).subquotient V₁) e := by
    refine natCardRange_subquotient_eq_of_surjective μ ⊥
      ((V₁.toSubmodule.comap (V₁ ⊔ μ).toSubmodule.subtype).mkQ ∘ₗ
        Submodule.inclusion (le_sup_right : μ ≤ V₁ ⊔ μ))
      (fun σ x => ?_) (fun z => ?_) (fun x => ?_) e
    · exact (subquotient_apply_mk (V₁ ⊔ μ) V₁ σ (Submodule.inclusion le_sup_right x)).symm
    · induction z using Submodule.Quotient.induction_on with
      | H y =>
        obtain ⟨u, hu, ζ, hζ, hy⟩ := (Submodule.mem_sup (p := V₁.toSubmodule)
          (p' := μ.toSubmodule)).1 y.property
        refine ⟨⟨ζ, hζ⟩, ?_⟩
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
          Submodule.coe_inclusion]
        have : (ζ : integerUnitsRep K L) - y = -u := by
          rw [← hy]
          abel
        rw [this]
        exact V₁.toSubmodule.neg_mem hu
    · rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_inclusion]
      constructor
      · intro h
        exact (Submodule.mem_bot ℤ).2
          (hF3 h ((Submodule.mem_bot ℤ).1 (mem_comapNsmul.1 x.property)))
      · intro h
        rw [(Submodule.mem_bot ℤ).1 h]
        exact V₁.toSubmodule.zero_mem
  -- `V₁ / V₂ ≅ 𝓂_L / n 𝓂_L`, `1 + nϖy ↦ ϖy`
  have hF10 : natCardRange (V₁.subquotient V₂) e = natCardRange
      ((maximalIdealSubrep K L).subquotient ((maximalIdealSubrep K L).nsmul n)) e := by
    have hex (u : V₁.toSubmodule) : ∃ y : 𝒪[L],
        ((Additive.toMul (E u) : 𝒪[L]ˣ) : 𝒪[L]) - 1 = N * ϖ * y :=
      (mem_unitsDvdSubrep K L).1 u.property
    choose y hy using hex
    have hyu (u : V₁.toSubmodule) {z : 𝒪[L]}
        (hz : ((Additive.toMul (E u) : 𝒪[L]ˣ) : 𝒪[L]) - 1 = N * ϖ * z) : y u = z :=
      mul_left_cancel₀ hNϖ ((hy u).symm.trans hz)
    have hϖy (u : V₁.toSubmodule) : ϖ * y u ∈ (maximalIdealSubrep K L).toSubmodule :=
      (mem_maximalIdealSubrep K L).2 (Ideal.mul_mem_right _ _ hϖm)
    have hmemN {x : 𝒪[L]} :
        x ∈ ((maximalIdealSubrep K L).nsmul n).toSubmodule ↔ ∃ z ∈ 𝓂[L], N * z = x :=
      mem_nsmul.trans (exists_congr fun z => and_congr (mem_maximalIdealSubrep K L)
        (by rw [nsmul_eq_mul]))
    let f : V₁.toSubmodule →+ (maximalIdealSubrep K L).toSubmodule ⧸
        ((maximalIdealSubrep K L).nsmul n).toSubmodule.comap
          (maximalIdealSubrep K L).toSubmodule.subtype :=
      { toFun := fun u => Submodule.Quotient.mk ⟨ϖ * y u, hϖy u⟩
        map_zero' := by
          have h0 : y 0 = 0 := hyu 0 (by simp)
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
          simp only [Submodule.coe_subtype, h0, mul_zero]
          exact zero_mem _
        map_add' := fun u v => by
          have h : y (u + v) = y u + y v + N * ϖ * y u * y v := hyu (u + v) (by
            rw [Submodule.coe_add, map_add, toMul_add, Units.val_mul]
            linear_combination (((Additive.toMul (E v)) : 𝒪[L]ˣ) : 𝒪[L]) * hy u + (1 +
              N * ϖ * y u) * hy v)
          rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, Submodule.mem_comap]
          refine hmemN.2 ⟨ϖ * ϖ * y u * y v, Ideal.mul_mem_right _ _
            (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hϖm)), ?_⟩
          rw [Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_add]
          simp only [h]
          ring }
    refine natCardRange_subquotient_eq_of_surjective V₁ V₂
      ⟨⟨f, f.map_add⟩, fun r x => map_zsmul f r x⟩
      (fun σ u => ?_) (fun z => ?_) (fun u => ?_) e
    · -- equivariance: `ϖ y(σ u) = σ (ϖ y u)`
      refine Eq.trans ?_ (subquotient_apply_mk (maximalIdealSubrep K L) _ σ ⟨ϖ * y u, hϖy u⟩).symm
      refine congrArg Submodule.Quotient.mk (Subtype.ext (mul_left_cancel₀ hN ?_))
      have h1 := hy (V₁.toRepresentation σ u)
      have h2 : ((Additive.toMul (E (V₁.toRepresentation σ u : integerUnitsRep K L)) :
          𝒪[L]ˣ) : 𝒪[L]) = σ • ((Additive.toMul (E u) : 𝒪[L]ˣ) : 𝒪[L]) :=
        coe_integerUnitsRepEquiv_ρ_apply K L σ u
      have h3 : σ • (N * (ϖ * y u)) = N * (σ • (ϖ * y u)) := by
        rw [smul_mul', show σ • N = N from map_natCast (MulSemiringAction.toRingHom _ _ σ) n]
      exact (by rw [← h3, ← mul_assoc, ← h1, h2, ← mul_assoc, ← hy u, smul_sub, smul_one] :
        N * (ϖ * y (V₁.toRepresentation σ u)) = N * (σ • (ϖ * y u)))
    · -- surjectivity: `x ∈ 𝓂_L` is `ϖ t`, the image of `1 + n x`
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        have hx : (x : 𝒪[L]) ∈ 𝓂[L] := (mem_maximalIdealSubrep K L).1 x.property
        obtain ⟨t, ht⟩ : ϖ ∣ (x : 𝒪[L]) := by
          rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
        have hu := hunit (Ideal.mul_mem_left _ N hx)
        have hmem : E.symm (Additive.ofMul hu.unit) ∈ V₁ := (mem_unitsDvdSubrep K L).2
          ⟨t, by rw [AddEquiv.apply_symm_apply, toMul_ofMul, IsUnit.unit_spec, ht]; ring⟩
        refine ⟨⟨_, hmem⟩, ?_⟩
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        have hyt : y ⟨_, hmem⟩ = t := hyu ⟨_, hmem⟩ (by
          simp only [AddEquiv.apply_symm_apply, toMul_ofMul, IsUnit.unit_spec, ht]
          ring)
        exact (by rw [hyt, ht] : ϖ * y ⟨_, hmem⟩ = x)
    · -- the kernel is `V₂`
      refine (Submodule.Quotient.mk_eq_zero _).trans ?_
      simp only [Submodule.mem_comap, Submodule.coe_subtype]
      rw [hmemN, mem_unitsDvdSubrep, hy u]
      constructor
      · rintro ⟨z, hz, hzy⟩
        obtain ⟨t, rfl⟩ : ϖ ∣ z := by
          rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hz
        refine ⟨t, ?_⟩
        have : y u = N * t := mul_left_cancel₀ hϖ.ne_zero (by rw [← hzy]; ring)
        rw [this]
        ring
      · rintro ⟨t, ht⟩
        have : y u = N * t := mul_left_cancel₀ hNϖ (by rw [ht]; ring)
        exact ⟨ϖ * t, Ideal.mul_mem_right _ _ hϖm, by rw [this]; ring⟩
  -- assembly
  have h1 := natCardRange_subquotient_eq_of_finite (A := V₂)
    (C := (⊤ : Subrepresentation (integerUnitsRep K L).ρ)) (p := n) he
  rw [natCardRange_subquotient_congr rfl hF6, natCardRange_subquotient_congr hF7 rfl] at h1
  rw [h1, natCardRange_subquotient_eq_mul hF4 le_sup_left (fun x hx => hF8 hx) he, ← hF9, hF10]

/-! ### The valuation step: `Lˣ` and `𝒪_Lˣ` -/

/-- The underlying additive group of `Rep.ofAlgebraAutOnUnits K L` is `Additive Lˣ`. -/
-- blueprint: thm:units-mod-powers-idempotent
noncomputable def unitsAutRepEquiv : Rep.ofAlgebraAutOnUnits K L ≃+ Additive Lˣ :=
  AddEquiv.refl _

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel L]
  [ValuativeExtension K L] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K L] in
/-- `σ ∈ Gal(L/K)` acts on `Rep.ofAlgebraAutOnUnits K L` through its action on `L`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem unitsAutRepEquiv_ρ_apply (σ : Gal(L/K)) (x : Rep.ofAlgebraAutOnUnits K L) :
    Additive.toMul (unitsAutRepEquiv K L ((Rep.ofAlgebraAutOnUnits K L).ρ σ x)) =
      Units.map (σ : L →* L) (Additive.toMul (unitsAutRepEquiv K L x)) :=
  rfl

/-- The inclusion of the units `𝒪[L]ˣ → Lˣ`, as a map of the Galois modules. -/
-- blueprint: thm:units-mod-powers-idempotent
noncomputable def integerUnitsRepIncl : integerUnitsRep K L →+ Rep.ofAlgebraAutOnUnits K L :=
  (unitsAutRepEquiv K L).symm.toAddMonoidHom.comp
    ((Units.map (𝒪[L].subtype : 𝒪[L] →* L)).toAdditive.comp
      (integerUnitsRepEquiv K L).toAddMonoidHom)

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- `LocalField.integerUnitsRepIncl` maps a unit `u` of `𝒪[L]` to its image in `Lˣ`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem integerUnitsRepIncl_apply (u : integerUnitsRep K L) :
    integerUnitsRepIncl K L u = (unitsAutRepEquiv K L).symm (Additive.ofMul
      (Units.map (𝒪[L].subtype : 𝒪[L] →* L) (Additive.toMul (integerUnitsRepEquiv K L u)))) :=
  rfl

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The inclusion of the units into `Lˣ` is injective. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem integerUnitsRepIncl_injective : Function.Injective (integerUnitsRepIncl K L) := by
  intro u u' h
  apply (integerUnitsRepEquiv K L).injective
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  have := congrArg (fun x => ((Additive.toMul (unitsAutRepEquiv K L x) : Lˣ) : L)) h
  rw [integerUnitsRepIncl_apply, integerUnitsRepIncl_apply, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply] at this
  exact this

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The inclusion of the units into `Lˣ` is `Gal(L/K)`-equivariant. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem integerUnitsRepIncl_ρ_apply (σ : Gal(L/K)) (u : integerUnitsRep K L) :
    integerUnitsRepIncl K L ((integerUnitsRep K L).ρ σ u) =
      (Rep.ofAlgebraAutOnUnits K L).ρ σ (integerUnitsRepIncl K L u) :=
  rfl

/-- The valuation `v_L`, on the Galois module `Rep.ofAlgebraAutOnUnits K L`. -/
-- blueprint: thm:units-mod-powers-idempotent
noncomputable def unitsAutRepVal : Rep.ofAlgebraAutOnUnits K L →+ ℤ :=
  (addVal L).comp (unitsAutRepEquiv K L).toAddMonoidHom

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension K L]
  [FiniteDimensional K L] in
/-- `LocalField.unitsAutRepVal` is `v_L` through `LocalField.unitsAutRepEquiv`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem unitsAutRepVal_apply (x : Rep.ofAlgebraAutOnUnits K L) :
    unitsAutRepVal K L x = addVal L (unitsAutRepEquiv K L x) :=
  rfl

/-- `v_L` is `Gal(L/K)`-invariant. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem unitsAutRepVal_ρ_apply (σ : Gal(L/K)) (x : Rep.ofAlgebraAutOnUnits K L) :
    unitsAutRepVal K L ((Rep.ofAlgebraAutOnUnits K L).ρ σ x) = unitsAutRepVal K L x :=
  addVal_algEquiv K L σ (Additive.toMul (unitsAutRepEquiv K L x))

/-- An element of `Lˣ` of valuation `0` is a unit of `𝒪[L]`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem exists_integerUnitsRepIncl_eq {x : Rep.ofAlgebraAutOnUnits K L}
    (hx : unitsAutRepVal K L x = 0) : ∃ u, integerUnitsRepIncl K L u = x := by
  have hmem : unitsAutRepEquiv K L x ∈ (addVal L).ker := by
    rw [AddMonoidHom.mem_ker, ← unitsAutRepVal_apply]
    exact hx
  rw [ker_addVal] at hmem
  obtain ⟨w, hw⟩ := hmem
  refine ⟨(integerUnitsRepEquiv K L).symm (Additive.ofMul w), ?_⟩
  rw [integerUnitsRepIncl_apply, AddEquiv.apply_symm_apply, toMul_ofMul]
  apply (unitsAutRepEquiv K L).injective
  rw [AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  exact hw

/-- The units of `𝒪[L]` have valuation `0`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem unitsAutRepVal_integerUnitsRepIncl (u : integerUnitsRep K L) :
    unitsAutRepVal K L (integerUnitsRepIncl K L u) = 0 := by
  rw [unitsAutRepVal_apply, ← AddMonoidHom.mem_ker, ker_addVal, integerUnitsRepIncl_apply,
    AddEquiv.apply_symm_apply]
  exact ⟨Additive.toMul (integerUnitsRepEquiv K L u), rfl⟩

/-- The units `𝒪[L]ˣ ⊆ Lˣ`, a subrepresentation (the kernel of `v_L`). -/
-- blueprint: thm:units-mod-powers-idempotent
noncomputable def integerUnitsSubrep : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ where
  toSubmodule := (unitsAutRepVal K L).ker.toIntSubmodule
  apply_mem_toSubmodule σ x hx :=
    (by rw [unitsAutRepVal_ρ_apply]; exact hx :
      unitsAutRepVal K L ((Rep.ofAlgebraAutOnUnits K L).ρ σ x) = 0)

/-- `x ∈ 𝒪[L]ˣ ⊆ Lˣ` iff `v_L(x) = 0`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem mem_integerUnitsSubrep {x : Rep.ofAlgebraAutOnUnits K L} :
    x ∈ integerUnitsSubrep K L ↔ unitsAutRepVal K L x = 0 :=
  Iff.rfl

/-- **The valuation step**: for `n ≠ 0` and `e ∈ ℤ[Gal(L/K)]` with `e² ≡ e mod n`,
`#e(Lˣ / Lˣⁿ) = #e(𝒪_Lˣ / 𝒪_Lˣⁿ) · #e(ℤ / n)`: `v_L` gives `Lˣ / 𝒪_Lˣ Lˣⁿ ≅ ℤ / n` (trivial
action), and `𝒪_Lˣ ∩ Lˣⁿ = 𝒪_Lˣⁿ`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem natCardRange_units_quotient {n : ℕ} (hn : n ≠ 0) {e : MonoidAlgebra ℤ Gal(L/K)}
    (he : ∃ c, e * e - e = (n : MonoidAlgebra ℤ Gal(L/K)) * c) :
    natCardRange ((⊤ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).subquotient
        ((⊤ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).nsmul n)) e =
      natCardRange ((⊤ : Subrepresentation (integerUnitsRep K L).ρ).subquotient
          ((⊤ : Subrepresentation (integerUnitsRep K L).ρ).nsmul n)) e *
        natCardRange (Representation.trivial ℤ Gal(L/K) (ZMod n)) e := by
  set X := (⊤ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ)
  set U₀ := integerUnitsSubrep K L
  set ι := integerUnitsRepIncl K L
  set v := unitsAutRepVal K L
  have hvs : Function.Surjective v := fun k => by
    obtain ⟨y, hy⟩ := addVal_surjective L k
    exact ⟨(unitsAutRepEquiv K L).symm y, by
      rw [unitsAutRepVal_apply, AddEquiv.apply_symm_apply, hy]⟩
  -- `#e(Lˣ / n) = #e(Lˣ / 𝒪ˣ Lˣⁿ) · #e(𝒪ˣ Lˣⁿ / Lˣⁿ)`
  have h1 := natCardRange_subquotient_eq_mul (A := X.nsmul n) (B := U₀ ⊔ X.nsmul n) (C := X)
    le_sup_right le_top (fun x _ => mem_nsmul.2 ⟨x, Submodule.mem_top, rfl⟩) he
  -- `Lˣ / 𝒪ˣ Lˣⁿ ≅ ℤ / n`, through `v_L mod n`
  have h2 : natCardRange (X.subquotient (U₀ ⊔ X.nsmul n)) e =
      natCardRange (Representation.trivial ℤ Gal(L/K) (ZMod n)) e := by
    let f : X.toSubmodule →+ ZMod n :=
      (Int.castAddHom (ZMod n)).comp (v.comp X.toSubmodule.subtype.toAddMonoidHom)
    refine natCardRange_subquotient_eq_of_surjective X (U₀ ⊔ X.nsmul n)
      ⟨⟨f, f.map_add⟩, fun r x => map_zsmul f r x⟩ (fun σ x => ?_) (fun z => ?_) (fun x => ?_) e
    · rw [Representation.trivial_apply]
      exact congrArg (Int.cast : ℤ → ZMod n) (unitsAutRepVal_ρ_apply K L σ x)
    · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
      obtain ⟨x, hx⟩ := hvs k
      exact ⟨⟨x, Submodule.mem_top⟩, congrArg (Int.cast : ℤ → ZMod n) hx⟩
    · have hfx : f x = ((v x : ℤ) : ZMod n) := rfl
      have key : f x = 0 ↔ (x : Rep.ofAlgebraAutOnUnits K L) ∈ U₀ ⊔ X.nsmul n := by
        rw [hfx, ZMod.intCast_zmod_eq_zero_iff_dvd]
        constructor
        · rintro ⟨k, hk⟩
          obtain ⟨y, hy⟩ := hvs k
          refine (Submodule.mem_sup (p := U₀.toSubmodule) (p' := (X.nsmul n).toSubmodule)).2
            ⟨x - n • y, ?_, n • y, mem_nsmul.2 ⟨y, Submodule.mem_top, rfl⟩, by abel⟩
          exact (mem_integerUnitsSubrep K L).2
            (by rw [map_sub, map_nsmul, hy, hk, nsmul_eq_mul, sub_self])
        · intro hx
          obtain ⟨u, hu, w, hw, hx⟩ := (Submodule.mem_sup (p := U₀.toSubmodule)
            (p' := (X.nsmul n).toSubmodule)).1 hx
          obtain ⟨y, -, rfl⟩ := mem_nsmul.1 hw
          refine ⟨v y, ?_⟩
          rw [← hx, map_add, map_nsmul, (mem_integerUnitsSubrep K L).1 hu, zero_add,
            nsmul_eq_mul]
      exact key
  -- `𝒪ˣ Lˣⁿ / Lˣⁿ ≅ 𝒪ˣ / (𝒪ˣ ∩ Lˣⁿ)`
  have h3 : natCardRange (U₀.subquotient (X.nsmul n)) e =
      natCardRange ((U₀ ⊔ X.nsmul n).subquotient (X.nsmul n)) e := by
    refine natCardRange_subquotient_eq_of_surjective U₀ (X.nsmul n)
      (((X.nsmul n).toSubmodule.comap (U₀ ⊔ X.nsmul n).toSubmodule.subtype).mkQ ∘ₗ
        Submodule.inclusion (le_sup_left : U₀ ≤ U₀ ⊔ X.nsmul n))
      (fun σ x => ?_) (fun z => ?_) (fun x => ?_) e
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        subquotient_apply_mk]
      rfl
    · induction z using Submodule.Quotient.induction_on with
      | H y =>
        obtain ⟨u, hu, w, hw, hy⟩ := (Submodule.mem_sup (p := U₀.toSubmodule)
          (p' := (X.nsmul n).toSubmodule)).1 y.property
        refine ⟨⟨u, hu⟩, ?_⟩
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
          Submodule.coe_inclusion]
        have : (u : Rep.ofAlgebraAutOnUnits K L) - y = -w := by
          rw [← hy]
          abel
        rw [this]
        exact (X.nsmul n).toSubmodule.neg_mem hw
    · rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_inclusion]
      exact Iff.rfl
  -- `𝒪ˣ / (𝒪ˣ ∩ Lˣⁿ) ≅ 𝒪ˣ / 𝒪ˣⁿ`
  have h4 : natCardRange ((⊤ : Subrepresentation (integerUnitsRep K L).ρ).subquotient
      ((⊤ : Subrepresentation (integerUnitsRep K L).ρ).nsmul n)) e =
      natCardRange (U₀.subquotient (X.nsmul n)) e := by
    let f : (⊤ : Subrepresentation (integerUnitsRep K L).ρ).toSubmodule →+
        U₀.toSubmodule ⧸ (X.nsmul n).toSubmodule.comap U₀.toSubmodule.subtype :=
      { toFun := fun u => Submodule.Quotient.mk
          ⟨ι u.val, (mem_integerUnitsSubrep K L).2 (unitsAutRepVal_integerUnitsRepIncl K L u.val)⟩
        map_zero' := by
          rw [← Submodule.Quotient.mk_zero]
          exact congrArg Submodule.Quotient.mk
            (Subtype.ext (map_zero ι))
        map_add' := fun u u' => by
          rw [← Submodule.Quotient.mk_add]
          exact congrArg Submodule.Quotient.mk
            (Subtype.ext (map_add ι _ _)) }
    refine natCardRange_subquotient_eq_of_surjective _ _
      ⟨⟨f, f.map_add⟩, fun r x => map_zsmul f r x⟩ (fun σ x => ?_) (fun z => ?_) (fun u => ?_) e
    · exact (congrArg Submodule.Quotient.mk
        (Subtype.ext (integerUnitsRepIncl_ρ_apply K L σ x.val))).trans
          (subquotient_apply_mk U₀ (X.nsmul n) σ _).symm
    · induction z using Submodule.Quotient.induction_on with
      | H x =>
        obtain ⟨u, hu⟩ :=
          exists_integerUnitsRepIncl_eq K L ((mem_integerUnitsSubrep K L).1 x.property)
        exact ⟨⟨u, Submodule.mem_top⟩, congrArg Submodule.Quotient.mk (Subtype.ext hu)⟩
    · refine (Submodule.Quotient.mk_eq_zero _).trans ?_
      rw [Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · intro hu
        obtain ⟨y, -, hy⟩ := mem_nsmul.1 hu
        have hy0 : v y = 0 := by
          have h := congrArg v hy
          rw [map_nsmul, unitsAutRepVal_integerUnitsRepIncl, nsmul_eq_mul] at h
          exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hn)
        obtain ⟨w, rfl⟩ := exists_integerUnitsRepIncl_eq K L hy0
        refine mem_nsmul.2 ⟨w, Submodule.mem_top, ?_⟩
        apply integerUnitsRepIncl_injective K L
        rw [map_nsmul]
        exact hy
      · intro hu
        obtain ⟨w, -, hw⟩ := mem_nsmul.1 hu
        exact mem_nsmul.2 ⟨ι w, Submodule.mem_top, by rw [← map_nsmul, hw]⟩
  rw [h1, h2, ← h3, ← h4, mul_comm]

/-- **The `n`-torsion of `Lˣ` is that of `𝒪_Lˣ`**: `#e(μ_n(L)) = #e(μ_n(𝒪_L))`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem natCardRange_units_torsion {n : ℕ} (hn : n ≠ 0) (e : MonoidAlgebra ℤ Gal(L/K)) :
    natCardRange
        (((⊥ : Subrepresentation (integerUnitsRep K L).ρ).comapNsmul n).subquotient ⊥) e =
      natCardRange
        (((⊥ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).comapNsmul n).subquotient ⊥)
          e := by
  set ι := integerUnitsRepIncl K L
  set v := unitsAutRepVal K L
  have hmem (u : ((⊥ : Subrepresentation (integerUnitsRep K L).ρ).comapNsmul n).toSubmodule) :
      ι u.val ∈ ((⊥ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).comapNsmul n).toSubmodule
        := by
    refine mem_comapNsmul.2 ((Submodule.mem_bot ℤ).2 ?_)
    rw [← map_nsmul, (Submodule.mem_bot ℤ).1 (mem_comapNsmul.1 u.property), map_zero]
  let f : ((⊥ : Subrepresentation (integerUnitsRep K L).ρ).comapNsmul n).toSubmodule →+
      ((⊥ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).comapNsmul n).toSubmodule ⧸
        (⊥ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).toSubmodule.comap
          ((⊥ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).comapNsmul
            n).toSubmodule.subtype :=
    { toFun := fun u => Submodule.Quotient.mk ⟨ι u.val, hmem u⟩
      map_zero' := by
        rw [← Submodule.Quotient.mk_zero]
        exact congrArg Submodule.Quotient.mk
          (Subtype.ext (map_zero ι))
      map_add' := fun u u' => by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk
          (Subtype.ext (map_add ι _ _)) }
  refine natCardRange_subquotient_eq_of_surjective _ _
    ⟨⟨f, f.map_add⟩, fun r x => map_zsmul f r x⟩ (fun σ x => ?_) (fun z => ?_) (fun u => ?_) e
  · exact (congrArg Submodule.Quotient.mk
      (Subtype.ext (integerUnitsRepIncl_ρ_apply K L σ x.val))).trans
        (subquotient_apply_mk _ ⊥ σ _).symm
  · induction z using Submodule.Quotient.induction_on with
    | H x =>
      have hx0 : n • (x : Rep.ofAlgebraAutOnUnits K L) = 0 :=
        (Submodule.mem_bot ℤ).1 (mem_comapNsmul.1 x.property)
      have hv : v x = 0 := by
        have h := congrArg v hx0
        rw [map_nsmul, map_zero, nsmul_eq_mul] at h
        exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hn)
      obtain ⟨u, hu⟩ := exists_integerUnitsRepIncl_eq K L hv
      have hu0 : u ∈ (⊥ : Subrepresentation (integerUnitsRep K L).ρ).comapNsmul n := by
        refine mem_comapNsmul.2 ((Submodule.mem_bot ℤ).2 (integerUnitsRepIncl_injective K L ?_))
        rw [map_nsmul, hu, hx0, map_zero]
      exact ⟨⟨u, hu0⟩, congrArg Submodule.Quotient.mk (Subtype.ext hu)⟩
  · refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    have key : ι u.val = 0 ↔ u.val = 0 :=
      ⟨fun h => integerUnitsRepIncl_injective K L (by rw [h, map_zero]),
        fun h => by rw [h, map_zero]⟩
    exact key

/-! ### The normal basis lattice -/

/-- **Clearing denominators into the maximal ideal**: every `y ∈ L` has a multiple `t y`,
`0 ≠ t ∈ 𝒪[K]`, in `𝓂[L]`. Writing `y = a / s` with `a, s ∈ 𝒪[L]`, take `t = ϖ_K^(v_L(s) + 1)`:
the image of `ϖ_K` lies in `𝓂[L]`, so `s ∣ ϖ_K^(v_L(s))` in `𝒪[L]`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem exists_algebraMap_mul_mem_maximalIdeal (y : L) :
    ∃ t : 𝒪[K], t ≠ 0 ∧ ∃ z ∈ 𝓂[L], (z : L) = algebraMap K L t * y := by
  obtain ⟨a, s, hs, hy⟩ := IsFractionRing.div_surjective (A := 𝒪[L]) y
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨ϖL, hϖL⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  set π := algebraMap 𝒪[K] 𝒪[L] ϖ
  have he : ramificationIdx K L ≠ 0 := by
    intro h
    have h' := ramificationIdx_mul_inertiaDeg K L
    rw [h, zero_mul] at h'
    exact Module.finrank_pos.ne' h'.symm
  have hπ : π ∈ 𝓂[L] := by
    have h1 : π ∈ (𝓂[K]).map (algebraMap 𝒪[K] 𝒪[L]) :=
      Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit)
    rw [map_maximalIdeal_eq_pow] at h1
    exact Ideal.pow_le_self he h1
  set k := (IsDiscreteValuationRing.addVal 𝒪[L] s).toNat
  have hk : IsDiscreteValuationRing.addVal 𝒪[L] s = k :=
    (ENat.natCast_toNat (by rwa [Ne, IsDiscreteValuationRing.addVal_eq_top_iff])).symm
  have hπ1 : 1 ≤ IsDiscreteValuationRing.addVal 𝒪[L] π := by
    rw [← IsDiscreteValuationRing.addVal_uniformizer hϖL, IsDiscreteValuationRing.addVal_le_iff_dvd]
    rwa [hϖL.maximalIdeal_eq, Ideal.mem_span_singleton] at hπ
  have hdvd : s ∣ π ^ k := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow, hk]
    calc (k : ℕ∞) = k • (1 : ℕ∞) := by simp
      _ ≤ k • IsDiscreteValuationRing.addVal 𝒪[L] π := nsmul_le_nsmul_right hπ1 k
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨ϖ ^ (k + 1), pow_ne_zero _ hϖ.ne_zero, π * w * a,
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hπ), ?_⟩
  have h1 : algebraMap K L ((ϖ ^ (k + 1) : 𝒪[K]) : K) = ((π ^ (k + 1) : 𝒪[L]) : L) := by
    simp [π]
  have hsL : ((s : 𝒪[L]) : L) ≠ 0 := by simpa using hs0
  have hal (x : 𝒪[L]) : algebraMap 𝒪[L] L x = (x : L) := rfl
  rw [h1, pow_succ', hw, ← hy, hal, hal]
  simp only [Subring.coe_mul]
  field_simp

/-- **The maximal ideal modulo `n`, up to an idempotent, is free**: for `L / K` Galois, `n ≠ 0`
in `K` and `e ∈ ℤ[Gal(L/K)]` with `e² ≡ e mod n`, `#e(𝓂_L / n 𝓂_L) = #e((𝒪_K / n)[G])`. A
normal basis element `θ ∈ 𝓂_L` (`IsGalois.normalBasis`, scaled by
`LocalField.exists_algebraMap_mul_mem_maximalIdeal`) spans a lattice `M = 𝒪_K[G] θ ≅ 𝒪_K[G]` of
finite index in `𝓂_L` (`LocalField.exists_mul_repr_mem_integer`), and in the finite module
`F = 𝓂_L / nM`, `F / nF = 𝓂_L / n 𝓂_L` and `F[n] = M / nM`
(`Subrepresentation.natCardRange_subquotient_eq_of_finite`). -/
-- blueprint: thm:units-mod-powers-idempotent
theorem natCardRange_maximalIdeal_quotient [IsGalois K L] {n : ℕ} (hn : (n : K) ≠ 0)
    {e : MonoidAlgebra ℤ Gal(L/K)} (he : ∃ c, e * e - e = (n : MonoidAlgebra ℤ Gal(L/K)) * c) :
    natCardRange ((maximalIdealSubrep K L).subquotient ((maximalIdealSubrep K L).nsmul n)) e =
      natCardRange (funLeft ℤ Gal(L/K) (𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])})) e := by
  classical
  set 𝔪 := maximalIdealSubrep K L
  -- a normal basis element `θ ∈ 𝓂[L]`
  set b := IsGalois.normalBasis K L
  obtain ⟨t₀, ht₀, θ, hθ, hθt⟩ := exists_algebraMap_mul_mem_maximalIdeal K L (b 1)
  have ht₀K : (t₀ : K) ≠ 0 := by simpa using ht₀
  set bθ := b.unitsSMul (fun _ => Units.mk0 (t₀ : K) ht₀K)
  have hbθ (σ : Gal(L/K)) : bθ σ = ((σ • θ : 𝒪[L]) : L) := by
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, IsGalois.normalBasis_apply,
      Algebra.smul_def]
    exact (by rw [hθt, map_mul, AlgEquiv.commutes] :
      algebraMap K L (t₀ : K) * σ (b 1) = σ (θ : L)).trans rfl
  have hσθ (σ : Gal(L/K)) : σ • θ ∈ 𝓂[L] :=
    (mem_maximalIdealSubrep K L).1 (𝔪.apply_mem_toSubmodule σ ((mem_maximalIdealSubrep K L).2 hθ))
  have hcoe (τ : Gal(L/K)) (y : 𝒪[L]) : ((τ • y : 𝒪[L]) : L) = τ (y : L) := rfl
  have hcomm (τ : Gal(L/K)) (c : 𝒪[K]) (y : 𝒪[L]) : τ • (c • y) = c • (τ • y) :=
    Subtype.ext (by simp [hcoe, Algebra.smul_def])
  -- `Φ : 𝒪_K[G] → 𝒪_L`, `a ↦ ∑ a_σ σ θ`
  let Φ : (Gal(L/K) → 𝒪[K]) →+ 𝒪[L] :=
    { toFun := fun a => ∑ σ, a σ • (σ • θ)
      map_zero' := by simp
      map_add' := fun a a' => by simp [add_smul, Finset.sum_add_distrib] }
  have hΦ (a : Gal(L/K) → 𝒪[K]) : Φ a = ∑ σ, a σ • (σ • θ) := rfl
  have hΦL (a : Gal(L/K) → 𝒪[K]) : ((Φ a : 𝒪[L]) : L) = ∑ σ, ((a σ : 𝒪[K]) : K) • bθ σ := by
    rw [hΦ]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hbθ, Algebra.smul_def]
  have hΦinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h := Fintype.linearIndependent_iff.1 bθ.linearIndependent (fun σ => ((a σ : 𝒪[K]) : K))
      (by rw [← hΦL, ha]; rfl)
    funext σ
    exact Subtype.ext (h σ)
  have hΦeq (τ : Gal(L/K)) (a : Gal(L/K) → 𝒪[K]) :
      Φ (funLeft ℤ Gal(L/K) 𝒪[K] τ a) = τ • Φ a := by
    rw [hΦ, hΦ, Finset.smul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft τ) (fun ρ => a ρ • ((τ * ρ) • θ)) _
      fun ρ => ?_).symm.trans (Finset.sum_congr rfl fun ρ _ => ?_)
    · rw [Equiv.coe_mulLeft, funLeft_apply, inv_mul_cancel_left]
    · rw [hcomm, mul_smul]
  -- the lattice `M = Φ(𝒪_K[G]) ⊆ 𝓂_L`
  let M : Subrepresentation (Representation.ofDistribMulAction ℤ Gal(L/K) 𝒪[L]) :=
    { toSubmodule := Φ.range.toIntSubmodule
      apply_mem_toSubmodule := fun τ x hx => by
        obtain ⟨a, rfl⟩ := hx
        exact ⟨funLeft ℤ Gal(L/K) 𝒪[K] τ a, hΦeq τ a⟩ }
  have hM𝔪 : M ≤ 𝔪 := by
    rintro _ ⟨a, rfl⟩
    rw [hΦ, mem_maximalIdealSubrep]
    exact Ideal.sum_mem _ fun σ _ => by
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (hσθ σ)
  -- `t₁ 𝒪_L ⊆ M` for some `t₁ ≠ 0` in `𝒪_K`
  obtain ⟨t₁, ht₁, ht₁M⟩ : ∃ t₁ : 𝒪[K], t₁ ≠ 0 ∧ ∀ x : 𝒪[L], t₁ • x ∈ M := by
    obtain ⟨c, hc0, hc⟩ := exists_mul_repr_mem_integer K L bθ
    obtain ⟨a', s', hs', hcs⟩ := IsFractionRing.div_surjective (A := 𝒪[K]) c
    have hs'0 : s' ≠ 0 := nonZeroDivisors.ne_zero hs'
    have hal (x : 𝒪[K]) : algebraMap 𝒪[K] K x = (x : K) := rfl
    rw [hal, hal] at hcs
    have hs'K : (s' : K) ≠ 0 := by simpa using hs'0
    have ha' : (a' : K) = (s' : K) * c := by
      rw [← hcs]
      field_simp
    refine ⟨a', fun h => hc0 ?_, fun x => ⟨fun σ => ⟨(a' : K) * bθ.repr x σ, ?_⟩, ?_⟩⟩
    · rw [← hcs, h]
      simp
    · rw [ha', mul_assoc]
      exact Subring.mul_mem _ s'.property (hc x x.property σ)
    · apply Subtype.ext
      have hx : ((a' • x : 𝒪[L]) : L) = (a' : K) • (x : L) := by simp [Algebra.smul_def]
      rw [hΦL, hx]
      conv_rhs => rw [← bθ.sum_repr (x : L), Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [smul_smul]
  have ht₁K : (t₁ : K) ≠ 0 := by simpa using ht₁
  -- `𝓂_L / nM` is finite
  set s₁ : 𝒪[L] := (n : 𝒪[L]) * algebraMap 𝒪[K] 𝒪[L] t₁
  have hs₁ : s₁ ≠ 0 := by
    refine mul_ne_zero (fun h => hn ?_) (fun h => ht₁K ?_)
    · have h' := congrArg (fun z : 𝒪[L] => (z : L)) h
      simp only [Subring.coe_natCast, ZeroMemClass.coe_zero] at h'
      exact (map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective).1
        (by rw [map_natCast]; exact h')
    · have h' := congrArg (fun z : 𝒪[L] => (z : L)) h
      simp only [ZeroMemClass.coe_zero] at h'
      have h'' : algebraMap K L (t₁ : K) = 0 := by simpa using h'
      exact (map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective).1 h''
  have hs₁M (x : 𝒪[L]) : s₁ * x ∈ M.nsmul n := by
    refine mem_nsmul.2 ⟨t₁ • x, ht₁M x, ?_⟩
    rw [nsmul_eq_mul, Algebra.smul_def, ← mul_assoc]
  have hnL : (n : 𝒪[L]) ≠ 0 := (mul_ne_zero_iff.1 hs₁).1
  have hfin : Finite (𝔪.toSubmodule ⧸ (M.nsmul n).toSubmodule.comap 𝔪.toSubmodule.subtype) := by
    set I := Ideal.span {s₁}
    have : Finite (𝒪[L] ⧸ I) := Nat.finite_of_card_ne_zero (by
      rw [IsDiscreteValuationRing.natCard_quotient_span_singleton hs₁]
      exact pow_ne_zero _ Nat.card_pos.ne')
    have : Finite (𝒪[L] ⧸ I.restrictScalars ℤ) :=
      Finite.of_equiv _ (Submodule.Quotient.restrictScalarsEquiv ℤ I).symm.toEquiv
    let φ := (I.restrictScalars ℤ).mkQ ∘ₗ 𝔪.toSubmodule.subtype
    have : Finite (𝔪.toSubmodule ⧸ LinearMap.ker φ) :=
      Finite.of_equiv _ φ.quotKerEquivRange.symm.toEquiv
    have hker : LinearMap.ker φ ≤ (M.nsmul n).toSubmodule.comap 𝔪.toSubmodule.subtype := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.coe_subtype] at hx
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx
      rw [Submodule.mem_comap, Submodule.coe_subtype, ← hy, mul_comm]
      exact hs₁M y
    exact Finite.of_surjective (Submodule.factor hker) fun z => by
      induction z using Submodule.Quotient.induction_on with
      | H y => exact ⟨Submodule.Quotient.mk y, rfl⟩
  -- `#e(𝓂_L / n 𝓂_L) = #e(M / nM)`
  have h1 := natCardRange_subquotient_eq_of_finite (A := M.nsmul n) (C := 𝔪) (p := n) he
  have hsup : M.nsmul n ⊔ 𝔪.nsmul n = 𝔪.nsmul n := sup_eq_right.2 fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_nsmul.1 hx
    exact mem_nsmul.2 ⟨y, hM𝔪 hy, rfl⟩
  have hinf : 𝔪 ⊓ (M.nsmul n).comapNsmul n = M := by
    apply le_antisymm
    · rintro x ⟨-, hx⟩
      obtain ⟨y, hy, hxy⟩ := mem_nsmul.1 (mem_comapNsmul.1 hx)
      have hyx : y = x := by
        rw [nsmul_eq_mul, nsmul_eq_mul] at hxy
        exact mul_left_cancel₀ hnL hxy
      rw [← hyx]
      exact hy
    · intro x hx
      exact ⟨hM𝔪 hx, mem_comapNsmul.2 (mem_nsmul.2 ⟨x, hx, rfl⟩)⟩
  rw [natCardRange_subquotient_congr rfl hsup, natCardRange_subquotient_congr hinf rfl] at h1
  rw [h1]
  -- `M / nM ≅ (𝒪_K / n)[G]` through the coordinates
  have hgex (m : M.toSubmodule) : ∃ a, Φ a = m := m.property
  choose g hg using hgex
  have hgΦ (a : Gal(L/K) → 𝒪[K]) (m : M.toSubmodule) (h : Φ a = m) : g m = a :=
    hΦinj ((hg m).trans h.symm)
  let f : M.toSubmodule →+ (Gal(L/K) → 𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])}) :=
    { toFun := fun m σ => Ideal.Quotient.mk _ (g m σ)
      map_zero' := by
        funext σ
        rw [hgΦ 0 0 (map_zero Φ)]
        simp
      map_add' := fun m m' => by
        funext σ
        rw [hgΦ (g m + g m') (m + m') (by rw [map_add, hg, hg]; rfl)]
        simp }
  refine natCardRange_subquotient_eq_of_surjective M (M.nsmul n)
    ⟨⟨f, f.map_add⟩, fun r x => map_zsmul f r x⟩ (fun τ m => ?_) (fun h => ?_) (fun m => ?_) e
  · have hτ : g (M.toRepresentation τ m) = funLeft ℤ Gal(L/K) 𝒪[K] τ (g m) :=
      hgΦ _ _ (by rw [hΦeq, hg]; rfl)
    funext σ
    have h := congrFun hτ σ
    rw [funLeft_apply] at h
    rw [funLeft_apply]
    exact congrArg (Ideal.Quotient.mk _) h
  · choose a ha using fun σ => Ideal.Quotient.mk_surjective (h σ)
    refine ⟨⟨Φ a, a, rfl⟩, funext fun σ => ?_⟩
    exact (congrArg (Ideal.Quotient.mk _) (congrFun (hgΦ a ⟨Φ a, a, rfl⟩ rfl) σ)).trans (ha σ)
  · have key : f m = 0 ↔ (m : 𝒪[L]) ∈ M.nsmul n := by
      constructor
      · intro hm
        have hdvd (σ : Gal(L/K)) : (n : 𝒪[K]) ∣ g m σ := by
          have h' : Ideal.Quotient.mk (Ideal.span {(n : 𝒪[K])}) (g m σ) = 0 := congrFun hm σ
          rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h'
        choose a' ha' using hdvd
        refine mem_nsmul.2 ⟨Φ a', ⟨a', rfl⟩, ?_⟩
        rw [← map_nsmul, ← hg m]
        congr 1
        funext σ
        rw [Pi.smul_apply, ha', nsmul_eq_mul]
      · intro hm
        obtain ⟨y, ⟨a', rfl⟩, hy⟩ := mem_nsmul.1 hm
        have hgm : g m = n • a' := hgΦ _ _ (by rw [map_nsmul, hy])
        funext σ
        have h' : Ideal.Quotient.mk (Ideal.span {(n : 𝒪[K])}) (g m σ) = 0 := by
          rw [hgm, Pi.smul_apply, nsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton]
          exact dvd_mul_right _ _
        exact h'
    exact key

/-- **The Galois module `Lˣ / Lˣⁿ` up to an idempotent**: for `L / K` a finite Galois extension
of nonarchimedean local fields, `n` nonzero in `K` and `e ∈ ℤ[Gal(L/K)]` with `e² ≡ e mod n`,
`#e(Lˣ / Lˣⁿ) = #e(μ_n(L)) · #e(ℤ / n) · #e((𝒪_K / n)[G])`; in the Grothendieck group of
`(ℤ / n)[G]`-modules, `[Lˣ / Lˣⁿ] - [μ_n] = [ℤ / n] + [(𝒪_K / n)[G]]` (Serre, *Galois
Cohomology* II.5.7). It assembles `LocalField.natCardRange_units_quotient`,
`LocalField.natCardRange_units_torsion`, `LocalField.natCardRange_integerUnits_quotient` and
`LocalField.natCardRange_maximalIdeal_quotient`. -/
-- blueprint: thm:units-mod-powers-idempotent
theorem natCardRange_units_quotient_eq [IsGalois K L] {n : ℕ} (hn : (n : K) ≠ 0)
    {e : MonoidAlgebra ℤ Gal(L/K)} (he : ∃ c, e * e - e = (n : MonoidAlgebra ℤ Gal(L/K)) * c) :
    natCardRange ((⊤ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).subquotient
        ((⊤ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).nsmul n)) e =
      natCardRange
          (((⊥ : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ).comapNsmul n).subquotient ⊥)
          e *
        natCardRange (Representation.trivial ℤ Gal(L/K) (ZMod n)) e *
        natCardRange (funLeft ℤ Gal(L/K) (𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])})) e := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (_root_.map_ne_zero _).2 hn
  rw [natCardRange_units_quotient K L hn0 he, natCardRange_integerUnits_quotient K L hnL he,
    natCardRange_units_torsion K L hn0, natCardRange_maximalIdeal_quotient K L hn he]
  ring

end LocalField
