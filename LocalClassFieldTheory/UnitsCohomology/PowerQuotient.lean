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

This file formalises part of the blueprint node `thm:local-euler-poincare-wild-coprime` of
chapter `chap:poitou-tate`.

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
-- blueprint: thm:local-euler-poincare-wild-coprime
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
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem exists_pow_eq_of_dvd_sub_one {n : ℕ} (hn : (n : F) ≠ 0) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
    {w : 𝒪[F]} (hw : (n : 𝒪[F]) * ((n : 𝒪[F]) * ϖ) ∣ w - 1) :
    ∃ y : 𝒪[F], (1 + (n : 𝒪[F]) * ϖ * y) ^ n = w := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
  set N : 𝒪[F] := ((n' + 1 : ℕ) : 𝒪[F])
  have hϖm : ϖ ∈ 𝓂[F] := (IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  set c : 𝒪[F] := N * ϖ with hcdef
  set h : 𝒪[F][X] := X ^ 2 * ∑ i ∈ Finset.range n',
    C (((n' + 1).choose (i + 2) : 𝒪[F]) * c ^ i) * X ^ i with hhdef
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
-- blueprint: thm:local-euler-poincare-wild-coprime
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
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem dvd_smul_of_dvd {a x : 𝒪[L]} (σ : Gal(L/K)) (h : a ∣ x) : a ∣ σ • x := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_dvd_iff] at h ⊢
    rw [h, smul_zero]
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, dvrAddVal_smul K L]
  exact IsDiscreteValuationRing.addVal_le_iff_dvd.2 h

/-- The underlying additive group of `LocalField.integerUnitsRep K L` is `Additive 𝒪[L]ˣ`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def integerUnitsRepEquiv : integerUnitsRep K L ≃+ Additive 𝒪[L]ˣ :=
  AddEquiv.refl _

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- `σ ∈ Gal(L/K)` acts on `LocalField.integerUnitsRep K L` through its action on `𝒪[L]`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coe_integerUnitsRepEquiv_ρ_apply (σ : Gal(L/K)) (u : integerUnitsRep K L) :
    ((Additive.toMul (integerUnitsRepEquiv K L ((integerUnitsRep K L).ρ σ u)) : 𝒪[L]ˣ) :
      𝒪[L]) = σ • ((Additive.toMul (integerUnitsRepEquiv K L u) : 𝒪[L]ˣ) : 𝒪[L]) :=
  rfl

/-- The subgroup `1 + a 𝒪[L]` of the units `𝒪[L]ˣ`, a subrepresentation of
`LocalField.integerUnitsRep K L`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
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

/-- `u ∈ 1 + a 𝒪[L]` iff `a ∣ u - 1`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem mem_unitsDvdSubrep {a : 𝒪[L]} {u : integerUnitsRep K L} :
    u ∈ unitsDvdSubrep K L a ↔
      a ∣ ((Additive.toMul (integerUnitsRepEquiv K L u) : 𝒪[L]ˣ) : 𝒪[L]) - 1 := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.units_map_mk_eq_one_iff]
  rfl

/-- The maximal ideal `𝓂[L]`, a subrepresentation of the Galois module `𝒪[L]`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def maximalIdealSubrep :
    Subrepresentation (Representation.ofDistribMulAction ℤ Gal(L/K) 𝒪[L]) where
  toSubmodule := (𝓂[L]).restrictScalars ℤ
  apply_mem_toSubmodule σ x hx := by
    have h := smul_mem_maximalIdeal_pow K L σ (i := 1) (by rwa [pow_one])
    rwa [pow_one] at h

/-- `x ∈ 𝓂[L]` as a subrepresentation iff `x ∈ 𝓂[L]`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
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
-- blueprint: thm:local-euler-poincare-wild-coprime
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
    · rw [LinearMap.mem_ker]
      have h := (mem_unitsDvdSubrep K L).1 hx
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.units_map_mk_eq_one_iff] at h
      exact congrArg Additive.ofMul h
    · rw [LinearMap.mem_ker] at hx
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
      (fun σ x => rfl) (fun z => ?_) (fun x => ?_) e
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
      Ideal.mul_mem_right _ _ hϖm
    have hmemN {x : 𝒪[L]} :
        x ∈ ((maximalIdealSubrep K L).nsmul n).toSubmodule ↔ ∃ z ∈ 𝓂[L], N * z = x :=
      mem_nsmul.trans (by simp only [mem_maximalIdealSubrep, nsmul_eq_mul]; rfl)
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
        obtain ⟨t, ht⟩ : ϖ ∣ (x : 𝒪[L]) := by
          have hx : (x : 𝒪[L]) ∈ 𝓂[L] := x.property
          rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
        have hu := hunit (Ideal.mul_mem_left _ N (x.property : (x : 𝒪[L]) ∈ 𝓂[L]))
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
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def unitsAutRepEquiv : Rep.ofAlgebraAutOnUnits K L ≃+ Additive Lˣ :=
  AddEquiv.refl _

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel L]
  [ValuativeExtension K L] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K L] in
/-- `σ ∈ Gal(L/K)` acts on `Rep.ofAlgebraAutOnUnits K L` through its action on `L`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem unitsAutRepEquiv_ρ_apply (σ : Gal(L/K)) (x : Rep.ofAlgebraAutOnUnits K L) :
    Additive.toMul (unitsAutRepEquiv K L ((Rep.ofAlgebraAutOnUnits K L).ρ σ x)) =
      Units.map (σ : L →* L) (Additive.toMul (unitsAutRepEquiv K L x)) :=
  rfl

/-- The inclusion of the units `𝒪[L]ˣ → Lˣ`, as a map of the Galois modules. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def integerUnitsRepIncl : integerUnitsRep K L →+ Rep.ofAlgebraAutOnUnits K L :=
  (unitsAutRepEquiv K L).symm.toAddMonoidHom.comp
    ((Units.map (𝒪[L].subtype : 𝒪[L] →* L)).toAdditive.comp
      (integerUnitsRepEquiv K L).toAddMonoidHom)

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The inclusion of the units into `Lˣ` is injective. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem integerUnitsRepIncl_injective : Function.Injective (integerUnitsRepIncl K L) := by
  intro u u' h
  apply (integerUnitsRepEquiv K L).injective
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  have := congrArg (fun x => ((Additive.toMul (unitsAutRepEquiv K L x) : Lˣ) : L)) h
  exact this

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The inclusion of the units into `Lˣ` is `Gal(L/K)`-equivariant. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem integerUnitsRepIncl_ρ_apply (σ : Gal(L/K)) (u : integerUnitsRep K L) :
    integerUnitsRepIncl K L ((integerUnitsRep K L).ρ σ u) =
      (Rep.ofAlgebraAutOnUnits K L).ρ σ (integerUnitsRepIncl K L u) :=
  rfl

/-- The valuation `v_L`, on the Galois module `Rep.ofAlgebraAutOnUnits K L`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def unitsAutRepVal : Rep.ofAlgebraAutOnUnits K L →+ ℤ :=
  (addVal L).comp (unitsAutRepEquiv K L).toAddMonoidHom

/-- `v_L` is `Gal(L/K)`-invariant. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem unitsAutRepVal_ρ_apply (σ : Gal(L/K)) (x : Rep.ofAlgebraAutOnUnits K L) :
    unitsAutRepVal K L ((Rep.ofAlgebraAutOnUnits K L).ρ σ x) = unitsAutRepVal K L x :=
  addVal_algEquiv K L σ (Additive.toMul (unitsAutRepEquiv K L x))

/-- An element of `Lˣ` of valuation `0` is a unit of `𝒪[L]`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem exists_integerUnitsRepIncl_eq {x : Rep.ofAlgebraAutOnUnits K L}
    (hx : unitsAutRepVal K L x = 0) : ∃ u, integerUnitsRepIncl K L u = x := by
  have hmem : unitsAutRepEquiv K L x ∈ (addVal L).ker := hx
  rw [ker_addVal] at hmem
  obtain ⟨w, hw⟩ := hmem
  refine ⟨(integerUnitsRepEquiv K L).symm (Additive.ofMul w), ?_⟩
  apply (unitsAutRepEquiv K L).injective
  apply Additive.toMul.injective
  exact hw

/-- The units of `𝒪[L]` have valuation `0`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem unitsAutRepVal_integerUnitsRepIncl (u : integerUnitsRep K L) :
    unitsAutRepVal K L (integerUnitsRepIncl K L u) = 0 :=
  (ker_addVal L).ge ⟨Additive.toMul (integerUnitsRepEquiv K L u), rfl⟩

/-- The units `𝒪[L]ˣ ⊆ Lˣ`, a subrepresentation (the kernel of `v_L`). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def integerUnitsSubrep : Subrepresentation (Rep.ofAlgebraAutOnUnits K L).ρ where
  toSubmodule := (unitsAutRepVal K L).ker.toIntSubmodule
  apply_mem_toSubmodule σ x hx :=
    (by rw [unitsAutRepVal_ρ_apply]; exact hx :
      unitsAutRepVal K L ((Rep.ofAlgebraAutOnUnits K L).ρ σ x) = 0)

/-- `x ∈ 𝒪[L]ˣ ⊆ Lˣ` iff `v_L(x) = 0`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem mem_integerUnitsSubrep {x : Rep.ofAlgebraAutOnUnits K L} :
    x ∈ integerUnitsSubrep K L ↔ unitsAutRepVal K L x = 0 :=
  Iff.rfl

/-- **The valuation step**: for `n ≠ 0` and `e ∈ ℤ[Gal(L/K)]` with `e² ≡ e mod n`,
`#e(Lˣ / Lˣⁿ) = #e(𝒪_Lˣ / 𝒪_Lˣⁿ) · #e(ℤ / n)`: `v_L` gives `Lˣ / 𝒪_Lˣ Lˣⁿ ≅ ℤ / n` (trivial
action), and `𝒪_Lˣ ∩ Lˣⁿ = 𝒪_Lˣⁿ`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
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
      simp only [v, unitsAutRepVal, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply, hy]⟩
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
          exact (by rw [map_sub, map_nsmul, hy, hk, nsmul_eq_mul, sub_self] :
            v ((x : Rep.ofAlgebraAutOnUnits K L) - n • y) = 0)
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
      (fun σ x => rfl) (fun z => ?_) (fun x => ?_) e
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
      { toFun := fun u =>
          Submodule.Quotient.mk ⟨ι u.val, unitsAutRepVal_integerUnitsRepIncl K L u.val⟩
        map_zero' := by
          rw [← Submodule.Quotient.mk_zero]
          exact congrArg Submodule.Quotient.mk
            (Subtype.ext (map_zero ι))
        map_add' := fun u u' => by
          rw [← Submodule.Quotient.mk_add]
          exact congrArg Submodule.Quotient.mk
            (Subtype.ext (map_add ι _ _)) }
    refine natCardRange_subquotient_eq_of_surjective _ _
      ⟨⟨f, f.map_add⟩, fun r x => map_zsmul f r x⟩ (fun σ x => rfl) (fun z => ?_) (fun u => ?_) e
    · induction z using Submodule.Quotient.induction_on with
      | H x =>
        obtain ⟨u, hu⟩ := exists_integerUnitsRepIncl_eq K L x.property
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
-- blueprint: thm:local-euler-poincare-wild-coprime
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
    ⟨⟨f, f.map_add⟩, fun r x => map_zsmul f r x⟩ (fun σ x => rfl) (fun z => ?_) (fun u => ?_) e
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

end LocalField
