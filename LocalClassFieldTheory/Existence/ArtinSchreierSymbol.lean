/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Existence.ArtinSchreier
public import LocalClassFieldTheory.Existence.ArtinSchreierCounting
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The Artin–Schreier symbol and the Artin–Schreier step of the existence theorem

Let `K` be a field of characteristic `p` and `r : Kˣ → G_Kᵃᵇ` a homomorphism (later: the local
reciprocity map). The **Artin–Schreier symbol** `[a, x) = χ_a(r(x)) ∈ 𝔽_p`, with `χ_a` the
Artin–Schreier character, is additive in `a` and multiplicative in `x`. If `r` has dense image,
`[a, ·)` is trivial only for `a ∈ ℘(K)`; if `r` kills the norms of the finite layers, then
`[a, ·)` kills `N_{L/K}(Lˣ)` for `L = K(℘⁻¹ a)`, so `[a, a) = 0`, and on a local field
`[a, x) = 0` as soon as `v(a (x - 1)) < 1` (the conductor bound).

Then, by counting (`LocalField.index_higherUnitGroup_sup_le` and
`CommGroup.card_monoidHom_multiplicative_zmod_le`), every open subgroup `H ≤ Kˣ` of index `p` is
the kernel of some `[a, ·)`, hence contains the norm group of `K(℘⁻¹ a)`. No Schmid formula is
needed.

## Main definitions

* `LocalField.artinSchreierSymbol`: the Artin–Schreier symbol `[a, x) = χ_a(r(x))`.
* `LocalField.KillsLayerNorms`: `r` kills the norms `N_{F_U/K}(F_Uˣ)` of the finite layers.

## Main statements

* `CommGroup.card_monoidHom_multiplicative_zmod_le`: a finite commutative group `G` has at most
  `|G|` homomorphisms to `ℤ/n`.
* `LocalField.artinSchreierSymbol_add`: `[a + b, ·) = [a, ·) + [b, ·)`.
* `LocalField.artinSchreierSymbol_eq_one_iff`: if `r` has dense image, `[a, ·) = 0` iff
  `a ∈ ℘(K)`.
* `LocalField.artinSchreierSymbol_apply_self`: if `r` kills the layer norms, `[a, a) = 0` for
  `a ≠ 0`.
* `LocalField.artinSchreierSymbol_apply_eq_one_of_valuation_lt_one`: the conductor bound; on a
  local field, if `r` kills the layer norms then `[a, x) = 0` as soon as `v(a (x - 1)) < 1`.
* `LocalField.containsNormSubgroup_of_index_eq_charP_of_denseRange`: on a local field, if `r` has
  dense image and kills the layer norms, every open subgroup of `Kˣ` of index `p` contains a norm
  subgroup.

## Implementation notes

The symbol takes values in `Multiplicative (ZMod p)`, so in Lean its additivity in `a` reads
`[a + b, ·) = [a, ·) * [b, ·)` (`LocalField.artinSchreierSymbol_add`), and the vanishing
statements `[a, ·) = 0`, `[a, a) = 0` and `[a, x) = 0` read `= 1`
(`LocalField.artinSchreierSymbol_eq_one_iff`, `LocalField.artinSchreierSymbol_apply_self`,
`LocalField.artinSchreierSymbol_apply_eq_one_of_valuation_lt_one`).

This file formalises blueprint chapter `chap:deliverables`, section "The local existence theorem"
(the Artin–Schreier step).

## References

* J.-P. Serre, *Local Fields*, Chapter XIV, §5

## Tags

Artin–Schreier symbol, local field, characteristic p, conductor, local existence theorem
-/

@[expose] public section

open IntermediateField ContinuousCohomology ValuativeRel

/-- A finite commutative group `G` has at most `|G|` homomorphisms to `ℤ/n`: they embed, through a
primitive `n`-th root of unity, into the characters `G → Mˣ` of `M = ℚˢᵉᵖ`, which are `|G|` in
number (`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`). -/
-- blueprint: thm:card-monoidHom-zmod
theorem CommGroup.card_monoidHom_multiplicative_zmod_le (G : Type*) [CommGroup G] [Finite G]
    (n : ℕ) [NeZero n] : Nat.card (G →* Multiplicative (ZMod n)) ≤ Nat.card G := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  -- `ZMod n ↪ Mˣ` for `M = ℚˢᵉᵖ`, via a primitive `n`-th root of unity
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) n
  have hu := hζ.isUnit_unit (NeZero.ne n)
  let ι : Multiplicative (ZMod n) →* (SeparableClosure ℚ)ˣ :=
    (Subgroup.zpowers _).subtype.comp
      (AddEquiv.toMultiplicativeLeft hu.zmodEquivZPowers).toMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective.comp (MulEquiv.injective _)
  have hcard := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G (SeparableClosure ℚ)
  have : Finite (G →* (SeparableClosure ℚ)ˣ) :=
    Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  rw [← hcard]
  exact Nat.card_le_card_of_injective (fun φ => ι.comp φ) fun φ ψ h =>
    MonoidHom.ext fun g => hι (DFunLike.congr_fun h g)

namespace LocalField

section Symbol

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (r : Kˣ →* profiniteAbelianization Gal(SeparableClosure K/K))

/-- The **Artin–Schreier symbol** `[a, x) = χ_a(r(x)) ∈ 𝔽_p` attached to a homomorphism
`r : Kˣ → G_Kᵃᵇ`, with `χ_a` the Artin–Schreier character `SeparableClosure.artinSchreierCharAb`. -/
-- blueprint: def:artin-schreier-symbol
noncomputable def artinSchreierSymbol (a : K) : Kˣ →* Multiplicative (ZMod p) :=
  (SeparableClosure.artinSchreierCharAb K p a).comp r

/-- `[a, x) = χ_a(r(x))`. -/
-- blueprint: def:artin-schreier-symbol
theorem artinSchreierSymbol_apply (a : K) (x : Kˣ) :
    artinSchreierSymbol p r a x = SeparableClosure.artinSchreierCharAb K p a (r x) :=
  rfl

/-- `r : Kˣ → G_Kᵃᵇ` **kills the layer norms** if, for every open normal subgroup `U ≤ G_K`, the
composite `Kˣ → G_Kᵃᵇ → (G_K/U)ᵃᵇ` kills the norms `N_{F_U/K}(F_Uˣ)` from the fixed field `F_U`
of `U`. The local reciprocity map does
(`LocalField.abelianizedProj_localReciprocityMap_eq_one_iff`). -/
-- blueprint: def:artin-schreier-symbol
def KillsLayerNorms : Prop :=
  ∀ (U : OpenNormalSubgroup Gal(SeparableClosure K/K)) (x : Kˣ),
    x ∈ (Units.map (Algebra.norm K :
      fixedField (U : Subgroup Gal(SeparableClosure K/K)) →* K)).range →
      profiniteAbelianization.abelianizedProj _ U (r x) = 1

/-- The symbol is additive in `a`: `[a + b, ·) = [a, ·) + [b, ·)`. -/
-- blueprint: thm:artin-schreier-symbol
theorem artinSchreierSymbol_add (a b : K) :
    artinSchreierSymbol p r (a + b) = artinSchreierSymbol p r a * artinSchreierSymbol p r b := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.mul_apply, artinSchreierSymbol_apply, artinSchreierSymbol_apply,
    artinSchreierSymbol_apply]
  induction r x using QuotientGroup.induction_on with
  | H σ =>
    rw [SeparableClosure.artinSchreierCharAb_mk, SeparableClosure.artinSchreierCharAb_mk,
      SeparableClosure.artinSchreierCharAb_mk, SeparableClosure.artinSchreierChar_add,
      MonoidHom.mul_apply]

/-- `[℘(b), ·) = 0`. -/
-- blueprint: thm:artin-schreier-symbol
theorem artinSchreierSymbol_eq_one_of_pow_sub_eq {a b : K} (h : b ^ p - b = a) :
    artinSchreierSymbol p r a = 1 := by
  refine MonoidHom.ext fun x => ?_
  rw [artinSchreierSymbol_apply, MonoidHom.one_apply]
  induction r x using QuotientGroup.induction_on with
  | H σ =>
    rw [SeparableClosure.artinSchreierCharAb_mk,
      (SeparableClosure.artinSchreierChar_eq_one_iff K p a).2 ⟨b, h⟩, MonoidHom.one_apply]

/-- If `r` has dense image, then `[a, ·) = 0` iff `a ∈ ℘(K)`: the kernel of `χ_a` on `G_Kᵃᵇ` is
open, hence closed, so it contains the closure of the image of `r`. -/
-- blueprint: thm:artin-schreier-symbol
theorem artinSchreierSymbol_eq_one_iff (hr : DenseRange r) (a : K) :
    artinSchreierSymbol p r a = 1 ↔ ∃ b : K, b ^ p - b = a := by
  refine ⟨fun h => ?_, fun ⟨b, hb⟩ => artinSchreierSymbol_eq_one_of_pow_sub_eq p r hb⟩
  rw [← SeparableClosure.artinSchreierChar_eq_one_iff K p a]
  set χ := SeparableClosure.artinSchreierCharAb K p a
  -- the kernel of `χ` on `G_Kᵃᵇ` is open, hence closed, and contains the dense image of `r`
  have hopen : IsOpen (χ.ker : Set (profiniteAbelianization Gal(SeparableClosure K/K))) := by
    rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage]
    exact SeparableClosure.isOpen_ker_artinSchreierChar K p a
  have hker : χ.ker = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hcl : closure (Set.range r) ⊆ χ.ker :=
      closure_minimal (by rintro _ ⟨x, rfl⟩; exact congrArg (· x) h)
        (Subgroup.isClosed_of_isOpen _ hopen)
    exact hcl (hr.closure_range ▸ Set.mem_univ y)
  refine MonoidHom.ext fun σ => ?_
  exact (MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_top (QuotientGroup.mk σ) :
    (QuotientGroup.mk σ : profiniteAbelianization _) ∈ χ.ker))

/-- If `r` kills the norms of the finite layers, then `[a, ·)` kills `N_{L/K}(Lˣ)` for every finite
Galois `L ⊆ Kˢᵉᵖ` containing the Artin–Schreier root of `a`: `χ_a` factors through
`G_Kᵃᵇ → Gal(L/K)ᵃᵇ`. -/
-- blueprint: thm:artin-schreier-symbol
theorem artinSchreierSymbol_apply_eq_one_of_mem_range_norm (hr : KillsLayerNorms r)
    {a : K} (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L]
    (hL : SeparableClosure.artinSchreierRoot K p a ∈ L) {x : Kˣ}
    (hx : x ∈ (Units.map (Algebra.norm K : L →* K)).range) :
    artinSchreierSymbol p r a x = 1 := by
  -- the layer `U = Gal(Kˢᵉᵖ/L)`, open and normal, with fixed field `L`
  let U : OpenNormalSubgroup Gal(SeparableClosure K/K) :=
    { toSubgroup := L.fixingSubgroup
      isOpen' := L.fixingSubgroup_isOpen
      isNormal' := (InfiniteGalois.normal_iff_isGalois L).2 ‹_› }
  have hU : (U : Subgroup Gal(SeparableClosure K/K)) = L.fixingSubgroup := rfl
  have hx' : x ∈ (Units.map (Algebra.norm K :
      fixedField (U : Subgroup Gal(SeparableClosure K/K)) →* K)).range := by
    rw [hU, InfiniteGalois.fixedField_fixingSubgroup L]
    exact hx
  -- `χ_a` factors through `G_Kᵃᵇ → (G_K/U)ᵃᵇ`, which kills `r(x)`
  have hle : (U.toOpenSubgroup : Subgroup Gal(SeparableClosure K/K)) ≤
      (SeparableClosure.artinSchreierChar K p a).ker :=
    SeparableClosure.fixingSubgroup_le_ker_artinSchreierChar K p hL
  let χU : Abelianization (Gal(SeparableClosure K/K) ⧸
      (U.toOpenSubgroup : Subgroup Gal(SeparableClosure K/K))) →* Multiplicative (ZMod p) :=
    Abelianization.lift (QuotientGroup.lift _ (SeparableClosure.artinSchreierChar K p a) hle)
  have hfac (y : profiniteAbelianization Gal(SeparableClosure K/K)) :
      SeparableClosure.artinSchreierCharAb K p a y =
        χU (profiniteAbelianization.abelianizedProj _ U y) := by
    induction y using QuotientGroup.induction_on with
    | H σ => rfl
  rw [artinSchreierSymbol_apply, hfac, hr U x hx', map_one]

/-- If `r` kills the norms of the finite layers, then `[a, a) = 0` for `a ≠ 0`: if `a ∉ ℘(K)`,
then `a = N_{L/K}(α)` for `L = K⟮α⟯`, `α` the Artin–Schreier root of `a`. -/
-- blueprint: thm:artin-schreier-symbol
theorem artinSchreierSymbol_apply_self (hr : KillsLayerNorms r) {a : K} (ha : a ≠ 0) :
    artinSchreierSymbol p r a (Units.mk0 a ha) = 1 := by
  by_cases h : ∃ b : K, b ^ p - b = a
  · obtain ⟨b, hb⟩ := h
    rw [artinSchreierSymbol_eq_one_of_pow_sub_eq p r hb, MonoidHom.one_apply]
  push Not at h
  -- `a = N_{L/K}(α)` for `L = K⟮α⟯`, `α` the Artin–Schreier root
  set α := SeparableClosure.artinSchreierRoot K p a
  have hα := SeparableClosure.artinSchreierRoot_pow_sub K p a
  have := finiteDimensional_adjoin_simple_of_pow_sub_eq p hα
  have := isGalois_adjoin_simple_of_pow_sub_eq p hα
  have hN := norm_adjoin_simple_gen_of_pow_sub_eq p hα h
  have hgen : AdjoinSimple.gen K α ≠ 0 := fun h0 => ha (by rw [← hN, h0, Algebra.norm_zero])
  refine artinSchreierSymbol_apply_eq_one_of_mem_range_norm p r hr K⟮α⟯
    (mem_adjoin_simple_self K α) ⟨Units.mk0 _ hgen, Units.ext ?_⟩
  rw [Units.coe_map, Units.val_mk0, Units.val_mk0]
  exact hN

end Symbol

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- **Conductor bound.** If `r` kills the norms of the finite layers and `v(a (x - 1)) < 1`, then
`[a, x) = 0`: with `-a(x - 1) = ℘(b)` (Hensel), `[a, ·) = [a x, ·)`, and
`[a x, a x) = [a, a) = 0`. -/
-- blueprint: thm:artin-schreier-symbol
theorem artinSchreierSymbol_apply_eq_one_of_valuation_lt_one
    (r : Kˣ →* profiniteAbelianization Gal(SeparableClosure K/K)) (hr : KillsLayerNorms r)
    {a : K} {x : Kˣ} (h : valuation K (a * ((x : K) - 1)) < 1) :
    artinSchreierSymbol p r a x = 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [artinSchreierSymbol_eq_one_of_pow_sub_eq p r (b := 0)
      (by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]), MonoidHom.one_apply]
  obtain ⟨b, -, hb⟩ := exists_pow_sub_eq_of_valuation_lt_one K p (y := -(a * ((x : K) - 1)))
    (by rwa [Valuation.map_neg])
  have hax : a * x ≠ 0 := mul_ne_zero ha x.ne_zero
  -- `[a, ·) = [a x, ·)`, as `a x - a = ℘(-b)`
  have hsym : artinSchreierSymbol p r (a * x) = artinSchreierSymbol p r a := by
    have : a * x = a + ((-b) ^ p - -b) := by
      rw [neg_pow, neg_one_pow_char]
      linear_combination hb
    rw [this, artinSchreierSymbol_add, artinSchreierSymbol_eq_one_of_pow_sub_eq p r rfl, mul_one]
  have h1 := artinSchreierSymbol_apply_self p r hr ha
  have h2 := artinSchreierSymbol_apply_self p r hr hax
  rw [hsym] at h2
  have hx : x = Units.mk0 (a * x) hax * (Units.mk0 a ha)⁻¹ := Units.ext (by
    rw [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp)
  rw [hx, map_mul, map_inv, h1, h2, inv_one, mul_one]

/-- **The Artin–Schreier step, from a reciprocity map.** Let `K` be a local field of
characteristic `p` and `r : Kˣ → G_Kᵃᵇ` a homomorphism with dense image whose composite with each
finite layer `G_Kᵃᵇ → (G_K/U)ᵃᵇ` kills the norms from the fixed field `F_U`. Then every open
subgroup `H ≤ Kˣ` of index `p` contains a norm subgroup. Indeed `H ≥ B = U_K^{(k+1)} Kˣᵖ` for
some `k`, the symbols `[a, ·)`, `a ∈ 𝓂_K^{-k}`, kill `B` (conductor bound) and give an injection
`𝓂_K^{-k} / (𝓂_K^{-k} ∩ ℘(K)) → Hom(Kˣ / B, ℤ/p)`, which is onto by counting. So `H` is the
kernel of some `[a, ·)`, which contains the norm group of `K(℘⁻¹ a)`. -/
-- blueprint: thm:artin-schreier-norm-subgroup-of-reciprocity
theorem containsNormSubgroup_of_index_eq_charP_of_denseRange
    (r : Kˣ →* profiniteAbelianization Gal(SeparableClosure K/K)) (hrd : DenseRange r)
    (hr : KillsLayerNorms r) (H : Subgroup Kˣ) (hH : IsOpen (H : Set Kˣ)) (hp : H.index = p) :
    ContainsNormSubgroup H := by
  classical
  -- `B = U_K^{(k+1)} Kˣᵖ ≤ H` for some `k`
  obtain ⟨k, hk⟩ := exists_higherUnitGroup_le K hH
  set B := higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range
  have hBH : B ≤ H := sup_le hk (by
    rintro _ ⟨x, rfl⟩
    exact hp ▸ H.pow_index_mem x)
  obtain ⟨hB0, hBle⟩ := index_higherUnitGroup_sup_le K p k
  set V := poleSubgroup K k
  set A := artinSchreierRange K p
  have hγ0 := valuation_uniformizerUnit_pos K
  -- for `a ∈ V_k`, `[a, ·)` kills `B` (conductor bound; values of exponent `p`)
  have hpow (z : Multiplicative (ZMod p)) : z ^ p = 1 := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using pow_card_eq_one' (x := z)
  have hkill (a : V) : B ≤ (artinSchreierSymbol p r (a : K)).ker := by
    refine sup_le (fun x hx => ?_) ?_
    · refine artinSchreierSymbol_apply_eq_one_of_valuation_lt_one K p r hr ?_
      rw [map_mul]
      have hx' := (mem_higherUnitGroup_iff K k.succ_ne_zero x).1 hx
      calc valuation K (a : K) * valuation K ((x : K) - 1)
          ≤ valuation K (uniformizerUnit K : K) ^ (-(k : ℤ)) *
              valuation K (uniformizerUnit K : K) ^ (k + 1) :=
            mul_le_mul' ((mem_poleSubgroup K).1 a.2) hx'
        _ = valuation K (uniformizerUnit K : K) := by
          rw [← zpow_natCast, ← zpow_add₀ hγ0.ne', show -(k : ℤ) + ((k + 1 : ℕ) : ℤ) = 1 by omega,
            zpow_one]
        _ < 1 := valuation_uniformizerUnit_lt_one K
    · rintro _ ⟨y, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, hpow]
  -- `Ψ : V_k → Hom(Kˣ / B, ℤ/p)`, `a ↦ [a, ·)`, injective modulo `℘(K)`
  let Ψ : V →+ Additive (Kˣ ⧸ B →* Multiplicative (ZMod p)) :=
    { toFun a := Additive.ofMul (QuotientGroup.lift B (artinSchreierSymbol p r a) (hkill a))
      map_zero' := by
        apply Additive.toMul.injective
        refine QuotientGroup.monoidHom_ext B (MonoidHom.ext fun x => ?_)
        rw [toMul_ofMul, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.lift_mk,
          ZeroMemClass.coe_zero, artinSchreierSymbol_eq_one_of_pow_sub_eq p r (b := 0)
            (by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]), MonoidHom.one_apply,
          toMul_zero, MonoidHom.comp_apply, MonoidHom.one_apply]
      map_add' a b := by
        apply Additive.toMul.injective
        refine QuotientGroup.monoidHom_ext B (MonoidHom.ext fun x => ?_)
        simp only [toMul_ofMul, toMul_add, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          MonoidHom.mul_apply, QuotientGroup.lift_mk, AddMemClass.coe_add,
          artinSchreierSymbol_add] }
  have hΨ (a : V) (x : Kˣ) :
      Additive.toMul (Ψ a) (QuotientGroup.mk x) = artinSchreierSymbol p r a x := rfl
  have hΨker : Ψ.ker ≤ A.addSubgroupOf V := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha
    have h1 : artinSchreierSymbol p r a = 1 := MonoidHom.ext fun x => by
      rw [← hΨ, ha, toMul_zero, MonoidHom.one_apply, MonoidHom.one_apply]
    rw [AddSubgroup.mem_addSubgroupOf]
    exact (artinSchreierSymbol_eq_one_iff p r hrd a).1 h1
  -- counting: `|V_k / V_k ∩ ℘(K)| ≤ |range Ψ| ≤ |Hom(Kˣ / B, ℤ/p)| ≤ |Kˣ / B| ≤ |V_k / V_k ∩ ℘(K)|`
  have : Finite (Kˣ ⧸ B) := Nat.finite_of_card_ne_zero hB0
  have : Finite (Kˣ ⧸ B →* Multiplicative (ZMod p)) :=
    Finite.of_injective _ DFunLike.coe_injective
  have hrange : Nat.card Ψ.range = Nat.card (Additive (Kˣ ⧸ B →* Multiplicative (ZMod p))) := by
    refine le_antisymm (AddSubgroup.card_le_card_addGroup _) ?_
    have hΨfin : Ψ.ker.index ≠ 0 := by
      rw [AddSubgroup.index_ker]
      exact Nat.card_pos.ne'
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    calc Nat.card (Additive (Kˣ ⧸ B →* Multiplicative (ZMod p)))
        = Nat.card (Kˣ ⧸ B →* Multiplicative (ZMod p)) := Nat.card_congr Additive.toMul
      _ ≤ Nat.card (Kˣ ⧸ B) := CommGroup.card_monoidHom_multiplicative_zmod_le (Kˣ ⧸ B) p
      _ ≤ A.relIndex V := hBle
      _ ≤ Ψ.ker.index :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hΨfin) (AddSubgroup.index_dvd_of_le hΨker)
      _ = Nat.card Ψ.range := AddSubgroup.index_ker Ψ
  have hsurj : Function.Surjective Ψ :=
    AddMonoidHom.range_eq_top.1 (AddSubgroup.eq_top_of_card_eq _ hrange)
  -- the character `Kˣ / B → Kˣ / H ≃ ℤ/p` is some `[a, ·)`
  let e : Kˣ ⧸ H ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hp
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  obtain ⟨a, ha⟩ := hsurj (Additive.ofMul (e.toMonoidHom.comp
    (QuotientGroup.map B H (MonoidHom.id _) hBH)))
  have hsymb (x : Kˣ) : artinSchreierSymbol p r a x = e (QuotientGroup.mk x) := by
    rw [← hΨ, ha, toMul_ofMul]
    rfl
  -- so `N_{L/K}(Lˣ) ≤ ker [a, ·) = H` for `L = K(℘⁻¹ a)`
  set α := SeparableClosure.artinSchreierRoot K p a
  have hα := SeparableClosure.artinSchreierRoot_pow_sub K p a
  have := finiteDimensional_adjoin_simple_of_pow_sub_eq p hα
  have := isGalois_adjoin_simple_of_pow_sub_eq p hα
  refine ⟨K⟮α⟯, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 := artinSchreierSymbol_apply_eq_one_of_mem_range_norm p r hr K⟮α⟯
    (mem_adjoin_simple_self K α) ⟨y, rfl⟩
  rwa [hsymb, MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff] at h1

end LocalField
