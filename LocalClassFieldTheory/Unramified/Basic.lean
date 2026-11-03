/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.LocalField.Basic

/-!
# The unramified layer

For a finite extension `L / K` of local fields, `Gal(L/K)` acts on `𝒪[L]` (every automorphism
preserves the unique extended valuation), with invariants `𝒪[K]` when `L / K` is Galois. Reducing
modulo `𝓂[L]` gives `Gal(L/K) → Gal(ℓ/k)`, an isomorphism when `L / K` is unramified; the
Frobenius element (Mathlib's `arithFrobAt`) then generates `Gal(L/K)`.

## Main definitions

* `LocalField.galResidueHom`: reduction of automorphisms `Gal(L/K) →* Gal(ℓ/k)`.
* `LocalField.frobenius`: the Frobenius element `Frob_{L/K} ∈ Gal(L/K)`.

## Main statements

* `LocalField.IsUnramified.isSplittingField`, `LocalField.isUnramified_of_isSplittingField`:
  `L / K` of degree `n` is unramified iff it is a splitting field of `X ^ (q ^ n) - X`,
  `q = #k`.
* `LocalField.IsUnramified.isGalois`: a finite unramified extension is Galois.
* `LocalField.isInvariant_integer`: for `L / K` Galois, the `Gal(L/K)`-invariants of `𝒪[L]` are
  `𝒪[K]`.
* `LocalField.IsUnramified.galResidueHom_bijective`: for `L / K` unramified,
  `Gal(L/K) → Gal(ℓ/k)` is an isomorphism.
* `LocalField.IsUnramified.zpowers_frobenius`, `LocalField.IsUnramified.orderOf_frobenius`,
  `LocalField.IsUnramified.isCyclic`: for `L / K` unramified of degree `n`, `Frob_{L/K}`
  generates `Gal(L/K)` and has order `n`; so `Gal(L/K)` is cyclic.
* `LocalField.IsUnramified.sup`: unramified base change, `LM / L` is unramified if `M / K` is.
* `LocalField.frobenius_restrict`: `Frob_{N/L}|_M = Frob_{M/K} ^ f(L / K)` for `M / K` and
  `N / L` unramified, `M ⊆ N`.

## Implementation notes

The Teichmüller lifts behind `LocalField.IsUnramified.isSplittingField` are proved for an
arbitrary local ring, in the `IsLocalRing` namespace: for instance
`IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete` is Hensel's lemma for `X ^ N - X` in
an `𝔪`-adically complete local ring with `N ∈ 𝔪`.

This file formalises blueprint chapter `chap:unramified`.

## Tags

local field, unramified extension, Frobenius element, residue field, Teichmüller lift
-/

@[expose] public section

open ValuativeRel Module Polynomial
open scoped Pointwise

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- `Gal(L/K)` acts on `𝒪[L]` by ring automorphisms: every `K`-automorphism of `L` preserves the
extended valuation (`LocalField.algEquiv_vle_iff`). -/
-- blueprint: thm:integer-isInvariant
noncomputable instance integerMulSemiringAction : MulSemiringAction Gal(L/K) 𝒪[L] where
  smul σ x := ⟨σ x, by
    rw [Valuation.mem_integer_iff, ← (valuation L).vle_one_iff, ← map_one σ,
      algEquiv_vle_iff K L σ, (valuation L).vle_one_iff]
    exact x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ _ _ := Subtype.ext (map_add σ _ _)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ _ _ := Subtype.ext (map_mul σ _ _)

/-- The `Gal(L/K)`-action on `𝒪[L]` is the restriction of the action on `L`. -/
-- blueprint: thm:integer-isInvariant
theorem coe_smul_integer (σ : Gal(L/K)) (x : 𝒪[L]) : ((σ • x : 𝒪[L]) : L) = σ x :=
  rfl

/-- The `Gal(L/K)`-action on `𝒪[L]` is `𝒪[K]`-linear. -/
-- blueprint: thm:integer-isInvariant
instance integer_smulCommClass : SMulCommClass Gal(L/K) 𝒪[K] 𝒪[L] where
  smul_comm σ r x := Subtype.ext <| map_smul σ (r : K) (x : L)

/-- For `L / K` finite Galois, the `Gal(L/K)`-invariants of `𝒪[L]` are `𝒪[K]`. -/
-- blueprint: thm:integer-isInvariant
instance isInvariant_integer [IsGalois K L] : Algebra.IsInvariant 𝒪[K] 𝒪[L] Gal(L/K) where
  isInvariant x hx := by
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp <|
      (IsGalois.mem_bot_iff_fixed (F := K) (x : L)).mpr fun σ => congrArg Subtype.val (hx σ)
    have hint : a ∈ 𝒪[K] := by
      rw [Valuation.mem_integer_iff, ← Valuation.HasExtension.val_map_le_one_iff
        (vR := valuation K) (vA := valuation L), ha]
      exact x.2
    exact ⟨⟨a, hint⟩, Subtype.ext ha⟩

/-- Every `σ ∈ Gal(L/K)` preserves the maximal ideal `𝓂[L]`. -/
-- blueprint: def:gal-residue-hom
theorem mem_stabilizer_maximalIdeal (σ : Gal(L/K)) :
    σ ∈ MulAction.stabilizer Gal(L/K) 𝓂[L] := by
  rw [MulAction.mem_stabilizer_iff, Ideal.pointwise_smul_def]
  exact IsLocalRing.map_maximalIdeal_of_surjective _ fun x => ⟨σ⁻¹ • x, smul_inv_smul σ x⟩

/-- Reduction of automorphisms `Gal(L/K) → Gal(ℓ/k)`, defined as Mathlib's
`Ideal.Quotient.stabilizerHom 𝓂[L] 𝓂[K] Gal(L/K)` precomposed with
`Gal(L/K) ≅ Stab(𝓂[L]) = ⊤` (`𝓂[L]` is the unique maximal ideal). -/
-- blueprint: def:gal-residue-hom
noncomputable def galResidueHom :
    Gal(L/K) →* ((𝒪[L] ⧸ 𝓂[L]) ≃ₐ[𝒪[K] ⧸ 𝓂[K]] (𝒪[L] ⧸ 𝓂[L])) :=
  (Ideal.Quotient.stabilizerHom 𝓂[L] 𝓂[K] Gal(L/K)).comp
    ((MonoidHom.id Gal(L/K)).codRestrict _ (mem_stabilizer_maximalIdeal K L))

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The residue ring `𝒪[L] ⧸ 𝓂[L]` of a local field is finite (it is the residue field `𝓀[L]`). -/
-- blueprint: thm:isUnramified-iff
instance finite_integer_quotient_maximalIdeal : Finite (𝒪[L] ⧸ 𝓂[L]) :=
  inferInstanceAs (Finite 𝓀[L])

/-- The Frobenius element `Frob_{L/K} ∈ Gal(L/K)` of a finite Galois extension, defined as
Mathlib's `arithFrobAt 𝒪[K] Gal(L/K) 𝓂[L]`. It is canonical when `L / K` is unramified
(`LocalField.IsUnramified.eq_frobenius`). -/
-- blueprint: def:frobenius
noncomputable def frobenius [IsGalois K L] : Gal(L/K) :=
  arithFrobAt 𝒪[K] Gal(L/K) 𝓂[L]

/-- `Frob_{L/K}(x) ≡ x ^ q (mod 𝓂[L])` for all `x ∈ 𝒪[L]`, `q = #k`. -/
-- blueprint: def:frobenius
theorem isArithFrobAt_frobenius [IsGalois K L] : IsArithFrobAt 𝒪[K] (frobenius K L) 𝓂[L] :=
  IsArithFrobAt.arithFrobAt 𝒪[K] Gal(L/K) 𝓂[L]

open IsLocalRing in
/-- In a local ring, a unit plus an element of the maximal ideal is a unit. -/
-- blueprint: thm:unramified-splitting-field
theorem _root_.IsLocalRing.isUnit_add_of_mem_maximalIdeal {R : Type*} [CommRing R]
    [IsLocalRing R] {u m : R} (hu : IsUnit u) (hm : m ∈ maximalIdeal R) : IsUnit (u + m) := by
  by_contra hc
  have := sub_mem ((mem_maximalIdeal _).mpr hc) hm
  rw [add_sub_cancel_right] at this
  exact (mem_maximalIdeal _).mp this hu

open IsLocalRing in
/-- If `N ∈ 𝔪`, then `N x ^ (N - 1) - 1` (the derivative of `X ^ N - X` at `x`) is a unit. -/
-- blueprint: thm:unramified-splitting-field
theorem _root_.IsLocalRing.isUnit_natCast_mul_pow_sub_one {R : Type*} [CommRing R]
    [IsLocalRing R] {N : ℕ} (hN : (N : R) ∈ maximalIdeal R) (x : R) :
    IsUnit ((N : R) * x ^ (N - 1) - 1) := by
  rw [sub_eq_neg_add]
  exact isUnit_add_of_mem_maximalIdeal isUnit_one.neg (Ideal.mul_mem_right _ _ hN)

open IsLocalRing in
/-- If `N ∈ 𝔪`, two roots of `X ^ N - X` in a local domain which are congruent modulo `𝔪` are
equal: the roots of `X ^ N - X` are simple modulo `𝔪`. -/
-- blueprint: thm:unramified-splitting-field
theorem _root_.IsLocalRing.eq_of_pow_eq_self_of_sub_mem {R : Type*} [CommRing R]
    [IsLocalRing R] [IsDomain R] {N : ℕ} (hN : (N : R) ∈ maximalIdeal R) {r s : R}
    (hr : r ^ N = r) (hs : s ^ N = s) (h : r - s ∈ maximalIdeal R) : r = s := by
  obtain ⟨k, hk⟩ := (X ^ N - X : R[X]).binomExpansion s (r - s)
  simp only [add_sub_cancel, eval_sub, eval_pow, eval_X, hr, hs, sub_self, derivative_sub,
    derivative_X_pow, derivative_X, eval_mul, eval_C, eval_one, zero_add] at hk
  have hmul : ((N : R) * s ^ (N - 1) - 1 + k * (r - s)) * (r - s) = 0 := by
    linear_combination -hk
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd h0 (isUnit_add_of_mem_maximalIdeal (isUnit_natCast_mul_pow_sub_one hN s)
      (Ideal.mul_mem_left _ k h)).ne_zero
  · exact sub_eq_zero.mp h0

open IsLocalRing in
/-- If `N ∈ 𝔪` and `x ≡ y (mod 𝔪 ^ j)` with `j ≥ 1`, then `x ^ N ≡ y ^ N (mod 𝔪 ^ (j + 1))`. -/
-- blueprint: thm:unramified-splitting-field
theorem _root_.IsLocalRing.pow_sub_pow_mem_pow_succ {R : Type*} [CommRing R] [IsLocalRing R] {N : ℕ}
    (hN : (N : R) ∈ maximalIdeal R) {x y : R} {j : ℕ} (hj : 1 ≤ j)
    (h : x - y ∈ maximalIdeal R ^ j) : x ^ N - y ^ N ∈ maximalIdeal R ^ (j + 1) := by
  have hxy : x - y ∈ maximalIdeal R := Ideal.pow_le_self (by omega) h
  have hr : residue R x = residue R y := by
    rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  have hS : (∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_sum]
    calc ∑ i ∈ Finset.range N, residue R (x ^ i * y ^ (N - 1 - i))
        = ∑ i ∈ Finset.range N, residue R y ^ (N - 1) :=
          Finset.sum_congr rfl fun i hi => by
            rw [map_mul, map_pow, map_pow, hr, ← pow_add]
            congr 1
            have := Finset.mem_range.mp hi
            omega
      _ = residue R (N : R) * residue R y ^ (N - 1) := by simp
      _ = 0 := by rw [(residue_eq_zero_iff _).mpr hN, zero_mul]
  rw [← geom_sum₂_mul, pow_succ, mul_comm (∑ i ∈ _, _)]
  exact Ideal.mul_mem_mul h hS

/-- Congruence modulo `I ^ n • ⊤` in `R` is congruence modulo the ideal `I ^ n`. -/
-- blueprint: thm:unramified-splitting-field
theorem _root_.Ideal.smodEq_pow_smul_top_iff {R : Type*} [CommRing R] (I : Ideal R)
    (n : ℕ) (x y : R) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

open IsLocalRing in
/-- Teichmüller lifts (Hensel's lemma for `X ^ N - X`): in an `𝔪`-adically complete local ring
with `N ∈ 𝔪`, every `a` with `a ^ N ≡ a (mod 𝔪)` is congruent modulo `𝔪` to a root of
`X ^ N - X`, namely `lim a ^ (N ^ k)`. -/
-- blueprint: thm:unramified-splitting-field
theorem _root_.IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete {R : Type*}
    [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {N : ℕ}
    (hN : (N : R) ∈ maximalIdeal R) (a : R)
    (ha : a ^ N - a ∈ maximalIdeal R) : ∃ x : R, x ^ N = x ∧ x - a ∈ maximalIdeal R := by
  set f : ℕ → R := fun k => a ^ (N ^ k)
  have hf : ∀ k, f (k + 1) - f k ∈ maximalIdeal R ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa [f] using ha
    | succ k ih =>
      have := pow_sub_pow_mem_pow_succ hN (by omega) ih
      simpa [f, ← pow_mul, pow_succ] using this
  have hf' : ∀ m n, m ≤ n → f n - f m ∈ maximalIdeal R ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [← sub_add_sub_cancel (f (n + 1)) (f n) (f m)]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hf n)) ih
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := maximalIdeal R) f fun {m n} hmn => by
    rw [Ideal.smodEq_pow_smul_top_iff, ← neg_sub]
    exact neg_mem (hf' m n hmn)
  simp only [Ideal.smodEq_pow_smul_top_iff] at hx
  refine ⟨x, ?_, ?_⟩
  · rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := maximalIdeal R) _ fun n => ?_
    rw [Ideal.smodEq_pow_smul_top_iff, sub_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    -- `x ^ N ≡ f n ^ N = f (n + 1) ≡ x`
    have h1 := pow_sub_pow_mem_pow_succ hN hn (by rw [← neg_sub]; exact neg_mem (hx n))
    have h2 := hx (n + 1)
    have h3 : x ^ N - x = (x ^ N - f n ^ N) + (f (n + 1) - x) := by
      simp only [f, pow_succ, pow_mul]
      ring
    rw [h3]
    exact add_mem (Ideal.pow_le_pow_right (by omega) h1) (Ideal.pow_le_pow_right (by omega) h2)
  · have h1 := hx 1
    have h3 : x - a = -(f 1 - x) + (a ^ N - a) := by simp [f]
    rw [h3, pow_one] at *
    exact add_mem (neg_mem h1) ha

open IsLocalRing in
/-- `q = #𝓀[K]` lies in `𝓂[L]`: the residue fields have characteristic dividing `q`. -/
-- blueprint: thm:unramified-splitting-field
theorem natCast_card_residueField_mem_maximalIdeal :
    ((Nat.card 𝓀[K] : ℕ) : 𝒪[L]) ∈ 𝓂[L] := by
  have h : ((Nat.card 𝓀[K] : ℕ) : 𝒪[K]) ∈ 𝓂[K] := by
    have := Fintype.ofFinite 𝓀[K]
    rw [← residue_eq_zero_iff, map_natCast, Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero _
  simpa using map_nonunit (algebraMap 𝒪[K] 𝒪[L]) _ h

/-- Teichmüller lifts in `𝒪[L]`: if `N ∈ 𝓂[L]`, every `a` with `a ^ N ≡ a (mod 𝓂[L])` is
congruent to a root of `X ^ N - X` (`𝒪[L]` is `𝓂[L]`-adically complete). -/
-- blueprint: thm:unramified-splitting-field
theorem exists_pow_eq_self_sub_mem {N : ℕ} (hN : (N : 𝒪[L]) ∈ 𝓂[L]) (a : 𝒪[L])
    (ha : a ^ N - a ∈ 𝓂[L]) : ∃ x : 𝒪[L], x ^ N = x ∧ x - a ∈ 𝓂[L] :=
  IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete hN a ha

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- A root of `X ^ N - X` (`N > 1`) in `L` is integral. -/
-- blueprint: thm:unramified-splitting-field
theorem mem_integer_of_pow_eq_self {N : ℕ} (hN1 : 1 < N) {x : L} (hx : x ^ N = x) :
    x ∈ 𝒪[L] := by
  rw [Valuation.mem_integer_iff, ← (valuation L).vle_one_iff]
  refine vle_one_of_eval_eq_zero (p := X ^ N - X)
    (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1)) (fun n => ?_) (by simp [hx])
  rw [coeff_sub, coeff_X_pow, coeff_X]
  split_ifs <;> simp [(valuation L).vle_one_iff]

/-- If `N ∈ 𝓂[L]`, the polynomial `X ^ N - X` has no repeated roots in `L`. -/
-- blueprint: thm:unramified-isGalois
theorem nodup_roots_X_pow_sub_X {N : ℕ} (hN1 : 1 < N) (hN : (N : 𝒪[L]) ∈ 𝓂[L]) :
    (X ^ N - X : L[X]).roots.Nodup := by
  classical
  have hP0 : (X ^ N - X : L[X]) ≠ 0 :=
    (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1)).ne_zero
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_contra! hlt
  rw [one_lt_rootMultiplicity_iff_isRoot hP0] at hlt
  obtain ⟨h1, h2⟩ := hlt
  have hx : x ^ N = x := by simpa [sub_eq_zero] using h1
  have hu := IsLocalRing.isUnit_natCast_mul_pow_sub_one hN
    ⟨x, mem_integer_of_pow_eq_self L hN1 hx⟩
  apply hu.ne_zero
  apply Subtype.ext
  simpa [derivative_X_pow] using h2

/-- `#𝓀[L] = #𝓀[K] ^ f(L / K)`. -/
-- blueprint: thm:unramified-splitting-field
theorem natCard_residueField_eq_pow_inertiaDeg :
    Nat.card 𝓀[L] = Nat.card 𝓀[K] ^ inertiaDeg K L := by
  have := Ideal.cardQuot_pow_inertiaDeg 𝓂[K] 𝓂[L]
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply] at this
  exact this.symm

open IsLocalRing in
/-- A finite unramified extension `L / K` of degree `n` is a splitting field of `X ^ (q ^ n) - X`
over `K`, `q = #k`. -/
-- blueprint: thm:unramified-splitting-field
theorem IsUnramified.isSplittingField (h : IsUnramified K L) :
    IsSplittingField K L (X ^ (Nat.card 𝓀[K] ^ finrank K L) - X : K[X]) := by
  classical
  set q := Nat.card 𝓀[K]
  set n := finrank K L with hndef
  have hq : 1 < q := Finite.one_lt_card
  have hn : 0 < n := finrank_pos
  have hN1 : 1 < q ^ n := Nat.one_lt_pow hn.ne' hq
  have hN : ((q ^ n : ℕ) : 𝒪[L]) ∈ 𝓂[L] := by
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (natCast_card_residueField_mem_maximalIdeal K L) _ hn
  have hf : inertiaDeg K L = n := (isUnramified_iff_inertiaDeg_eq_finrank K L).mp h
  have hcardL : Nat.card 𝓀[L] = q ^ n := by
    rw [natCard_residueField_eq_pow_inertiaDeg K L, hf]
  -- every residue class lifts to a root of `X ^ (q ^ n) - X` (Hensel / Teichmüller)
  have hlift : ∀ a : 𝓀[L], ∃ x : 𝒪[L], x ^ (q ^ n) = x ∧ residue 𝒪[L] x = a := by
    intro a
    obtain ⟨a₀, rfl⟩ := residue_surjective a
    have ha : residue 𝒪[L] a₀ ^ (q ^ n) = residue 𝒪[L] a₀ := by
      have := Fintype.ofFinite 𝓀[L]
      rw [← hcardL, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card _
    obtain ⟨x, hx, hxa⟩ := exists_pow_eq_self_sub_mem L hN a₀
      (by rw [← residue_eq_zero_iff, map_sub, map_pow, ha, sub_self])
    refine ⟨x, hx, ?_⟩
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hxa
  choose t ht hres using hlift
  set P : L[X] := (X ^ (q ^ n) - X : K[X]).map (algebraMap K L) with hPdef
  have hP : P = X ^ (q ^ n) - X := by simp [P]
  have hP0 : P ≠ 0 := hP ▸ (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1)).ne_zero
  have hroots : ∀ a, ((t a : 𝒪[L]) : L) ∈ P.roots.toFinset := by
    intro a
    rw [Multiset.mem_toFinset, mem_roots hP0, hP, IsRoot.def, eval_sub, eval_pow, eval_X,
      sub_eq_zero]
    exact congrArg Subtype.val (ht a)
  have hsplit : P.Splits := by
    rw [splits_iff_card_roots]
    refine le_antisymm (card_roots' P) ?_
    have hPdeg : P.natDegree = Nat.card 𝓀[L] := by
      rw [hP, FiniteField.X_pow_card_sub_X_natDegree_eq _ hN1, hcardL]
    rw [hPdeg]
    have hinj : Function.Injective (fun a : 𝓀[L] => (⟨_, hroots a⟩ : P.roots.toFinset)) := by
      intro a b hab
      have : t a = t b := Subtype.ext (by simpa using congrArg Subtype.val hab)
      rw [← hres a, ← hres b, this]
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card (α := P.roots.toFinset), Fintype.card_coe] at this
    exact this.trans (Multiset.toFinset_card_le _)
  refine ⟨hsplit, ?_⟩
  -- a lift of a primitive element of `ℓ / k` already generates `L / K`
  let : Field (𝒪[K] ⧸ 𝓂[K]) := Ideal.Quotient.field _
  let : Field (𝒪[L] ⧸ 𝓂[L]) := Ideal.Quotient.field _
  have hfin : finrank (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L]) = n := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal 𝓂[K] 𝓂[L]]
    exact hf
  have : FiniteDimensional (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L]) :=
    Module.finite_of_finrank_pos (hfin ▸ hn)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L])
  set x : 𝒪[L] := t α
  have hxint : IsIntegral 𝒪[K] x := Algebra.IsIntegral.isIntegral x
  have hmin : minpoly K (x : L) = (minpoly 𝒪[K] x).map (algebraMap 𝒪[K] K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions K L hxint
  have hαdeg : (minpoly (𝒪[K] ⧸ 𝓂[K]) α).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hα,
      IntermediateField.finrank_top', hfin]
  have hdvd : minpoly (𝒪[K] ⧸ 𝓂[K]) α ∣
      (minpoly 𝒪[K] x).map (algebraMap 𝒪[K] (𝒪[K] ⧸ 𝓂[K])) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap]
    have hαx : α = algebraMap 𝒪[L] (𝒪[L] ⧸ 𝓂[L]) x := (hres α).symm
    rw [hαx, aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hdeg : n ≤ (minpoly K (x : L)).natDegree := by
    rw [hmin, (minpoly.monic hxint).natDegree_map, ← hαdeg,
      ← (minpoly.monic hxint).natDegree_map (algebraMap 𝒪[K] (𝒪[K] ⧸ 𝓂[K]))]
    exact natDegree_le_of_dvd hdvd ((minpoly.monic hxint).map _).ne_zero
  have hxL : IsIntegral K (x : L) := .of_finite K _
  have htop : IntermediateField.adjoin K {(x : L)} = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_le le_top ?_
    rw [IntermediateField.finrank_top', IntermediateField.adjoin.finrank hxL]
    exact hdeg
  rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← htop,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxL.isAlgebraic]
  refine Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ?_)
  rw [mem_rootSet', ← hPdef]
  refine ⟨hP0, ?_⟩
  have := hroots α
  rw [Multiset.mem_toFinset, mem_roots hP0] at this
  rw [aeval_def, ← eval_map, ← hPdef]
  exact this

open IsLocalRing in
/-- Conversely, a splitting field of `X ^ (q ^ n) - X` over `K` of degree `n` is unramified. -/
-- blueprint: thm:unramified-splitting-field
theorem isUnramified_of_isSplittingField
    (h : IsSplittingField K L (X ^ (Nat.card 𝓀[K] ^ finrank K L) - X : K[X])) :
    IsUnramified K L := by
  classical
  set q := Nat.card 𝓀[K]
  set n := finrank K L with hndef
  have hq : 1 < q := Finite.one_lt_card
  have hn : 0 < n := finrank_pos
  have hN1 : 1 < q ^ n := Nat.one_lt_pow hn.ne' hq
  have hN : ((q ^ n : ℕ) : 𝒪[L]) ∈ 𝓂[L] := by
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (natCast_card_residueField_mem_maximalIdeal K L) _ hn
  set P : L[X] := (X ^ (q ^ n) - X : K[X]).map (algebraMap K L) with hPdef
  have hP : P = X ^ (q ^ n) - X := by simp [P]
  have hsplit : P.Splits := h.splits
  have hcard : P.roots.card = q ^ n := by
    rw [splits_iff_card_roots.mp hsplit, hP, FiniteField.X_pow_card_sub_X_natDegree_eq _ hN1]
  have hnodup : P.roots.Nodup := hP ▸ nodup_roots_X_pow_sub_X L hN1 hN
  have hroot : ∀ x ∈ P.roots.toFinset, x ^ (q ^ n) = x := by
    intro x hx
    rw [Multiset.mem_toFinset, hP, mem_roots'] at hx
    simpa [sub_eq_zero] using hx.2
  let φ : P.roots.toFinset → 𝓀[L] := fun x =>
    residue 𝒪[L] ⟨x, mem_integer_of_pow_eq_self L hN1 (hroot x x.2)⟩
  have hφ : Function.Injective φ := by
    intro x y hxy
    have h' := eq_of_pow_eq_self_of_sub_mem hN
      (r := ⟨x, mem_integer_of_pow_eq_self L hN1 (hroot x x.2)⟩)
      (s := ⟨y, mem_integer_of_pow_eq_self L hN1 (hroot y y.2)⟩)
      (Subtype.ext (by simpa using hroot x x.2)) (Subtype.ext (by simpa using hroot y y.2))
      (by rw [← residue_eq_zero_iff, map_sub]; exact sub_eq_zero.mpr hxy)
    exact Subtype.ext (congrArg (fun z : 𝒪[L] => (z : L)) h')
  have hle : q ^ n ≤ q ^ inertiaDeg K L := by
    have := Nat.card_le_card_of_injective φ hφ
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup,
      hcard, natCard_residueField_eq_pow_inertiaDeg K L] at this
  have h1 : n ≤ inertiaDeg K L := (Nat.pow_le_pow_iff_right hq).mp hle
  have hef := ramificationIdx_mul_inertiaDeg K L
  have he : ramificationIdx K L ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hef
    omega
  have h2 : inertiaDeg K L ≤ n := by
    rw [hndef, ← hef]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
  rw [isUnramified_iff_inertiaDeg_eq_finrank]
  omega

/-- A finite unramified extension is Galois. -/
-- blueprint: thm:unramified-isGalois
theorem IsUnramified.isGalois (h : IsUnramified K L) : IsGalois K L := by
  have hs := h.isSplittingField
  set q := Nat.card 𝓀[K]
  set n := finrank K L
  have hq : 1 < q := Finite.one_lt_card
  have hn : 0 < n := finrank_pos
  have hN1 : 1 < q ^ n := Nat.one_lt_pow hn.ne' hq
  have hN : ((q ^ n : ℕ) : 𝒪[L]) ∈ 𝓂[L] := by
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (natCast_card_residueField_mem_maximalIdeal K L) _ hn
  have hP : (X ^ (q ^ n) - X : K[X]).map (algebraMap K L) = X ^ (q ^ n) - X := by simp
  have hsep : (X ^ (q ^ n) - X : K[X]).Separable := by
    rw [← separable_map (algebraMap K L), ← nodup_roots_iff_of_splits _ hs.splits, hP]
    · exact nodup_roots_X_pow_sub_X L hN1 hN
    · rw [hP]
      exact (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1)).ne_zero
  exact IsGalois.of_separable_splitting_field hsep

/-- For `L / K` finite Galois, reduction `Gal(L/K) → Gal(ℓ/k)` is surjective. -/
-- blueprint: thm:gal-residue-bijective
theorem galResidueHom_surjective [IsGalois K L] : Function.Surjective (galResidueHom K L) := by
  intro f
  obtain ⟨⟨σ, hσ⟩, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(L/K) 𝓂[K] 𝓂[L] f
  exact ⟨σ, rfl⟩

/-- `#Gal(ℓ/k) = f(L / K)`: the Galois group of the residue extension is generated by the
`q`-power Frobenius, of order `[ℓ : k]`. -/
-- blueprint: thm:gal-residue-bijective
theorem natCard_residueGal_eq_inertiaDeg :
    Nat.card ((𝒪[L] ⧸ 𝓂[L]) ≃ₐ[𝒪[K] ⧸ 𝓂[K]] (𝒪[L] ⧸ 𝓂[L])) = inertiaDeg K L := by
  let : Field (𝒪[K] ⧸ 𝓂[K]) := Ideal.Quotient.field _
  let : Field (𝒪[L] ⧸ 𝓂[L]) := Ideal.Quotient.field _
  have := Fintype.ofFinite (𝒪[K] ⧸ 𝓂[K])
  rw [inertiaDeg, Ideal.inertiaDeg_eq_of_isMaximal 𝓂[K] 𝓂[L],
    ← Nat.card_congr (Equiv.ofBijective _
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L]))),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `L / K` unramified, reduction `Gal(L/K) → Gal(ℓ/k)` is an isomorphism. -/
-- blueprint: thm:gal-residue-bijective
theorem IsUnramified.galResidueHom_bijective (h : IsUnramified K L) :
    Function.Bijective (galResidueHom K L) := by
  have := h.isGalois
  refine (galResidueHom_surjective K L).bijective_of_nat_card_le ?_
  rw [natCard_residueGal_eq_inertiaDeg, IsGalois.card_aut_eq_finrank,
    (isUnramified_iff_inertiaDeg_eq_finrank K L).mp h]

/-- `galResidueHom σ` is induced by `σ` on representatives. -/
-- blueprint: def:gal-residue-hom
theorem galResidueHom_apply_mk (σ : Gal(L/K)) (x : 𝒪[L]) :
    galResidueHom K L σ (Ideal.Quotient.mk 𝓂[L] x) = Ideal.Quotient.mk 𝓂[L] (σ • x) := rfl

/-- The reduction of an arithmetic Frobenius at `𝓂[L]` is the `q`-power map of `ℓ`. -/
-- blueprint: def:frobenius
theorem galResidueHom_apply_of_isArithFrobAt {σ : Gal(L/K)}
    (hσ : IsArithFrobAt 𝒪[K] σ 𝓂[L]) (x : 𝒪[L] ⧸ 𝓂[L]) :
    galResidueHom K L σ x = x ^ Nat.card (𝒪[K] ⧸ 𝓂[K]) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [galResidueHom_apply_mk, Ideal.over_def 𝓂[L] 𝓂[K]]
  exact hσ.mk_apply x

/-- For `L / K` unramified, `Frob_{L/K}` is the unique arithmetic Frobenius at `𝓂[L]`. -/
-- blueprint: def:frobenius
theorem IsUnramified.eq_frobenius (h : IsUnramified K L) [IsGalois K L] {σ : Gal(L/K)}
    (hσ : IsArithFrobAt 𝒪[K] σ 𝓂[L]) : σ = frobenius K L := by
  refine h.galResidueHom_bijective.1 (AlgEquiv.ext fun x => ?_)
  rw [galResidueHom_apply_of_isArithFrobAt K L hσ,
    galResidueHom_apply_of_isArithFrobAt K L (isArithFrobAt_frobenius K L)]

/-- `Frob_{L/K}` reduces to the `q`-power Frobenius `x ↦ x ^ q` of `ℓ / k`. -/
-- blueprint: thm:frobenius-generator
theorem galResidueHom_frobenius [IsGalois K L] :
    letI : Field (𝒪[K] ⧸ 𝓂[K]) := Ideal.Quotient.field _
    letI : Field (𝒪[L] ⧸ 𝓂[L]) := Ideal.Quotient.field _
    letI := Fintype.ofFinite (𝒪[K] ⧸ 𝓂[K])
    galResidueHom K L (frobenius K L) =
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L]) := by
  let : Field (𝒪[K] ⧸ 𝓂[K]) := Ideal.Quotient.field _
  let : Field (𝒪[L] ⧸ 𝓂[L]) := Ideal.Quotient.field _
  let := Fintype.ofFinite (𝒪[K] ⧸ 𝓂[K])
  ext x
  rw [galResidueHom_apply_of_isArithFrobAt K L (isArithFrobAt_frobenius K L),
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

/-- For `L / K` unramified, `Frob_{L/K}` generates `Gal(L/K)`. -/
-- blueprint: thm:frobenius-generator
theorem IsUnramified.zpowers_frobenius (h : IsUnramified K L) [IsGalois K L] :
    Subgroup.zpowers (frobenius K L) = ⊤ := by
  let : Field (𝒪[K] ⧸ 𝓂[K]) := Ideal.Quotient.field _
  let : Field (𝒪[L] ⧸ 𝓂[L]) := Ideal.Quotient.field _
  let := Fintype.ofFinite (𝒪[K] ⧸ 𝓂[K])
  refine eq_top_iff.mpr fun σ _ => ?_
  obtain ⟨⟨n, _⟩, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L])).2 (galResidueHom K L σ)
  refine ⟨n, h.galResidueHom_bijective.1 ?_⟩
  simp only [zpow_natCast, map_pow]
  rw [galResidueHom_frobenius K L]
  exact hn

/-- For `L / K` unramified of degree `n`, `Frob_{L/K}` has order `n`. -/
-- blueprint: thm:frobenius-generator
theorem IsUnramified.orderOf_frobenius (h : IsUnramified K L) [IsGalois K L] :
    orderOf (frobenius K L) = finrank K L := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (fun σ => by rw [h.zpowers_frobenius]; trivial),
    IsGalois.card_aut_eq_finrank]

/-- The Galois group of a finite unramified extension is cyclic. -/
-- blueprint: thm:frobenius-generator
theorem IsUnramified.isCyclic (h : IsUnramified K L) : IsCyclic Gal(L/K) := by
  have := h.isGalois
  exact ⟨frobenius K L, fun σ => by
    have : σ ∈ Subgroup.zpowers (frobenius K L) := by rw [h.zpowers_frobenius]; trivial
    exact this⟩

section Compositum

variable {K L}
variable (M : Type) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M]
variable (N : Type) [Field N] [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
  [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
  [ValuativeExtension L N] [FiniteDimensional L N]

/-- Unramified base change: if `L / K` is finite and `M / K` is unramified, then the compositum
`N = LM` is unramified over `L`. The compositum is encoded by the scalar towers `K → L → N`,
`K → M → N` together with the hypothesis that `N` is generated by (the images of) `L` and `M`. -/
-- blueprint: thm:unramified-compositum
theorem IsUnramified.sup (hM : IsUnramified K M)
    (hN : (IsScalarTower.toAlgHom K L N).fieldRange ⊔ (IsScalarTower.toAlgHom K M N).fieldRange =
      ⊤) :
    IsUnramified L N := by
  classical
  set Q := Nat.card 𝓀[K] ^ finrank K M with hQdef
  have hs : IsSplittingField K M (X ^ Q - X : K[X]) := hM.isSplittingField
  have hQ1 : 1 < Q := Nat.one_lt_pow finrank_pos.ne' Finite.one_lt_card
  have hQN : ((Q : ℕ) : 𝒪[N]) ∈ 𝓂[N] := by
    have h := natCast_card_residueField_mem_maximalIdeal K L
    have h' : ((Nat.card 𝓀[K] : ℕ) : 𝒪[N]) ∈ 𝓂[N] := by
      simpa using map_nonunit (algebraMap 𝒪[L] 𝒪[N]) _ h
    rw [hQdef, Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ h' _ finrank_pos
  set P : L[X] := X ^ Q - X with hPdef
  have hP0 : P ≠ 0 := (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hQ1)).ne_zero
  have hPN : P.map (algebraMap L N) = ((X ^ Q - X : K[X]).map (algebraMap K M)).map
      (algebraMap M N) := by simp [P]
  have hsplit : (P.map (algebraMap L N)).Splits := hPN ▸ hs.splits.map _
  -- every element of `N` lies in the field generated over `L` by the roots of `P`
  have htop : IntermediateField.adjoin L (P.rootSet N) = ⊤ := by
    set F := IntermediateField.adjoin L (P.rootSet N)
    have hL : (IsScalarTower.toAlgHom K L N).fieldRange ≤ F.restrictScalars K := by
      rintro _ ⟨a, rfl⟩
      exact F.algebraMap_mem a
    have hM' : (IsScalarTower.toAlgHom K M N).fieldRange ≤ F.restrictScalars K := by
      have hadj : IntermediateField.adjoin K ((X ^ Q - X : K[X]).rootSet M) = ⊤ := by
        apply IntermediateField.toSubalgebra_injective
        rw [IntermediateField.adjoin_toSubalgebra, IntermediateField.top_toSubalgebra]
        exact hs.adjoin_rootSet
      rw [AlgHom.fieldRange_eq_map, ← hadj, IntermediateField.adjoin_map,
        IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, hr, rfl⟩
      refine IntermediateField.subset_adjoin L _ ?_
      rw [mem_rootSet] at hr ⊢
      refine ⟨hP0, ?_⟩
      have hrQ : r ^ Q = r := by simpa [sub_eq_zero] using hr.2
      rw [hPdef, map_sub, map_pow, aeval_X, ← map_pow, hrQ, sub_self]
    exact IntermediateField.restrictScalars_injective K
      (top_le_iff.mp (hN ▸ sup_le hL hM'))
  have hspl : IsSplittingField L N P :=
    ⟨hsplit, by
      rw [← IntermediateField.adjoin_toSubalgebra, htop, IntermediateField.top_toSubalgebra]⟩
  have hsep : P.Separable := by
    rw [← separable_map (algebraMap L N), ← nodup_roots_iff_of_splits (map_ne_zero hP0) hsplit]
    simpa [P] using nodup_roots_X_pow_sub_X N hQ1 hQN
  have : IsGalois L N := IsGalois.of_separable_splitting_field hsep
  -- reduction `Gal(N/L) → Gal(ℓ_N/ℓ_L)` is injective: an automorphism acting trivially on the
  -- residue field fixes every root of `P` (their residues are distinct), hence is trivial
  have hinj : Function.Injective (galResidueHom L N) := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have hroot : ∀ r ∈ P.rootSet N, σ r = r := by
      intro r hr
      have hrQ : r ^ Q = r := by
        rw [mem_rootSet, hPdef] at hr
        simpa [sub_eq_zero] using hr.2
      have hri := mem_integer_of_pow_eq_self N hQ1 hrQ
      have hσr : (σ r) ^ Q = σ r := by rw [← map_pow, hrQ]
      have hσri := mem_integer_of_pow_eq_self N hQ1 hσr
      have := IsLocalRing.eq_of_pow_eq_self_of_sub_mem hQN (r := ⟨σ r, hσri⟩) (s := ⟨r, hri⟩)
        (Subtype.ext (by simpa using hσr)) (Subtype.ext (by simpa using hrQ)) ?_
      · exact congrArg Subtype.val this
      rw [← Ideal.Quotient.eq]
      have h1 := galResidueHom_apply_mk L N σ ⟨r, hri⟩
      rw [hσ] at h1
      exact h1.symm
    have : (σ : N →ₐ[L] N) = AlgHom.id L N := by
      refine AlgHom.ext_of_adjoin_eq_top ?_ (fun r hr => hroot r hr)
      rw [← IntermediateField.adjoin_toSubalgebra, htop, IntermediateField.top_toSubalgebra]
    exact AlgEquiv.ext fun x => DFunLike.congr_fun this x
  rw [isUnramified_iff_inertiaDeg_eq_finrank]
  have h1 : finrank L N ≤ inertiaDeg L N := by
    rw [← IsGalois.card_aut_eq_finrank, ← natCard_residueGal_eq_inertiaDeg]
    have : Finite ((𝒪[N] ⧸ 𝓂[N]) ≃ₐ[𝒪[L] ⧸ 𝓂[L]] (𝒪[N] ⧸ 𝓂[N])) :=
      Finite.of_injective _ DFunLike.coe_injective
    exact Nat.card_le_card_of_injective _ hinj
  have hef := ramificationIdx_mul_inertiaDeg L N
  have he : ramificationIdx L N ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hef
    exact finrank_pos.ne' hef.symm
  have h2 : inertiaDeg L N ≤ finrank L N := by
    rw [← hef]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
  omega

include K L in
omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [FiniteDimensional K L]
  [TopologicalSpace M] [IsNonarchimedeanLocalField M] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N] [FiniteDimensional L N] in
/-- For `K ⊆ L ⊆ N` and `K ⊆ M ⊆ N` with `M / K` finite, `M → N` maps `𝒪[M]` into `𝒪[N]`:
an integer of `M` is integral over `𝒪[K]`, hence over `𝒪[L]`, hence `≤ᵥ 1` in `N`. -/
-- blueprint: thm:unramified-compositum
theorem algebraMap_mem_integer_of_mem_integer {x : M} (hx : x ∈ 𝒪[M]) :
    algebraMap M N x ∈ 𝒪[N] := by
  obtain ⟨p, hp, hpx⟩ := Algebra.IsIntegral.isIntegral (R := 𝒪[K]) (⟨x, hx⟩ : 𝒪[M])
  rw [Valuation.mem_integer_iff, ← (valuation N).vle_one_iff]
  refine vle_one_of_eval_eq_zero (p := p.map ((algebraMap K N).comp (algebraMap 𝒪[K] K)))
    (hp.map _) (fun n => ?_) ?_
  · rw [coeff_map, RingHom.comp_apply, IsScalarTower.algebraMap_apply K L N,
      ← map_one (algebraMap L N), ValuativeExtension.vle_iff_vle, ← map_one (algebraMap K L),
      ValuativeExtension.vle_iff_vle, (valuation K).vle_one_iff]
    exact (p.coeff n).2
  · have h := congrArg ((algebraMap M N).comp (𝒪[M]).subtype) hpx
    rw [hom_eval₂, map_zero] at h
    rw [eval_map, ← h]
    congr 1
    ext c
    exact IsScalarTower.algebraMap_apply K M N c

include K L in
omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [FiniteDimensional K L]
  [FiniteDimensional L N] in
/-- In the situation of `LocalField.algebraMap_mem_integer_of_mem_integer`, an integer of `M`
whose image lies in `𝓂[N]` lies in `𝓂[M]` (units of `𝒪[M]` map to units of `𝒪[N]`). -/
-- blueprint: thm:unramified-compositum
theorem mem_maximalIdeal_of_algebraMap_mem {y : 𝒪[M]}
    (hy : (⟨algebraMap M N y, algebraMap_mem_integer_of_mem_integer (K := K) (L := L) M N y.2⟩ :
      𝒪[N]) ∈ 𝓂[N]) : y ∈ 𝓂[M] := by
  by_contra h
  have hu : IsUnit y := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  refine (IsLocalRing.mem_maximalIdeal _).mp hy (IsUnit.of_mul_eq_one
    ⟨algebraMap M N z, algebraMap_mem_integer_of_mem_integer (K := K) (L := L) M N z.2⟩ ?_)
  apply Subtype.ext
  simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one, ← map_mul, ← MulMemClass.coe_mul, hz,
    map_one]

/-- Frobenius under base change: for `L / K` finite, `M / K` unramified and `N / L` unramified
with `M ⊆ N` (compatibly over `K`), `Frob_{N/L}|_M = Frob_{M/K} ^ f(L/K)`. (The proof only
uses that `Frob_{N/L}` is an arithmetic Frobenius at `𝓂[N]`; the unramifiedness of `N / L` is what
makes `Frob_{N/L}` canonical, `LocalField.IsUnramified.eq_frobenius`.) -/
-- blueprint: thm:unramified-compositum
theorem frobenius_restrict (hM : IsUnramified K M) (_hN : IsUnramified L N) [IsGalois K M]
    [IsGalois L N] :
    AlgEquiv.restrictNormalHom M (AlgEquiv.restrictScalarsHom K (frobenius L N)) =
      frobenius K M ^ inertiaDeg K L := by
  set τ := AlgEquiv.restrictNormalHom M (AlgEquiv.restrictScalarsHom K (frobenius L N)) with hτ
  set q := Nat.card (𝒪[K] ⧸ 𝓂[K])
  -- `Frob_{M/K} ^ n` reduces to `x ↦ x ^ (q ^ n)`
  have hF : ∀ (n : ℕ) (y : 𝒪[M] ⧸ 𝓂[M]),
      galResidueHom K M (frobenius K M ^ n) y = y ^ (q ^ n) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ, map_mul, AlgEquiv.mul_apply,
        galResidueHom_apply_of_isArithFrobAt K M (isArithFrobAt_frobenius K M), ih, ← pow_mul,
        pow_succ, mul_comm]
  -- reduction is injective on `Gal(M/K)`; on `𝒪[M]`, `Frob_{N/L}` is `x ↦ x ^ #ℓ_L` modulo
  -- `𝓂[N]`, hence modulo `𝓂[M]`, and `#ℓ_L = q ^ f(L/K)`
  refine hM.galResidueHom_bijective.1 (AlgEquiv.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hF, galResidueHom_apply_mk, ← map_pow, Ideal.Quotient.eq]
  apply mem_maximalIdeal_of_algebraMap_mem (K := K) (L := L) M N
  have h := isArithFrobAt_frobenius L N
    ⟨algebraMap M N x, algebraMap_mem_integer_of_mem_integer (K := K) (L := L) M N x.2⟩
  rw [← Ideal.over_def 𝓂[N] 𝓂[L]] at h
  have hq : Nat.card (𝒪[L] ⧸ 𝓂[L]) = q ^ inertiaDeg K L :=
    natCard_residueField_eq_pow_inertiaDeg K L
  rw [hq, MulSemiringAction.toAlgHom_apply] at h
  convert h using 1
  apply Subtype.ext
  simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, map_sub, map_pow, coe_smul_integer]
  -- `τ` is `Frob_{N/L}` restricted to `M`
  rw [hτ, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply, AlgEquiv.restrictNormal_commutes,
    AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply]

end Compositum

end LocalField
