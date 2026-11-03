/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Existence.NormSubgroup
public import LocalClassFieldTheory.UnitsCohomology.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Kummer theory for the local existence theorem

For `n ≠ 0` in a local field `K`, Hensel's lemma makes the units close to `1` into `n`-th powers,
so `Kˣⁿ` has finite index in `Kˣ`. For `n ≠ 0` in a field `K` with `Kˣ / Kˣⁿ` finite, some finite
Galois `L / K` contains an `n`-th root of every element of `K`; if moreover `K` contains the
`n`-th roots of unity, Kummer theory in counting form puts the kernel of every surjection
`Kˣ → Gal(L/K)ᵃᵇ` inside `Kˣⁿ`. With the norm residue isomorphism this gives `N_{L/K}(Lˣ) ≤ Kˣⁿ`.

## Main statements

* `IsAdicComplete.exists_eq_add_mul_eval`: if `R` is `I`-adically complete and `c ∈ I`, then
  `y = t + c h(y)` has a solution for every `h ∈ R[X]` (a Hensel lemma with no monic polynomial).
* `LocalField.exists_forall_exists_pow_eq`: for `n ≠ 0` in a local field `K`, the units close to
  `1` are `n`-th powers.
* `LocalField.finiteIndex_range_powMonoidHom`: for `n ≠ 0` in a local field `K`, `Kˣⁿ` has
  finite index in `Kˣ`.
* `exists_isGalois_forall_exists_pow_eq`: if `n ≠ 0` in a field `K` and `Kˣ / Kˣⁿ` is finite,
  some finite Galois `L / K` contains an `n`-th root of every element of `K`.
* `IsGalois.ker_le_range_powMonoidHom`: Kummer theory in counting form; if `K` contains the
  `n`-th roots of unity and every element of `K` has an `n`-th root in `L`, every surjection
  `Kˣ → Gal(L/K)ᵃᵇ` has kernel inside `Kˣⁿ`.

## Implementation notes

This file formalises blueprint chapter `chap:deliverables`, section "The local existence theorem"
(the Kummer step).

## References

* J.-P. Serre, *Local Fields*, Chapter XIV

## Tags

Kummer theory, Hensel's lemma, local field, roots of unity, local existence theorem
-/

@[expose] public section

open ValuativeRel Module Polynomial

namespace IsGalois

/-- **Kummer theory, counting form.** Let `K` contain the `n`-th roots of unity and let `L / K`
be finite Galois such that every element of `K` has an `n`-th root in `L`. Then every surjective
homomorphism `r : Kˣ → Gal(L/K)ᵃᵇ` has kernel contained in `Kˣⁿ`. Indeed the Kummer pairing
`a ↦ (σ ↦ σ(ⁿ√a) / ⁿ√a)` embeds `Kˣ / Kˣⁿ` into the characters `Kˣ / (ker r · Kˣⁿ) → μₙ`, which
are as many as the elements of the finite group `Kˣ / (ker r · Kˣⁿ)` of exponent dividing `n`;
so `ker r · Kˣⁿ = Kˣⁿ`. -/
-- blueprint: thm:kummer-counting
theorem ker_le_range_powMonoidHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hL : ∀ a : K, ∃ α : L, α ^ n = algebraMap K L a)
    (r : Kˣ →* Abelianization Gal(L/K)) (hr : Function.Surjective r) :
    r.ker ≤ (powMonoidHom n : Kˣ →* Kˣ).range := by
  classical
  set P := (powMonoidHom n : Kˣ →* Kˣ).range
  -- the `n`-th roots of unity of `L` lie in `K`
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) n := hζ.map_of_injective (algebraMap K L).injective
  have hμ (x : L) (hx : x ^ n = 1) : ∃ c : K, algebraMap K L c = x := by
    obtain ⟨i, -, rfl⟩ := hζL.eq_pow_of_pow_eq_one hx
    exact ⟨ζ ^ i, map_pow _ _ _⟩
  -- a choice of `n`-th roots `α a` of the `a ∈ Kˣ`
  choose α hα using fun a : Kˣ => hL a
  have hα0 (a : Kˣ) : α a ≠ 0 := fun h => by
    have := hα a
    rw [h, zero_pow (NeZero.ne n), eq_comm, map_eq_zero] at this
    exact a.ne_zero this
  -- `σ(α a) / α a` is an `n`-th root of unity, hence in `K`
  have hpow (a : Kˣ) (σ : Gal(L/K)) : (σ (α a) / α a) ^ n = 1 := by
    rw [div_pow, ← map_pow, hα, AlgEquiv.commutes, div_self]
    simp
  -- the Kummer character `κ a : σ ↦ σ(α a) / α a` of `Gal(L/K)`
  let κ (a : Kˣ) : Gal(L/K) →* Lˣ :=
    { toFun σ := Units.mk0 (σ (α a) / α a) (div_ne_zero (by simpa using hα0 a) (hα0 a))
      map_one' := by
        ext
        simp only [Units.val_mk0, AlgEquiv.one_apply, Units.val_one]
        exact div_self (hα0 a)
      map_mul' σ τ := by
        ext
        obtain ⟨c, hc⟩ := hμ _ (hpow a τ)
        have hτ : τ (α a) = algebraMap K L c * α a := by rw [hc, div_mul_cancel₀ _ (hα0 a)]
        have := hα0 a
        simp only [AlgEquiv.mul_apply, Units.val_mul, Units.val_mk0]
        rw [hτ, map_mul, AlgEquiv.commutes]
        field_simp }
  have hκ (a : Kˣ) (σ : Gal(L/K)) : ((κ a σ : Lˣ) : L) = σ (α a) / α a := rfl
  -- `φ a = κ a ∘ r : Kˣ → Lˣ` kills `S = ker r · Kˣⁿ`
  let φ (a : Kˣ) : Kˣ →* Lˣ := (Abelianization.lift (κ a)).comp r
  have hφn (a x : Kˣ) : φ a x ^ n = 1 := by
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (r x)
    simp only [φ, MonoidHom.comp_apply, ← hσ]
    ext
    rw [Units.val_pow_eq_pow_val]
    exact hpow a σ
  set S := r.ker ⊔ P
  have hS (a : Kˣ) : S ≤ (φ a).ker := sup_le
    (fun x hx => by simp [φ, MonoidHom.mem_ker.1 hx])
    (by
      rintro _ ⟨y, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
      exact hφn a y)
  -- `Kˣ / Kˣⁿ` injects into the characters of `Kˣ / S`
  let Φ : Kˣ ⧸ P → (Kˣ ⧸ S →* Lˣ) := fun q => QuotientGroup.lift S (φ q.out) (hS q.out)
  have hΦ : Function.Injective Φ := by
    intro q q' hqq'
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    set a := q.out
    set b := q'.out
    -- the Kummer characters of `a` and `b` agree
    have hab (σ : Gal(L/K)) : κ a σ = κ b σ := by
      obtain ⟨x, hx⟩ := hr (Abelianization.of σ)
      have := congrArg (fun f => f (x : Kˣ ⧸ S)) hqq'
      simpa [Φ, φ, QuotientGroup.lift_mk, hx] using this
    -- so `α b / α a` is fixed by `Gal(L/K)`, hence `= c ∈ K`, and `a⁻¹ b = cⁿ`
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (α b / α a)).2
      fun σ => by
        have := congrArg Units.val (hab σ)
        rw [hκ, hκ, div_eq_div_iff (hα0 a) (hα0 b)] at this
        rw [map_div₀, div_eq_div_iff ((map_ne_zero σ).2 (hα0 a)) (hα0 a)]
        linear_combination -this
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, div_eq_zero_iff] at hc
      exact hc.elim (hα0 b) (hα0 a)
    refine ⟨Units.mk0 c hc0, Units.ext ((algebraMap K L).injective ?_)⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hc, div_pow, hα, hα,
      Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, div_eq_inv_mul]
  -- counting: `[Kˣ : Kˣⁿ] ≤ #(Kˣ / S →* Lˣ) = [Kˣ : S]`
  have : Finite (Abelianization Gal(L/K)) :=
    Finite.of_surjective _ (QuotientGroup.mk_surjective (s := commutator Gal(L/K)))
  have : r.ker.FiniteIndex := Subgroup.finiteIndex_ker r
  have : S.FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have : Finite (Kˣ ⧸ S) := Subgroup.finite_quotient_of_finiteIndex
  have hexp : Monoid.exponent (Kˣ ⧸ S) ∣ n := Monoid.exponent_dvd_of_forall_pow_eq_one fun q =>
    QuotientGroup.induction_on q fun x => by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_right ⟨x, rfl⟩
  have : HasEnoughRootsOfUnity L n := ⟨⟨_, hζL⟩, rootsOfUnity.isCyclic L n⟩
  have : HasEnoughRootsOfUnity L (Monoid.exponent (Kˣ ⧸ S)) := .of_dvd L hexp
  have hcard := (Nat.card_le_card_of_injective Φ hΦ).trans_eq
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Kˣ ⧸ S) L)
  have : P.FiniteIndex := by
    have : Finite (Kˣ ⧸ P) := Finite.of_injective Φ hΦ
    exact Subgroup.finiteIndex_of_finite_quotient
  have hindex : P.index = S.index := le_antisymm hcard
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      (Subgroup.index_dvd_of_le le_sup_right))
  have hPS : P = S := Subgroup.eq_of_index_dvd_index le_sup_right hindex.dvd
  exact le_sup_left.trans hPS.ge

end IsGalois

/-- **Kummer extensions.** If `n ≠ 0` in `K` and `Kˣ / Kˣⁿ` is finite, there is a finite Galois
extension `L / K` in which every element of `K` has an `n`-th root: the splitting field of
`∏ (Xⁿ - a)`, over representatives `a` of `Kˣ / Kˣⁿ`. -/
-- blueprint: thm:kummer-extension
theorem exists_isGalois_forall_exists_pow_eq {K : Type} [Field K] (n : ℕ) (hn : (n : K) ≠ 0)
    [(powMonoidHom n : Kˣ →* Kˣ).range.FiniteIndex] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      ∀ a : K, ∃ α : L, α ^ n = algebraMap K L a := by
  classical
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  set P := (powMonoidHom n : Kˣ →* Kˣ).range
  have : Finite (Kˣ ⧸ P) := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (Kˣ ⧸ P) := Fintype.ofFinite _
  -- `F = ∏ (Xⁿ - a)` over representatives `a` of `Kˣ / Kˣⁿ`
  let s : Finset Kˣ := Finset.univ.image fun q : Kˣ ⧸ P => q.out
  let f : Kˣ → K[X] := fun a => X ^ n - C (a : K)
  let F : K[X] := ∏ a ∈ s, f a
  have hF : F.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_pow_sub_C _ hn0
  -- `F` is separable: the factors are separable and pairwise coprime
  have hsep : F.Separable := by
    refine separable_prod' (fun a _ b _ hab => ?_)
      fun a _ => separable_X_pow_sub_C (a : K) hn a.ne_zero
    have hc : (b : K) - a ≠ 0 := sub_ne_zero.2 fun h => hab (Units.ext h).symm
    refine ⟨C ((b : K) - a)⁻¹, -C ((b : K) - a)⁻¹, ?_⟩
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
    simp only [f, sub_sub_sub_cancel_left, ← C_sub, ← C_mul, inv_mul_cancel₀ hc, C_1]
  -- `L` = the splitting field of `F`
  refine ⟨F.SplittingField, inferInstance, inferInstance, inferInstance,
    IsGalois.of_separable_splitting_field hsep, fun a => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by rw [zero_pow hn0, map_zero]⟩
  -- `a = a' bⁿ` with `a' ∈ s` the representative of the class of `a`
  set a' : Kˣ := (QuotientGroup.mk (Units.mk0 a ha) : Kˣ ⧸ P).out
  have ha's : a' ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨b, hb⟩ : a'⁻¹ * Units.mk0 a ha ∈ P := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  -- `Xⁿ - a'` divides `F`, so it splits in `L`: let `β` be a root
  have hsplit : Splits ((f a').map (algebraMap K F.SplittingField)) :=
    (SplittingField.splits F).of_dvd (hF.map _).ne_zero
      (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem f ha's))
  have hdeg : ((f a').map (algebraMap K F.SplittingField)).degree ≠ 0 := by
    rw [degree_map, degree_X_pow_sub_C (Nat.pos_of_ne_zero hn0)]
    exact_mod_cast hn0
  obtain ⟨β, hβ⟩ := hsplit.exists_eval_eq_zero hdeg
  simp only [f, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow,
    eval_X, eval_C, sub_eq_zero] at hβ
  refine ⟨β * algebraMap K _ (b : K), ?_⟩
  rw [mul_pow, hβ, ← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val]
  congr 1
  have : (b ^ n : Kˣ) = a'⁻¹ * Units.mk0 a ha := hb
  rw [this, ← Units.val_mul, mul_inv_cancel_left, Units.val_mk0]

/-- **Fixed points in complete rings.** If `R` is `I`-adically complete, `h ∈ R[X]`, `t ∈ R`
and `c ∈ I`, then `y = t + c h(y)` has a solution: the iteration `yₖ₊₁ = t + c h(yₖ)` converges,
as `c (h(a) - h(b)) ∈ I (a - b)`. (A form of Hensel's lemma that needs no monic polynomial.) -/
-- blueprint: thm:units-pow-hensel
theorem IsAdicComplete.exists_eq_add_mul_eval {R : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (h : R[X]) (t : R) {c : R} (hc : c ∈ I) :
    ∃ y : R, y = t + c * h.eval y := by
  -- the iteration `y₀ = t`, `yₖ₊₁ = t + c h(yₖ)`
  let y : ℕ → R := fun k => Nat.rec t (fun _ z => t + c * h.eval z) k
  have hy0 : y 0 = t := rfl
  have hy (k : ℕ) : y (k + 1) = t + c * h.eval (y k) := rfl
  -- `c (h(a) - h(b)) ∈ Iᵏ⁺¹` if `a - b ∈ Iᵏ`
  have hlip (a b : R) (k : ℕ) (hab : a - b ∈ I ^ k) :
      c * (h.eval a - h.eval b) ∈ I ^ (k + 1) := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub a b h
    rw [hd, ← mul_assoc, pow_succ']
    exact Ideal.mul_mem_right d _ (Ideal.mul_mem_mul hc hab)
  -- `yₖ₊₁ - yₖ ∈ Iᵏ⁺¹`
  have hdiff (k : ℕ) : y (k + 1) - y k ∈ I ^ (k + 1) := by
    induction k with
    | zero =>
      rw [hy, hy0, zero_add, pow_one, add_sub_cancel_left]
      exact I.mul_mem_right _ hc
    | succ k ih =>
      rw [hy (k + 1), hy k, add_sub_add_left_eq_sub, ← mul_sub]
      exact hlip _ _ _ ih
  -- so `(yₖ)` is Cauchy: `yₘ ≡ yₙ mod Iᵐ` for `m ≤ n`
  have hcauchy (m n : ℕ) (hmn : m ≤ n) : y m - y n ∈ I ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have e : y m - y (m + k + 1) = (y m - y (m + k)) - (y (m + k + 1) - y (m + k)) := by ring
      rw [← add_assoc, e]
      exact Ideal.sub_mem _ (ih (Nat.le_add_right m k))
        (Ideal.pow_le_pow_right (by omega) (hdiff (m + k)))
  have hI (n : ℕ) : (I ^ n • ⊤ : Submodule R R) = I ^ n := by
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) y fun {m n} hmn => by
    rw [hI, SModEq.sub_mem]
    exact hcauchy m n hmn
  -- the limit is a fixed point: `L - t - c h(L) ∈ Iⁿ` for all `n`
  refine ⟨L, sub_eq_zero.1 (IsHausdorff.haus' (I := I) _ fun n => ?_)⟩
  rw [hI, SModEq.sub_mem, sub_zero]
  have h1 : y (n + 1) - L ∈ I ^ n := by
    have := hL (n + 1)
    rw [hI, SModEq.sub_mem] at this
    exact Ideal.pow_le_pow_right (Nat.le_succ n) this
  have h2 : c * (h.eval (y n) - h.eval L) ∈ I ^ n :=
    Ideal.pow_le_pow_right (Nat.le_succ n) (hlip _ _ _ (by
      have := hL n
      rwa [hI, SModEq.sub_mem] at this))
  have : L - (t + c * h.eval L) = -(y (n + 1) - L) + c * (h.eval (y n) - h.eval L) := by
    rw [hy]; ring
  rw [this]
  exact Ideal.add_mem _ (neg_mem h1) h2

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Hensel's lemma for `n`-th roots.** For `n ≠ 0` in `K` there is `m` such that every
`u ∈ 𝒪[K]` with `u ≡ 1 mod 𝓂[K]ᵐ` is an `n`-th power in `𝒪[K]`. (For `u = 1 + n²πt` the
polynomial `((1 + nπY)ⁿ - u) / (n²π) ≡ Y - t mod π` has a simple root mod `π`.) -/
-- blueprint: thm:units-pow-hensel
theorem exists_forall_exists_pow_eq (n : ℕ) (hn : (n : K) ≠ 0) :
    ∃ m : ℕ, ∀ u : 𝒪[K], u - 1 ∈ 𝓂[K] ^ m → ∃ x : 𝒪[K], x ^ n = u := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
  set N : 𝒪[K] := ((n' + 1 : ℕ) : 𝒪[K])
  have hN : N ≠ 0 := fun h => hn (by simpa [N] using congrArg Subtype.val h)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  -- `N²ϖ = w ϖᵐ` with `w` a unit; take this `m`
  obtain ⟨m, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (mul_ne_zero (pow_ne_zero 2 hN) hϖ.ne_zero) hϖ
  refine ⟨m, fun u hu => ?_⟩
  -- `u = 1 + N²ϖ s`
  obtain ⟨s, hs⟩ : ∃ s, u - 1 = N ^ 2 * ϖ * s := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
    obtain ⟨d, hd⟩ := hu
    refine ⟨↑w⁻¹ * d, ?_⟩
    rw [hd, hw, mul_comm (w : 𝒪[K]), mul_assoc, ← mul_assoc (w : 𝒪[K]), Units.mul_inv, one_mul]
  -- the binomial theorem: `(1 + cY)ⁿ = 1 + n c Y + c² h(Y)`, `h = Y² ∑ᵢ C(n, i + 2) cⁱ Yⁱ`
  have hbinom (c y : 𝒪[K]) : (1 + c * y) ^ (n' + 1) = 1 + N * c * y +
      c ^ 2 * (X ^ 2 * ∑ i ∈ Finset.range n',
        C (((n' + 1).choose (i + 2) : 𝒪[K]) * c ^ i) * X ^ i).eval y := by
    rw [add_comm 1, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C, one_pow, mul_one, pow_zero,
      zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, Finset.mul_sum, N]
    rw [add_assoc, add_comm]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
  -- with `c = Nϖ`, the fixed point `y = s - ϖ h(y)` gives `(1 + c y)ⁿ = 1 + N²ϖ s = u`
  obtain ⟨y, hy⟩ := IsAdicComplete.exists_eq_add_mul_eval 𝓂[K]
    (X ^ 2 * ∑ i ∈ Finset.range n', C (((n' + 1).choose (i + 2) : 𝒪[K]) * (N * ϖ) ^ i) * X ^ i)
    s (c := -ϖ) (neg_mem ((IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit))
  refine ⟨1 + N * ϖ * y, ?_⟩
  rw [hbinom (N * ϖ) y]
  linear_combination (N ^ 2 * ϖ) * hy - hs

/-- For `n ≠ 0` in `K`, the subgroup `Kˣⁿ` of `n`-th powers has finite index in `Kˣ`: it contains
the kernel of `Kˣ → ℤ/n × (𝒪[K] ⧸ 𝓂[K]ᵐ)ˣ`, `y ↦ (v_K(y), y π^{-v_K(y)})`, for `m` as in
`LocalField.exists_forall_exists_pow_eq`. -/
-- blueprint: thm:pow-subgroup-finite-index
theorem finiteIndex_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
    (powMonoidHom n : Kˣ →* Kˣ).range.FiniteIndex := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  have : NeZero n := ⟨hn0⟩
  obtain ⟨m, hm⟩ := exists_forall_exists_pow_eq K n hn
  -- `ρ : Kˣ → 𝒪[K]ˣ`, `y ↦ y π^{-v_K(y)}`
  let ψ : Kˣ →* Kˣ :=
    MonoidHom.mk' (fun y => y * uniformizerUnit K ^ (-addVal K (Additive.ofMul y)))
      fun a b => by simp only [ofMul_mul, map_add, neg_add, zpow_add, mul_mul_mul_comm]
  have hψapp (y : Kˣ) : ψ y = y * uniformizerUnit K ^ (-addVal K (Additive.ofMul y)) := rfl
  have hψ (y : Kˣ) : ψ y ∈ (Units.map (𝒪[K].subtype : 𝒪[K] →* K)).range := by
    have h : Additive.ofMul (ψ y) ∈ (addVal K).ker := by
      rw [AddMonoidHom.mem_ker, hψapp, ofMul_mul, map_add, ofMul_zpow, map_zsmul,
        addVal_uniformizerUnit, smul_eq_mul, mul_one, add_neg_cancel]
    rwa [ker_addVal] at h
  have hι : Function.Injective (Units.map (𝒪[K].subtype : 𝒪[K] →* K)) :=
    Units.map_injective Subtype.val_injective
  let ρ : Kˣ →* 𝒪[K]ˣ := (MonoidHom.ofInjective hι).symm.toMonoidHom.comp (ψ.codRestrict _ hψ)
  have hρ (y : Kˣ) : Units.map (𝒪[K].subtype : 𝒪[K] →* K) (ρ y) = ψ y :=
    MonoidHom.apply_ofInjective_symm hι _
  -- `φ : Kˣ → ℤ/n × (𝒪[K] ⧸ 𝓂[K]ᵐ)ˣ`, `y ↦ (v_K(y), ρ(y))`, has finite target
  let φ : Kˣ →* Multiplicative (ZMod n) × (𝒪[K] ⧸ 𝓂[K] ^ m)ˣ :=
    (AddMonoidHom.toMultiplicativeRight ((Int.castAddHom (ZMod n)).comp (addVal K))).prod
      ((Units.map (Ideal.Quotient.mk (𝓂[K] ^ m) : 𝒪[K] →* 𝒪[K] ⧸ 𝓂[K] ^ m)).comp ρ)
  have := Subgroup.finiteIndex_ker φ
  -- its kernel consists of `n`-th powers
  refine Subgroup.finiteIndex_of_le (H := φ.ker) fun y hy => ?_
  rw [MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one] at hy
  obtain ⟨h1, h2⟩ := hy
  -- `v_K(y) = n k`
  obtain ⟨k, hk⟩ : (n : ℤ) ∣ addVal K (Additive.ofMul y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using h1
  -- `ρ(y) = uⁿ` for a unit `u` of `𝒪[K]`
  rw [MonoidHom.comp_apply, Ideal.Quotient.units_map_mk_eq_one_iff] at h2
  obtain ⟨x, hx⟩ := hm _ h2
  have hxu : IsUnit x := (isUnit_pow_iff hn0).1 (hx ▸ (ρ y).isUnit)
  refine ⟨Units.map (𝒪[K].subtype : 𝒪[K] →* K) hxu.unit * uniformizerUnit K ^ k, ?_⟩
  -- `y = ψ(y) π^{v(y)} = uⁿ π^{nk}`
  have hy : y = ψ y * uniformizerUnit K ^ addVal K (Additive.ofMul y) := by
    rw [hψapp, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hun : Units.map (𝒪[K].subtype : 𝒪[K] →* K) hxu.unit ^ n = ψ y := by
    rw [← hρ, ← map_pow]
    congr 1
    exact Units.ext (by simpa using hx)
  rw [powMonoidHom_apply, mul_pow, hun, ← zpow_natCast, ← zpow_mul, mul_comm k, ← hk, ← hy]

end LocalField
