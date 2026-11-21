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
so `Kˣⁿ` has finite index in `Kˣ`; more precisely `[Kˣ : Kˣⁿ] = n · #μ_n(K) · q^{v_K(n)}`, where
`q` is the order of the residue field. For `n ≠ 0` in a field `K` with `Kˣ / Kˣⁿ` finite, some
finite Galois `L / K` contains an `n`-th root of every element of `K`; if moreover `K` contains the
`n`-th roots of unity, Kummer theory in counting form puts the kernel of every surjection
`Kˣ → Gal(L/K)ᵃᵇ` inside `Kˣⁿ`. With the norm residue isomorphism this gives `N_{L/K}(Lˣ) ≤ Kˣⁿ`.

## Main statements

* `IsAdicComplete.exists_eq_add_mul_eval`: if `R` is `I`-adically complete and `c ∈ I`, then
  `y = t + c h(y)` has a solution for every `h ∈ R[X]` (a Hensel lemma with no monic polynomial).
* `LocalField.exists_forall_exists_pow_eq`: for `n ≠ 0` in a local field `K`, the units close to
  `1` are `n`-th powers.
* `LocalField.finiteIndex_range_powMonoidHom`: for `n ≠ 0` in a local field `K`, `Kˣⁿ` has
  finite index in `Kˣ`.
* `LocalField.index_range_powMonoidHom`: for `n ≠ 0` in a local field `K`,
  `[Kˣ : Kˣⁿ] = n · #μ_n(K) · q^{v_K(n)}`, `q = #𝓀[K]`.
* `exists_isGalois_forall_exists_pow_eq`: if `n ≠ 0` in a field `K` and `Kˣ / Kˣⁿ` is finite,
  some finite Galois `L / K` contains an `n`-th root of every element of `K`.
* `IsGalois.ker_le_range_powMonoidHom`: Kummer theory in counting form; if `K` contains the
  `n`-th roots of unity and every element of `K` has an `n`-th root in `L`, every surjection
  `Kˣ → Gal(L/K)ᵃᵇ` has kernel inside `Kˣⁿ`.

## Implementation notes

This file formalises blueprint chapter `chap:deliverables`, section "The local existence theorem"
(the Kummer step, and the index of `Kˣⁿ`). The index formula is proved by comparing the Herbrand
quotients `[G : Gⁿ] / #G[n]` of `Kˣ`, `𝒪_Kˣ` and `1 + nπ𝒪_K`
(`Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker`), the last one by Hensel's lemma.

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
    (r : Kˣ →* Group.Abelianization Gal(L/K)) (hr : Function.Surjective r) :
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
  let φ (a : Kˣ) : Kˣ →* Lˣ := (Group.Abelianization.lift (κ a)).comp r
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
      obtain ⟨x, hx⟩ := hr (Group.Abelianization.of σ)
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
  have : Finite (Group.Abelianization Gal(L/K)) :=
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

open Finset in
/-- **The binomial theorem in Hensel form**: in a commutative ring,
`(1 + c y)ⁿ⁺¹ = 1 + (n + 1) c y + c² h(y)` with `h = X² ∑_{i < n} C(n + 1, i + 2) cⁱ Xⁱ`. -/
-- blueprint: thm:units-pow-hensel
theorem one_add_mul_pow_succ {R : Type*} [CommRing R] (n : ℕ) (c y : R) :
    (1 + c * y) ^ (n + 1) = 1 + ((n + 1 : ℕ) : R) * c * y +
      c ^ 2 * (X ^ 2 * ∑ i ∈ range n, C (((n + 1).choose (i + 2) : R) * c ^ i) * X ^ i).eval y := by
  rw [add_comm 1, add_pow, sum_range_succ', sum_range_succ']
  simp only [eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C, one_pow, mul_one, pow_zero,
    zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, mul_sum]
  rw [add_assoc, add_comm]
  congr 1
  · push_cast; ring
  · refine sum_congr rfl fun i _ => ?_
    ring

/-- **Indices of images under an endomorphism.** Let `f` be an endomorphism of a group `G` and
`H` a normal subgroup of finite index with `f(H) ≤ H`. Then
`[G : f(G)] = [H : f(H)] [ker f : ker f ∩ H]`. For the `n`-th power map of a commutative group
this is the invariance of the Herbrand quotient `[G : Gⁿ] / #G[n]` under passing to a subgroup of
finite index. -/
-- blueprint: thm:pow-subgroup-index
theorem Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker {G : Type*} [Group G] (f : G →* G)
    (H : Subgroup G) [H.Normal] [H.FiniteIndex] (hH : H.map f ≤ H) :
    f.range.index = (H.map f).relIndex H * H.relIndex f.ker := by
  have h1 := H.index_map f
  have h2 := relIndex_mul_index hH
  have h3 := relIndex_mul_index (le_sup_left : H ≤ H ⊔ f.ker)
  rw [relIndex_sup_left] at h3
  have h0 : (H ⊔ f.ker).index ≠ 0 :=
    (finiteIndex_of_le (le_sup_left : H ≤ H ⊔ f.ker)).index_ne_zero
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0)
  rw [← h1, ← h2, ← h3]
  ring

/-- In a discrete valuation ring, `#(R / xR) = #(R / 𝔪)^{v(x)}` for `x ≠ 0`: `xR = 𝔪^{v(x)}`. -/
-- blueprint: thm:pow-subgroup-index
theorem IsDiscreteValuationRing.natCard_quotient_span_singleton {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {x : R} (hx : x ≠ 0) :
    Nat.card (R ⧸ Ideal.span {x}) =
      Nat.card (IsLocalRing.ResidueField R) ^ (addVal R x).toNat := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨k, w, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  have hspan : Ideal.span {(w : R) * ϖ ^ k} = IsLocalRing.maximalIdeal R ^ k := by
    rw [Ideal.span_singleton_mul_left_unit w.isUnit, ← Ideal.span_singleton_pow,
      ← hϖ.maximalIdeal_eq]
  rw [hspan, ← Submodule.cardQuot_apply, cardQuot_pow_of_prime (not_a_field R),
    Submodule.cardQuot_apply, addVal_mul, addVal_pow, addVal_uniformizer hϖ,
    addVal_eq_zero_of_unit, zero_add, nsmul_one, ENat.toNat_natCast]
  rfl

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
  -- with `c = Nϖ`, the fixed point `y = s - ϖ h(y)` gives `(1 + c y)ⁿ = 1 + N²ϖ s = u` by the
  -- binomial theorem `(1 + cY)ⁿ = 1 + n c Y + c² h(Y)`, `h = Y² ∑ᵢ C(n, i + 2) cⁱ Yⁱ`
  obtain ⟨y, hy⟩ := IsAdicComplete.exists_eq_add_mul_eval 𝓂[K]
    (X ^ 2 * ∑ i ∈ Finset.range n', C (((n' + 1).choose (i + 2) : 𝒪[K]) * (N * ϖ) ^ i) * X ^ i)
    s (c := -ϖ) (neg_mem ((IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit))
  refine ⟨1 + N * ϖ * y, ?_⟩
  rw [one_add_mul_pow_succ]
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
  -- `φ : Kˣ → ℤ/n × (𝒪[K] ⧸ 𝓂[K]ᵐ)ˣ`, `y ↦ (v_K(y), y π^{-v_K(y)})`, has finite target
  let φ : Kˣ →* Multiplicative (ZMod n) × (𝒪[K] ⧸ 𝓂[K] ^ m)ˣ :=
    (AddMonoidHom.toMultiplicativeRight ((Int.castAddHom (ZMod n)).comp (addVal K))).prod
      ((Units.map (Ideal.Quotient.mk (𝓂[K] ^ m) : 𝒪[K] →* 𝒪[K] ⧸ 𝓂[K] ^ m)).comp (unitPart K))
  have := Subgroup.finiteIndex_ker φ
  -- its kernel consists of `n`-th powers
  refine Subgroup.finiteIndex_of_le (H := φ.ker) fun y hy => ?_
  rw [MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one] at hy
  obtain ⟨h1, h2⟩ := hy
  -- `v_K(y) = n k`
  obtain ⟨k, hk⟩ : (n : ℤ) ∣ addVal K (Additive.ofMul y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using h1
  -- `y π^{-v_K(y)} = uⁿ` for a unit `u` of `𝒪[K]`
  rw [MonoidHom.comp_apply, Ideal.Quotient.units_map_mk_eq_one_iff] at h2
  obtain ⟨x, hx⟩ := hm _ h2
  have hxu : IsUnit x := (isUnit_pow_iff hn0).1 (hx ▸ (unitPart K y).isUnit)
  refine ⟨Units.map (𝒪[K].subtype : 𝒪[K] →* K) hxu.unit * uniformizerUnit K ^ k, ?_⟩
  -- `y = (y π^{-v(y)}) π^{v(y)} = uⁿ π^{nk}`
  have hun : Units.map (𝒪[K].subtype : 𝒪[K] →* K) hxu.unit ^ n =
      Units.map (𝒪[K].subtype : 𝒪[K] →* K) (unitPart K y) := by
    rw [← map_pow]
    congr 1
    exact Units.ext (by simpa using hx)
  rw [powMonoidHom_apply, mul_pow, hun, ← zpow_natCast, ← zpow_mul, mul_comm k, ← hk,
    units_map_unitPart_mul_zpow_addVal]

/-- `[Kˣ : Kˣⁿ] = n [𝒪_Kˣ : 𝒪_Kˣⁿ]`: `Kˣⁿ` is the intersection of the kernels of
`y ↦ v_K(y) mod n` and `y ↦ y π^{-v_K(y)} mod 𝒪_Kˣⁿ`, which are surjective, the second already on
the kernel of the first. -/
-- blueprint: thm:pow-subgroup-index
theorem index_range_powMonoidHom_eq_mul_index_integerUnits (n : ℕ) :
    (powMonoidHom n : Kˣ →* Kˣ).range.index =
      n * (powMonoidHom n : 𝒪[K]ˣ →* 𝒪[K]ˣ).range.index := by
  set P := (powMonoidHom n : 𝒪[K]ˣ →* 𝒪[K]ˣ).range
  -- `ψ₁ : y ↦ v_K(y) mod n` and `ψ₂ : y ↦ y π^{-v_K(y)} mod 𝒪_Kˣⁿ`
  let ψ₁ : Kˣ →* Multiplicative (ZMod n) :=
    AddMonoidHom.toMultiplicativeRight ((Int.castAddHom (ZMod n)).comp (addVal K))
  let ψ₂ : Kˣ →* 𝒪[K]ˣ ⧸ P := (QuotientGroup.mk' P).comp (unitPart K)
  have hψ : ψ₁.ker ⊓ ψ₂.ker = (powMonoidHom n : Kˣ →* Kˣ).range := by
    ext y
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      -- `v_K(y) = n k` and `y π^{-v_K(y)} = uⁿ`, so `y = (u π^k)ⁿ`
      obtain ⟨k, hk⟩ : (n : ℤ) ∣ addVal K (Additive.ofMul y) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [ψ₁] using h1
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h2
      obtain ⟨u, hu⟩ := h2
      refine ⟨Units.map (𝒪[K].subtype : 𝒪[K] →* K) u * uniformizerUnit K ^ k, ?_⟩
      rw [powMonoidHom_apply, mul_pow, ← map_pow, ← powMonoidHom_apply, hu, ← zpow_natCast,
        ← zpow_mul, mul_comm k, ← hk, units_map_unitPart_mul_zpow_addVal]
    · rintro ⟨x, rfl⟩
      refine ⟨by simp [ψ₁, powMonoidHom_apply], ?_⟩
      rw [MonoidHom.comp_apply, powMonoidHom_apply, map_pow, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact ⟨unitPart K x, rfl⟩
  have h₁ : ψ₁.range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro a
    refine ⟨uniformizerUnit K ^ (ZMod.cast a.toAdd : ℤ), ?_⟩
    simp [ψ₁, addVal_uniformizerUnit]
  have h₂ : ψ₁.ker.map ψ₂ = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective P q
    refine ⟨Units.map (𝒪[K].subtype : 𝒪[K] →* K) u, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      have : addVal K (Additive.ofMul (Units.map (𝒪[K].subtype : 𝒪[K] →* K) u)) = 0 :=
        (ker_addVal K).ge ⟨u, rfl⟩
      simp [ψ₁, this]
    · simp [ψ₂, unitPart_units_map]
  rw [← hψ, ← Subgroup.relIndex_mul_index inf_le_left, Subgroup.inf_relIndex_left,
    Subgroup.relIndex_ker, Subgroup.index_ker, h₁, h₂, Subgroup.card_top, Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, mul_comm, Subgroup.index_eq_card]

/-- **`n`-th powers of units.** For `n ≠ 0` in `K`,
`[𝒪_Kˣ : 𝒪_Kˣⁿ] = #(𝒪_K / n𝒪_K) · #μ_n(𝒪_K)`. Let `c = nπ`. The subgroup `V = 1 + c𝒪_K` has finite
index in `𝒪_Kˣ`. By the binomial theorem `(1 + cy)ⁿ = 1 + nc (y + π h(y))` with `h(y) ∈ y²𝒪_K`, so
the `n`-th power map is injective on `V`, and by Hensel's lemma it maps `V` onto `1 + nc𝒪_K`;
finally `1 + cy ↦ y mod n` identifies `V / (1 + nc𝒪_K)` with `𝒪_K / n𝒪_K`. Conclude with
`Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker`. -/
-- blueprint: thm:pow-subgroup-index
theorem index_range_powMonoidHom_integerUnits (n : ℕ) (hn : (n : K) ≠ 0) :
    (powMonoidHom n : 𝒪[K]ˣ →* 𝒪[K]ˣ).range.index =
      Nat.card (𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])}) * Nat.card (rootsOfUnity n 𝒪[K]) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
  set N : 𝒪[K] := ((n' + 1 : ℕ) : 𝒪[K])
  have hN : N ≠ 0 := fun h => hn (by simpa [N] using congrArg Subtype.val h)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖm : ϖ ∈ 𝓂[K] := (IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  set c : 𝒪[K] := N * ϖ with hcdef
  have hc : c ≠ 0 := mul_ne_zero hN hϖ.ne_zero
  have hcm : c ∈ 𝓂[K] := Ideal.mul_mem_left _ _ hϖm
  -- the binomial theorem: `(1 + cy)ⁿ = 1 + nc (y + ϖ h(y))`, `h = Y² ∑ᵢ C(n, i + 2) cⁱ Yⁱ`
  set h : 𝒪[K][X] := X ^ 2 * ∑ i ∈ Finset.range n',
    C (((n' + 1).choose (i + 2) : 𝒪[K]) * c ^ i) * X ^ i with hhdef
  have hpow (y : 𝒪[K]) : (1 + c * y) ^ (n' + 1) = 1 + N * c * (y + ϖ * h.eval y) := by
    rw [one_add_mul_pow_succ, hcdef]
    ring
  -- `1 + a` is a unit for `a ∈ 𝓂[K]`
  have hunit {a : 𝒪[K]} (ha : a ∈ 𝓂[K]) : IsUnit (1 + a) := by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-a)
      (by rwa [← IsLocalRing.mem_maximalIdeal, neg_mem_iff])
  -- `V = 1 + c𝒪_K` and `W = 1 + nc𝒪_K`
  set V := (Units.map (Ideal.Quotient.mk (Ideal.span {c}) : 𝒪[K] →* 𝒪[K] ⧸ Ideal.span {c})).ker
  set W := (Units.map (Ideal.Quotient.mk (Ideal.span {N * c}) :
    𝒪[K] →* 𝒪[K] ⧸ Ideal.span {N * c})).ker
  have hV (u : 𝒪[K]ˣ) : u ∈ V ↔ c ∣ (u : 𝒪[K]) - 1 := by
    rw [MonoidHom.mem_ker, Ideal.Quotient.units_map_mk_eq_one_iff, Ideal.mem_span_singleton]
  have hW (u : 𝒪[K]ˣ) : u ∈ W ↔ N * c ∣ (u : 𝒪[K]) - 1 := by
    rw [MonoidHom.mem_ker, Ideal.Quotient.units_map_mk_eq_one_iff, Ideal.mem_span_singleton]
  -- the `n`-th power map sends `V` onto `W` (Hensel's lemma)
  have hmap : V.map (powMonoidHom (n' + 1)) = W := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy⟩ := (hV u).1 hu
      rw [hW, powMonoidHom_apply, Units.val_pow_eq_pow_val, sub_eq_iff_eq_add'.1 hy, hpow]
      exact ⟨y + ϖ * h.eval y, by ring⟩
    · intro w hw
      obtain ⟨t, ht⟩ := (hW w).1 hw
      obtain ⟨y, hy⟩ := IsAdicComplete.exists_eq_add_mul_eval 𝓂[K] h t (neg_mem hϖm)
      have hx : (1 + c * y) ^ (n' + 1) = w := by
        rw [hpow]
        linear_combination (N * c) * hy - ht
      have hxu := hunit (Ideal.mul_mem_right y _ hcm)
      exact ⟨hxu.unit, (hV _).2 ⟨y, by simp⟩, Units.ext (by simp [hx])⟩
  -- and is injective on `V`: `y + ϖ h(y) = y (1 + ϖ y g(y))` vanishes only at `y = 0`
  have hinj : V ⊓ (powMonoidHom (n' + 1) : 𝒪[K]ˣ →* 𝒪[K]ˣ).ker = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu, hu1⟩
    rw [Subgroup.mem_bot]
    obtain ⟨y, hy⟩ := (hV u).1 hu
    have h1 : (u : 𝒪[K]) ^ (n' + 1) = 1 := by
      simpa using congrArg Units.val (MonoidHom.mem_ker.1 hu1)
    rw [sub_eq_iff_eq_add'.1 hy, hpow, add_eq_left, mul_eq_zero] at h1
    have h2 := h1.resolve_left (mul_ne_zero hN hc)
    have h3 : y * (1 + ϖ * (y * (∑ i ∈ Finset.range n',
        C (((n' + 1).choose (i + 2) : 𝒪[K]) * c ^ i) * X ^ i).eval y)) = 0 := by
      rw [← h2, hhdef]
      simp only [eval_mul, eval_pow, eval_X]
      ring
    have hy0 : y = 0 := (mul_eq_zero.1 h3).resolve_right
      (hunit (Ideal.mul_mem_right _ _ hϖm)).ne_zero
    ext
    simp [sub_eq_iff_eq_add'.1 hy, hy0]
  -- `[V : W] = #(𝒪_K / n𝒪_K)`: `1 + cy ↦ y mod n`
  have hrel : W.relIndex V = Nat.card (𝒪[K] ⧸ Ideal.span {N}) := by
    have hex (u : V) : ∃ y, ((u : 𝒪[K]ˣ) : 𝒪[K]) - 1 = c * y := (hV u).1 u.property
    choose y hy using hex
    have hyu (u : V) {z : 𝒪[K]} (hz : ((u : 𝒪[K]ˣ) : 𝒪[K]) - 1 = c * z) : y u = z :=
      mul_left_cancel₀ hc ((hy u).symm.trans hz)
    let f : V →* Multiplicative (𝒪[K] ⧸ Ideal.span {N}) :=
      MonoidHom.mk' (fun u => Multiplicative.ofAdd (Ideal.Quotient.mk _ (y u))) fun u v => by
        rw [hyu (u * v) (z := y u + y v + c * y u * y v) (by
            rw [Subgroup.coe_mul, Units.val_mul]
            linear_combination ((v : 𝒪[K]ˣ) : 𝒪[K]) * hy u + (1 + c * y u) * hy v),
          ← ofAdd_add, ← map_add]
        refine congrArg Multiplicative.ofAdd ?_
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨ϖ * y u * y v, by rw [hcdef]; ring⟩
    have hker : f.ker = W.subgroupOf V := by
      ext u
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hW, hy u, mul_comm c,
        mul_dvd_mul_iff_right hc, MonoidHom.mk'_apply, ofAdd_eq_one,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hsurj : Function.Surjective f := by
      intro z
      obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective z.toAdd
      have hxu := hunit (Ideal.mul_mem_right t _ hcm)
      refine ⟨⟨hxu.unit, (hV _).2 ⟨t, by simp⟩⟩, ?_⟩
      rw [MonoidHom.mk'_apply, hyu _ (z := t) (by simp), ht, ofAdd_toAdd]
    rw [Subgroup.relIndex, ← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj,
      Subgroup.card_top, Nat.card_congr Multiplicative.toAdd]
  -- `V` has finite index in `𝒪_Kˣ`, as `𝒪_K / c𝒪_K` is finite
  have : Finite (𝒪[K] ⧸ Ideal.span {c}) := Nat.finite_of_card_ne_zero (by
    rw [IsDiscreteValuationRing.natCard_quotient_span_singleton hc]
    exact pow_ne_zero _ Nat.card_pos.ne')
  have : V.FiniteIndex := Subgroup.finiteIndex_ker _
  have hker : (powMonoidHom (n' + 1) : 𝒪[K]ˣ →* 𝒪[K]ˣ).ker = rootsOfUnity (n' + 1) 𝒪[K] := by
    ext u
    simp [mem_rootsOfUnity]
  rw [Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker _ V (hmap.trans_le fun u hu =>
      (hV u).2 (dvd_trans (dvd_mul_left c N) ((hW u).1 hu))), hmap, hrel,
    ← Subgroup.inf_relIndex_right, hinj, Subgroup.relIndex_bot_left, hker]

/-- `#μ_n(𝒪_K) = #μ_n(K)`: the `n`-th roots of unity of `K` have valuation `0`, so they are units
of `𝒪_K`. -/
-- blueprint: thm:pow-subgroup-index
theorem natCard_rootsOfUnity_integer (n : ℕ) (hn : n ≠ 0) :
    Nat.card (rootsOfUnity n 𝒪[K]) = Nat.card (rootsOfUnity n K) := by
  refine Nat.card_congr (Equiv.ofBijective (restrictRootsOfUnity 𝒪[K].subtype n) ⟨?_, ?_⟩)
  · intro a b hab
    ext
    simpa [restrictRootsOfUnity_coe_apply] using
      congrArg (fun z : rootsOfUnity n K => ((z : Kˣ) : K)) hab
  · rintro ⟨ζ, hζ⟩
    have h0 : addVal K (Additive.ofMul ζ) = 0 := by
      have h := congrArg (fun z => addVal K (Additive.ofMul z)) ((mem_rootsOfUnity _ _).1 hζ)
      simp only [ofMul_pow, map_nsmul, ofMul_one, map_zero, nsmul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hn)
    have hmem : Additive.ofMul ζ ∈ (addVal K).ker := h0
    rw [ker_addVal, Additive.mem_toAddSubgroup] at hmem
    obtain ⟨u, hu⟩ := hmem
    refine ⟨⟨u, ?_⟩, ?_⟩
    · rw [mem_rootsOfUnity]
      apply Units.map_injective (f := (𝒪[K].subtype : 𝒪[K] →* K)) Subtype.val_injective
      rw [map_pow, hu, map_one]
      exact (mem_rootsOfUnity _ _).1 hζ
    · ext
      simpa [restrictRootsOfUnity_coe_apply] using congrArg Units.val hu

/-- **The index of `n`-th powers.** For `n ≠ 0` in `K`,
`[Kˣ : Kˣⁿ] = n · #μ_n(K) · q^{v_K(n)}` with `q = #𝓀[K]`, i.e. `n · #μ_n(K) / |n|_K` for the
normalised absolute value `|n|_K = q^{-v_K(n)}`. (In characteristic `p` the hypothesis says
`p ∤ n`, so `v_K(n) = 0`.) It combines
`LocalField.index_range_powMonoidHom_eq_mul_index_integerUnits`,
`LocalField.index_range_powMonoidHom_integerUnits` and
`IsDiscreteValuationRing.natCard_quotient_span_singleton`. -/
-- blueprint: thm:pow-subgroup-index
theorem index_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
    (powMonoidHom n : Kˣ →* Kˣ).range.index =
      n * Nat.card (rootsOfUnity n K) *
        Nat.card (IsLocalRing.ResidueField (valuation K).integer) ^
          (addVal K (Additive.ofMul (Units.mk0 (n : K) hn))).toNat := by
  have hN : (n : 𝒪[K]) ≠ 0 := fun h => hn (by simpa using congrArg Subtype.val h)
  have hv : addVal K (Additive.ofMul (Units.mk0 (n : K) hn)) =
      ((IsDiscreteValuationRing.addVal 𝒪[K] (n : 𝒪[K])).toNat : ℤ) := by
    rw [← addVal_integer K _ hN]
    congr
  rw [index_range_powMonoidHom_eq_mul_index_integerUnits,
    index_range_powMonoidHom_integerUnits K n hn,
    IsDiscreteValuationRing.natCard_quotient_span_singleton hN,
    natCard_rootsOfUnity_integer K n fun h => hn (by rw [h, Nat.cast_zero]), hv, Int.toNat_natCast]
  ring

end LocalField
