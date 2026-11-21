/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Abelianization
public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Norm.Basic
public import LocalClassFieldTheory.FieldTheory.Galois.Infinite

/-!
# Artin–Schreier theory

Let `K` be a field of characteristic `p` and `℘(x) = x ^ p - x`, an additive endomorphism of `K`
with kernel `𝔽_p`. If `a ∉ ℘(K)`, the Artin–Schreier polynomial `X ^ p - X - a` is irreducible.
It is always separable, and it splits as soon as it has a root `β`, its roots being `β + i`,
`i ∈ 𝔽_p`. For `β ^ p - β = a ∈ K`, the extension `K⟮β⟯ / K` is finite Galois (the splitting
field of `X ^ p - X - a`), and if `a ∉ ℘(K)` then `N_{K⟮β⟯/K}(β) = a`.

The **Artin–Schreier character** `χ_a : G_K → 𝔽_p`, `σ ↦ σ(α) - α` for a root `α ∈ Kˢᵉᵖ` of
`X ^ p - X - a`, is a homomorphism with open kernel, additive in `a`, and trivial exactly for
`a ∈ ℘(K)`. It factors through the profinite abelianization `G_Kᵃᵇ`.

## Main definitions

* `SeparableClosure.artinSchreierRoot`: a root `α ∈ Kˢᵉᵖ` of `X ^ p - X - a`.
* `SeparableClosure.artinSchreierChar`: the Artin–Schreier character `χ_a : G_K → 𝔽_p`.
* `SeparableClosure.artinSchreierCharAb`: `χ_a` on the profinite abelianization `G_Kᵃᵇ`.

## Main statements

* `Polynomial.irreducible_X_pow_sub_X_sub_C`: `X ^ p - X - a` is irreducible if `a ∉ ℘(K)`.
* `Polynomial.separable_X_pow_sub_X_sub_C`: `X ^ p - X - a` is separable.
* `Polynomial.splits_X_pow_sub_X_sub_C`: `X ^ p - X - a` splits over every extension containing
  a root.
* `IntermediateField.isGalois_adjoin_simple_of_pow_sub_eq`: `K⟮β⟯ / K` is Galois if
  `β ^ p - β ∈ K`.
* `IntermediateField.norm_adjoin_simple_gen_of_pow_sub_eq`: `N_{K⟮β⟯/K}(β) = a` if
  `β ^ p - β = a` and `a ∉ ℘(K)`.
* `SeparableClosure.artinSchreierChar_add`: `χ_{a + b} = χ_a + χ_b`.
* `SeparableClosure.artinSchreierChar_eq_one_iff`: `χ_a` is trivial iff `a ∈ ℘(K)`.

## Implementation notes

The characters take values in `Multiplicative (ZMod p)`, so their additivity in `a` reads
`χ_{a + b} = χ_a * χ_b` in Lean.

This file formalises blueprint chapter `chap:deliverables`, section "The local existence theorem"
(the Artin–Schreier step).

## Tags

Artin–Schreier theory, Artin–Schreier polynomial, Artin–Schreier character, characteristic p
-/

@[expose] public section

open Polynomial IntermediateField

/-- A ring homomorphism between rings of characteristic `p` fixes the image of `ZMod p`. -/
-- blueprint: thm:artin-schreier-irreducible
theorem map_zmodCastHom {E F G : Type*} [Ring E] [Ring F] [FunLike G E F] [RingHomClass G E F]
    (p : ℕ) [CharP E p] [CharP F p] (f : G) (i : ZMod p) :
    f (ZMod.castHom (dvd_refl p) E i) = ZMod.castHom (dvd_refl p) F i :=
  RingHom.congr_fun (Subsingleton.elim ((f : E →+* F).comp (ZMod.castHom (dvd_refl p) E)) _) i

/-- In a field of characteristic `p`, if `x ^ p - x = y ^ p - y`, then `x - y ∈ 𝔽_p`: the
elements fixed by Frobenius form the prime field. -/
-- blueprint: thm:artin-schreier-irreducible
theorem CharP.exists_castHom_eq_sub_of_pow_sub_eq (p : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [CharP L p] {x y : L} (h : x ^ p - x = y ^ p - y) :
    ∃ i : ZMod p, ZMod.castHom (dvd_refl p) L i = x - y := by
  have hmem : x - y ∈ (⊥ : Subfield L) := by
    rw [Subfield.mem_bot_iff_pow_eq_self L p, sub_pow_char]
    linear_combination h
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hmem
  exact hmem

namespace Polynomial

variable {K : Type*} [Field K] (p : ℕ)

/-- `X ^ p - X - a` is separable in characteristic `p`: its derivative is `-1`. -/
-- blueprint: thm:artin-schreier-irreducible
theorem separable_X_pow_sub_X_sub_C [CharP K p] (a : K) : (X ^ p - X - C a : K[X]).Separable := by
  rw [separable_def]
  have : derivative (X ^ p - X - C a : K[X]) = -1 := by
    simp [derivative_X_pow, CharP.cast_eq_zero]
  rw [this]
  exact isCoprime_one_right.neg_right

variable [Fact p.Prime]

/-- `X ^ p - X - a` is monic. -/
-- blueprint: thm:artin-schreier-irreducible
theorem monic_X_pow_sub_X_sub_C (a : K) : (X ^ p - X - C a : K[X]).Monic := by
  rw [sub_sub]
  refine (monic_X_pow p).sub_of_left ?_
  rw [degree_X_pow, degree_X_add_C]
  exact_mod_cast (Fact.out : p.Prime).one_lt

/-- `X ^ p - X - a` has degree `p`. -/
-- blueprint: thm:artin-schreier-irreducible
theorem natDegree_X_pow_sub_X_sub_C (a : K) : (X ^ p - X - C a : K[X]).natDegree = p := by
  rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow, natDegree_X_add_C]
  exact (Fact.out : p.Prime).one_lt

/-- If `β ^ p - β = a`, then `X ^ p - X - a` splits over `E`: its roots are the `p` distinct
elements `β + i`, `i ∈ 𝔽_p`. -/
-- blueprint: thm:artin-schreier-irreducible
theorem splits_X_pow_sub_X_sub_C {E : Type*} [Field E] [Algebra K E] [CharP E p] {β : E} {a : K}
    (hβ : β ^ p - β = algebraMap K E a) :
    ((X ^ p - X - C a : K[X]).map (algebraMap K E)).Splits := by
  classical
  set f : K[X] := X ^ p - X - C a
  have hf0 : f.map (algebraMap K E) ≠ 0 := ((monic_X_pow_sub_X_sub_C p a).map _).ne_zero
  rw [splits_iff_card_roots, natDegree_map, natDegree_X_pow_sub_X_sub_C]
  refine le_antisymm ((card_roots' _).trans (by rw [natDegree_map, natDegree_X_pow_sub_X_sub_C]))
    ?_
  -- the `p` distinct elements `β + i` are roots
  set S : Finset E := Finset.univ.image fun i : ZMod p => β + ZMod.castHom (dvd_refl p) E i
  have hS : S.card = p := by
    rw [Finset.card_image_of_injective _ fun i j h => ZMod.castHom_injective E (add_left_cancel h),
      Finset.card_univ, ZMod.card]
  have hSle : S.val ≤ (f.map (algebraMap K E)).roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_roots hf0, IsRoot, eval_map_algebraMap]
    simp only [f, map_sub, map_pow, aeval_X, aeval_C]
    rw [add_pow_char, ← map_pow, ZMod.pow_card]
    linear_combination hβ
  calc p = S.val.card := hS.symm
    _ ≤ _ := Multiset.card_le_card hSle

variable [CharP K p]

/-- **Artin–Schreier polynomials.** If `a ∉ ℘(K) = {b ^ p - b}`, then `X ^ p - X - a` is
irreducible. Let `α` be a root of it, `g` its minimal polynomial and `d = deg g ≤ p`. The roots of
`g` are among the `α + i`, `i ∈ 𝔽_p`, so their sum `d α + (an element of 𝔽_p)` lies in `K`; if
`d < p` then `α ∈ K` and `a = ℘(α)`. -/
-- blueprint: thm:artin-schreier-irreducible
theorem irreducible_X_pow_sub_X_sub_C {a : K} (ha : ∀ b : K, b ^ p - b ≠ a) :
    Irreducible (X ^ p - X - C a : K[X]) := by
  set f : K[X] := X ^ p - X - C a with hf
  have hmon : f.Monic := monic_X_pow_sub_X_sub_C p a
  have hdeg : f.natDegree = p := natDegree_X_pow_sub_X_sub_C p a
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  -- a root `α` of `f` in its splitting field `L`
  set L := f.SplittingField
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hfL : (f.map (algebraMap K L)).Splits := SplittingField.splits f
  have hroot (x : L) : (f.map (algebraMap K L)).IsRoot x ↔ x ^ p - x = algebraMap K L a := by
    simp [f, sub_eq_zero]
  obtain ⟨α, hα⟩ := hfL.exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast hp0)
  have hαr : α ^ p - α = algebraMap K L a := (hroot α).1 hα
  have hint : IsIntegral K α := ⟨f, hmon, by rwa [eval₂_eq_eval_map]⟩
  -- `g = minpoly K α` divides `f`; it suffices that `deg g ≥ p`
  set g := minpoly K α
  have hgf : g ∣ f := minpoly.dvd K α (by rwa [aeval_def, eval₂_eq_eval_map])
  suffices hg : f.natDegree ≤ g.natDegree by
    rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hgf hg]
    exact minpoly.irreducible hint
  rw [hdeg]
  by_contra! hlt
  -- the roots `r` of `g` in `L` are roots of `f`, so `r - α ∈ 𝔽_p ⊆ K`
  have hgs : (g.map (algebraMap K L)).Splits :=
    hfL.of_dvd (hmon.map _).ne_zero (Polynomial.map_dvd _ hgf)
  set R := (g.map (algebraMap K L)).roots
  have hR (r : L) (hr : r ∈ R) : r - α ∈ (algebraMap K L).fieldRange := by
    have hr' : (f.map (algebraMap K L)).IsRoot r := by
      rw [mem_roots (map_ne_zero (minpoly.ne_zero hint))] at hr
      obtain ⟨q, hq⟩ := Polynomial.map_dvd (algebraMap K L) hgf
      rw [IsRoot, hq, eval_mul, hr.eq_zero, zero_mul]
    obtain ⟨i, hi⟩ := CharP.exists_castHom_eq_sub_of_pow_sub_eq p
      (((hroot r).1 hr').trans hαr.symm)
    rw [← hi, ← map_zmodCastHom p (algebraMap K L)]
    exact ⟨_, rfl⟩
  -- `deg g • α = ∑ r - ∑ (r - α) ∈ K`, and `deg g ≠ 0` in `K`
  have hcard : R.card = g.natDegree := by
    rw [← hgs.natDegree_eq_card_roots, natDegree_map]
  have hsum : R.sum ∈ (algebraMap K L).fieldRange := by
    rw [← neg_neg R.sum, ← hgs.nextCoeff_eq_neg_sum_roots_of_monic ((minpoly.monic hint).map _),
      nextCoeff_map (algebraMap K L).injective]
    exact neg_mem ⟨_, rfl⟩
  have hsplit : R.sum = (R.map (· - α)).sum + R.card • α := by
    rw [← Multiset.sum_replicate, ← Multiset.map_const', ← Multiset.sum_map_add]
    simp
  have hcα : (g.natDegree : L) * α ∈ (algebraMap K L).fieldRange := by
    rw [← hcard, ← nsmul_eq_mul, eq_sub_of_add_eq' hsplit.symm]
    exact sub_mem hsum (Subfield.multiset_sum_mem _ _ fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact hR r hr)
  have hdK : (g.natDegree : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun h => absurd (Nat.le_of_dvd (minpoly.natDegree_pos hint) h) (not_le.2 hlt)
  obtain ⟨c, hc⟩ := hcα
  -- so `α = c / deg g ∈ K` and `a = ℘(c / deg g)`
  apply ha (c / g.natDegree)
  apply (algebraMap K L).injective
  have hdL : (g.natDegree : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (_root_.map_ne_zero _).2 hdK
  have hαc : algebraMap K L (c / g.natDegree) = α := by
    rw [map_div₀, hc, map_natCast, mul_div_cancel_left₀ _ hdL]
  rw [map_sub, map_pow, hαc, hαr]

end Polynomial

namespace IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- If `β ^ p - β = a ∈ K`, then `K⟮β⟯` is a splitting field of `X ^ p - X - a`: it contains
all the roots `β + i`, `i ∈ 𝔽_p`. -/
-- blueprint: thm:artin-schreier-extension
theorem isSplittingField_adjoin_simple_of_pow_sub_eq {β : E} {a : K}
    (hβ : β ^ p - β = algebraMap K E a) : IsSplittingField K K⟮β⟯ (X ^ p - X - C a) := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hf0 : (X ^ p - X - C a : K[X]) ≠ 0 := (monic_X_pow_sub_X_sub_C p a).ne_zero
  rw [isSplittingField_iff]
  refine ⟨?_, le_antisymm (adjoin_simple_le_iff.2 (subset_adjoin _ _ ?_)) ?_⟩
  · exact splits_X_pow_sub_X_sub_C p (β := AdjoinSimple.gen K β) (Subtype.ext (by simpa using hβ))
  · rw [mem_rootSet]
    refine ⟨hf0, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hβ, sub_self]
  · rw [adjoin_le_iff]
    intro x hx
    rw [mem_rootSet] at hx
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hx
    obtain ⟨i, hi⟩ := CharP.exists_castHom_eq_sub_of_pow_sub_eq p (hx.2.trans hβ.symm)
    rw [← sub_add_cancel x β, ← hi, ← map_zmodCastHom p (algebraMap K E)]
    exact add_mem (algebraMap_mem _ _) (mem_adjoin_simple_self K β)

/-- If `β ^ p - β = a ∈ K`, then `K⟮β⟯ / K` is Galois: it is the splitting field of the separable
polynomial `X ^ p - X - a`. -/
-- blueprint: thm:artin-schreier-extension
theorem isGalois_adjoin_simple_of_pow_sub_eq {β : E} {a : K}
    (hβ : β ^ p - β = algebraMap K E a) : IsGalois K K⟮β⟯ := by
  have := isSplittingField_adjoin_simple_of_pow_sub_eq p hβ
  exact IsGalois.of_separable_splitting_field (separable_X_pow_sub_X_sub_C p a)

/-- If `β ^ p - β = a ∈ K`, then `K⟮β⟯ / K` is finite. -/
-- blueprint: thm:artin-schreier-extension
theorem finiteDimensional_adjoin_simple_of_pow_sub_eq {β : E} {a : K}
    (hβ : β ^ p - β = algebraMap K E a) : FiniteDimensional K K⟮β⟯ := by
  have := isSplittingField_adjoin_simple_of_pow_sub_eq p hβ
  exact IsSplittingField.finiteDimensional _ (X ^ p - X - C a)

/-- If `β ^ p - β = a` with `a ∉ ℘(K)`, then `N_{K⟮β⟯/K}(β) = a`: the minimal polynomial of `β`
is `X ^ p - X - a`, whose constant coefficient is `-a`, and `(-1) ^ p = -1` in characteristic
`p`. -/
-- blueprint: thm:artin-schreier-extension
theorem norm_adjoin_simple_gen_of_pow_sub_eq {β : E} {a : K}
    (hβ : β ^ p - β = algebraMap K E a) (ha : ∀ b : K, b ^ p - b ≠ a) :
    Algebra.norm K (AdjoinSimple.gen K β) = a := by
  have hf : aeval β (X ^ p - X - C a : K[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hβ, sub_self]
  have hint : IsIntegral K β := ⟨_, monic_X_pow_sub_X_sub_C p a, by rwa [← aeval_def]⟩
  have hmin : minpoly K β = X ^ p - X - C a := (minpoly.eq_of_irreducible_of_monic
    (irreducible_X_pow_sub_X_sub_C p ha) hf (monic_X_pow_sub_X_sub_C p a)).symm
  rw [← adjoin.powerBasis_gen hint, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    adjoin.powerBasis_gen hint, minpoly_gen, adjoin.powerBasis_dim, hmin,
    natDegree_X_pow_sub_X_sub_C, neg_one_pow_char]
  simp [(Fact.out : p.Prime).ne_zero.symm]

end IntermediateField

namespace SeparableClosure

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- `X ^ p - X - a` has a root in `Kˢᵉᵖ` (it is separable). -/
-- blueprint: def:artin-schreier-character
theorem exists_pow_sub_eq (a : K) :
    ∃ α : SeparableClosure K, α ^ p - α = algebraMap K (SeparableClosure K) a := by
  obtain ⟨α, hα⟩ := IsSepClosed.exists_root
    ((X ^ p - X - C a : K[X]).map (algebraMap K (SeparableClosure K)))
    (by
      rw [degree_map, degree_eq_natDegree (monic_X_pow_sub_X_sub_C p a).ne_zero,
        natDegree_X_pow_sub_X_sub_C p]
      exact_mod_cast (Fact.out : p.Prime).ne_zero)
    (separable_X_pow_sub_X_sub_C p a).map
  exact ⟨α, by simpa [sub_eq_zero] using hα⟩

/-- A root `α ∈ Kˢᵉᵖ` of the Artin–Schreier polynomial `X ^ p - X - a`. -/
-- blueprint: def:artin-schreier-character
noncomputable def artinSchreierRoot (a : K) : SeparableClosure K :=
  (exists_pow_sub_eq K p a).choose

/-- `α ^ p - α = a` for the Artin–Schreier root `α` of `a`. -/
-- blueprint: def:artin-schreier-character
theorem artinSchreierRoot_pow_sub (a : K) :
    artinSchreierRoot K p a ^ p - artinSchreierRoot K p a = algebraMap K _ a :=
  (exists_pow_sub_eq K p a).choose_spec

/-- `σ(α) - α ∈ 𝔽_p` for the Artin–Schreier root `α`: it is a root of `X ^ p - X`. -/
-- blueprint: def:artin-schreier-character
theorem exists_castHom_eq_apply_artinSchreierRoot_sub (a : K) (σ : Gal(SeparableClosure K/K)) :
    ∃ i : ZMod p, ZMod.castHom (dvd_refl p) (SeparableClosure K) i =
      σ (artinSchreierRoot K p a) - artinSchreierRoot K p a :=
  CharP.exists_castHom_eq_sub_of_pow_sub_eq p (x := σ (artinSchreierRoot K p a))
    (y := artinSchreierRoot K p a) (by
      rw [← map_pow, ← map_sub, artinSchreierRoot_pow_sub, AlgEquiv.commutes])

/-- The **Artin–Schreier character** `χ_a : G_K → 𝔽_p`, `σ ↦ σ(α) - α`, for `α` a root of
`X ^ p - X - a` in `Kˢᵉᵖ`. It is a homomorphism because `𝔽_p` is fixed by `G_K`. -/
-- blueprint: def:artin-schreier-character
noncomputable def artinSchreierChar (a : K) :
    Gal(SeparableClosure K/K) →* Multiplicative (ZMod p) where
  toFun σ := Multiplicative.ofAdd (exists_castHom_eq_apply_artinSchreierRoot_sub K p a σ).choose
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ZMod.castHom_injective (SeparableClosure K)
    rw [toAdd_ofAdd, (exists_castHom_eq_apply_artinSchreierRoot_sub K p a 1).choose_spec]
    simp
  map_mul' σ τ := by
    apply Multiplicative.toAdd.injective
    apply ZMod.castHom_injective (SeparableClosure K)
    rw [toAdd_ofAdd, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, map_add,
      (exists_castHom_eq_apply_artinSchreierRoot_sub K p a (σ * τ)).choose_spec,
      (exists_castHom_eq_apply_artinSchreierRoot_sub K p a σ).choose_spec,
      (exists_castHom_eq_apply_artinSchreierRoot_sub K p a τ).choose_spec]
    -- `τ α - α ∈ 𝔽_p` is fixed by `σ`
    have h := map_zmodCastHom p σ (exists_castHom_eq_apply_artinSchreierRoot_sub K p a τ).choose
    rw [(exists_castHom_eq_apply_artinSchreierRoot_sub K p a τ).choose_spec, map_sub] at h
    simp only [AlgEquiv.mul_apply]
    linear_combination h

/-- `χ_a(σ) = σ(α) - α` in `Kˢᵉᵖ`. -/
-- blueprint: def:artin-schreier-character
theorem castHom_artinSchreierChar (a : K) (σ : Gal(SeparableClosure K/K)) :
    ZMod.castHom (dvd_refl p) (SeparableClosure K)
        (Multiplicative.toAdd (artinSchreierChar K p a σ)) =
      σ (artinSchreierRoot K p a) - artinSchreierRoot K p a :=
  (exists_castHom_eq_apply_artinSchreierRoot_sub K p a σ).choose_spec

/-- `χ_a(σ) = 0` iff `σ` fixes the Artin–Schreier root `α`. -/
-- blueprint: def:artin-schreier-character
theorem artinSchreierChar_apply_eq_one_iff (a : K) (σ : Gal(SeparableClosure K/K)) :
    artinSchreierChar K p a σ = 1 ↔ σ (artinSchreierRoot K p a) = artinSchreierRoot K p a := by
  rw [← toAdd_eq_zero, ← map_eq_zero_iff _ (ZMod.castHom_injective (SeparableClosure K)),
    castHom_artinSchreierChar, sub_eq_zero]

/-- `χ_{a + b} = χ_a + χ_b`: `α_{a+b} - α_a - α_b ∈ 𝔽_p` is fixed by `G_K`. -/
-- blueprint: thm:artin-schreier-character
theorem artinSchreierChar_add (a b : K) :
    artinSchreierChar K p (a + b) = artinSchreierChar K p a * artinSchreierChar K p b := by
  ext σ
  apply ZMod.castHom_injective (SeparableClosure K)
  rw [MonoidHom.mul_apply, toAdd_mul, map_add, castHom_artinSchreierChar,
    castHom_artinSchreierChar, castHom_artinSchreierChar]
  obtain ⟨i, hi⟩ := CharP.exists_castHom_eq_sub_of_pow_sub_eq p
    (x := artinSchreierRoot K p (a + b)) (y := artinSchreierRoot K p a + artinSchreierRoot K p b)
    (by
      rw [add_pow_char, artinSchreierRoot_pow_sub, map_add, ← artinSchreierRoot_pow_sub K p a,
        ← artinSchreierRoot_pow_sub K p b]
      ring)
  have h := map_zmodCastHom p σ i
  rw [hi, map_sub, map_add] at h
  linear_combination h

/-- `χ_a` is trivial iff `a ∈ ℘(K)`, i.e. iff the Artin–Schreier root lies in `K`. -/
-- blueprint: thm:artin-schreier-character
theorem artinSchreierChar_eq_one_iff (a : K) :
    artinSchreierChar K p a = 1 ↔ ∃ b : K, b ^ p - b = a := by
  constructor
  · intro h
    have hfix : artinSchreierRoot K p a ∈ fixedField (⊤ : Subgroup Gal(SeparableClosure K/K)) :=
      (mem_fixedField_iff _ _).2 fun σ _ => (artinSchreierChar_apply_eq_one_iff K p a σ).1
        (by rw [h, MonoidHom.one_apply])
    rw [InfiniteGalois.fixedField_bot, mem_bot] at hfix
    obtain ⟨b, hb⟩ := hfix
    refine ⟨b, (algebraMap K (SeparableClosure K)).injective ?_⟩
    rw [map_sub, map_pow, hb, artinSchreierRoot_pow_sub]
  · rintro ⟨b, rfl⟩
    refine MonoidHom.ext fun σ => ?_
    rw [MonoidHom.one_apply, artinSchreierChar_apply_eq_one_iff]
    -- `α - b ∈ 𝔽_p`, so `α ∈ K` is fixed by `σ`
    obtain ⟨i, hi⟩ := CharP.exists_castHom_eq_sub_of_pow_sub_eq p
      (x := artinSchreierRoot K p (b ^ p - b)) (y := algebraMap K (SeparableClosure K) b) (by
        rw [artinSchreierRoot_pow_sub, map_sub, map_pow])
    have h := map_zmodCastHom p σ i
    rw [hi, map_sub, AlgEquiv.commutes, sub_left_inj] at h
    exact h

/-- An element of `G_K` fixing an intermediate field that contains the Artin–Schreier root `α`
of `a` lies in the kernel of `χ_a`. -/
-- blueprint: def:artin-schreier-character
theorem fixingSubgroup_le_ker_artinSchreierChar {a : K}
    {L : IntermediateField K (SeparableClosure K)} (h : artinSchreierRoot K p a ∈ L) :
    L.fixingSubgroup ≤ (artinSchreierChar K p a).ker := fun σ hσ =>
  (artinSchreierChar_apply_eq_one_iff K p a σ).2 ((mem_fixingSubgroup_iff _ _).1 hσ _ h)

/-- The kernel of `χ_a` is open: it contains the fixing subgroup of the finite extension
`K⟮α⟯`. -/
-- blueprint: def:artin-schreier-character
theorem isOpen_ker_artinSchreierChar (a : K) :
    IsOpen ((artinSchreierChar K p a).ker : Set Gal(SeparableClosure K/K)) := by
  have := finiteDimensional_adjoin_simple_of_pow_sub_eq p (artinSchreierRoot_pow_sub K p a)
  exact Subgroup.isOpen_mono (fixingSubgroup_le_ker_artinSchreierChar K p
    (mem_adjoin_simple_self K _)) (fixingSubgroup_isOpen _)

/-- The Artin–Schreier character `χ_a` factors through the profinite abelianization `G_Kᵃᵇ`:
its kernel is open, hence closed, and contains the commutators. -/
-- blueprint: def:artin-schreier-character
noncomputable def artinSchreierCharAb (a : K) :
    ContinuousCohomology.profiniteAbelianization Gal(SeparableClosure K/K) →*
      Multiplicative (ZMod p) :=
  QuotientGroup.lift _ (artinSchreierChar K p a)
    ((commutator _).topologicalClosure_minimal (Group.Abelianization.commutator_le_ker _)
      (Subgroup.isClosed_of_isOpen _ (isOpen_ker_artinSchreierChar K p a)))

/-- `χ_a` on `G_Kᵃᵇ` is `χ_a` on representatives. -/
-- blueprint: def:artin-schreier-character
theorem artinSchreierCharAb_mk (a : K) (σ : Gal(SeparableClosure K/K)) :
    artinSchreierCharAb K p a (QuotientGroup.mk σ) = artinSchreierChar K p a σ :=
  rfl

end SeparableClosure
