/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Unramified.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Unramified extensions of given degree and the maximal unramified extension

Blueprint chapter `chap:unramified`: `def:unramified-of-degree`, `thm:unramified-of-degree`,
`def:max-unramified`, `thm:gal-max-unramified`.

Extensions live in an ambient separable closure `Ω` of `K`. For `n ≥ 1`, `Kₙ ⊆ Ω` is the
splitting field of `X ^ (q ^ n) - X` over `K` (`q = #k`); it is the unique unramified extension of
degree `n` inside `Ω`. The maximal unramified extension is `Kⁿʳ = ⋃ₙ Kₙ`.

Statements about the local-field structure of `Kₙ` quantify over an arbitrary compatible
local-field structure on `Kₙ` (which exists and is unique, `LocalField.valuativeRelOfFinite`,
`LocalField.valuativeRel_eq_valuativeRelOfFinite`).
-/

@[expose] public section

open ValuativeRel Module Polynomial

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (Ω : Type) [Field Ω] [Algebra K Ω]

/-- The unramified extension `Kₙ ⊆ Ω` of degree `n`: the splitting field of `X ^ (q ^ n) - X`
over `K` inside `Ω`, i.e. `K` adjoined all roots of that polynomial in `Ω`. -/
-- blueprint: def:unramified-of-degree
noncomputable def unramifiedOfDegree (n : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K ((X ^ (Nat.card 𝓀[K] ^ n) - X : K[X]).rootSet Ω)

/-- The maximal unramified extension `Kⁿʳ = ⋃ₙ Kₙ ⊆ Ω`. -/
-- blueprint: def:max-unramified
noncomputable def maximalUnramified : IntermediateField K Ω :=
  ⨆ n : ℕ, unramifiedOfDegree K Ω n

/-- If `N > 1` and `N - 1` is a unit, then `X ^ N - X` is separable: explicitly,
`a (X ^ N - X) + b (N X ^ (N - 1) - 1) = 1` with `a = -N² u⁻¹ X ^ (N - 2)`,
`b = N u⁻¹ X ^ (N - 1) - 1`, `u = N - 1`. -/
-- blueprint: thm:unramified-of-degree
theorem _root_.Polynomial.separable_X_pow_sub_X_of_isUnit {R : Type*} [CommRing R] {N : ℕ}
    (hN : 1 < N) (hu : IsUnit ((N : R) - 1)) : (X ^ N - X : R[X]).Separable := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨u, hu⟩ := hu
  refine ⟨-C (((M + 2 : ℕ) : R) ^ 2 * ↑u⁻¹) * X ^ M,
    C (((M + 2 : ℕ) : R) * ↑u⁻¹) * X ^ (M + 1) - 1, ?_⟩
  have hw : C (↑u⁻¹ : R) * C (((M + 2 : ℕ) : R) - 1) = 1 := by
    rw [← C_mul, ← hu, Units.inv_mul, C_1]
  simp only [derivative_X_pow, derivative_X, C_mul, C_pow, map_sub, map_natCast,
    C_1] at hw ⊢
  push_cast at hw ⊢
  linear_combination (X ^ (M + 1) * ((M : R[X]) + 2)) * hw

/-- `X ^ (q ^ n) - X` is separable over `K` for `n ≥ 1`, `q = #k` (as `q ^ n - 1` is a unit of
`𝒪[K]`). -/
-- blueprint: thm:unramified-of-degree
theorem separable_X_pow_card_pow_sub_X {n : ℕ} (hn : n ≠ 0) :
    (X ^ (Nat.card 𝓀[K] ^ n) - X : K[X]).Separable := by
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hN : ((Nat.card 𝓀[K] ^ n : ℕ) : 𝒪[K]) ∈ 𝓂[K] := by
    have := Fintype.ofFinite 𝓀[K]
    rw [Nat.cast_pow]
    refine Ideal.pow_mem_of_mem _ ?_ _ (Nat.pos_of_ne_zero hn)
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero _
  have hu : IsUnit (((Nat.card 𝓀[K] ^ n : ℕ) : 𝒪[K]) - 1) := by
    rw [sub_eq_neg_add]
    exact IsLocalRing.isUnit_add_of_mem_maximalIdeal isUnit_one.neg hN
  simpa using (separable_X_pow_sub_X_of_isUnit (Nat.one_lt_pow hn hq) hu).map
    (f := algebraMap 𝒪[K] K)

open IsLocalRing in
/-- Existence of an unramified extension of degree `n`: some splitting field of `X ^ (q ^ n) - X`
over `K` has degree `n`. It is built as `K[X] / (F')`, where `F'` is an irreducible factor of a
monic lift `F ∈ 𝒪[K][X]` of an irreducible polynomial `g` of degree `n` over the residue field: the
residue class of the root of `F'` is a root of `g`, so `n ≤ f ≤ [L : K] ≤ deg F = n`, whence `L` is
unramified of degree `n` and a splitting field of `X ^ (q ^ n) - X`
(`LocalField.IsUnramified.isSplittingField`). -/
-- blueprint: thm:unramified-of-degree
theorem exists_isSplittingField_finrank_eq {n : ℕ} (hn : n ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L),
      IsSplittingField K L (X ^ (Nat.card 𝓀[K] ^ n) - X : K[X]) ∧ finrank K L = n := by
  classical
  let : Field (𝒪[K] ⧸ 𝓂[K]) := Ideal.Quotient.field _
  obtain ⟨p, hp⟩ := CharP.exists (𝒪[K] ⧸ 𝓂[K])
  have : Fact p.Prime := ⟨CharP.char_is_prime (𝒪[K] ⧸ 𝓂[K]) p⟩
  have : NeZero n := ⟨hn⟩
  -- an irreducible polynomial `g` of degree `n` over the residue field
  let : Algebra (ZMod p) (𝒪[K] ⧸ 𝓂[K]) := ZMod.algebra _ p
  have : Module.Finite (ZMod p) (𝒪[K] ⧸ 𝓂[K]) := .of_finite
  have hmn : finrank (ZMod p) (𝒪[K] ⧸ 𝓂[K]) * n ≠ 0 := mul_ne_zero finrank_pos.ne' hn
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := 𝒪[K] ⧸ 𝓂[K])
    (L := GaloisField p (finrank (ZMod p) (𝒪[K] ⧸ 𝓂[K]) * n))
    (by rw [GaloisField.finrank p hmn]; exact dvd_mul_right _ _)
  let : Algebra (𝒪[K] ⧸ 𝓂[K]) (GaloisField p (finrank (ZMod p) (𝒪[K] ⧸ 𝓂[K]) * n)) :=
    φ.toAlgebra
  have : Module.Finite (𝒪[K] ⧸ 𝓂[K])
      (GaloisField p (finrank (ZMod p) (𝒪[K] ⧸ 𝓂[K]) * n)) := .of_finite
  have hℓ : finrank (𝒪[K] ⧸ 𝓂[K])
      (GaloisField p (finrank (ZMod p) (𝒪[K] ⧸ 𝓂[K]) * n)) = n := by
    refine Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card (𝒪[K] ⧸ 𝓂[K])) ?_
    simp only
    rw [← Module.natCard_eq_pow_finrank, GaloisField.card p _ hmn,
      ← FiniteField.pow_finrank_eq_natCard p, ← pow_mul]
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (𝒪[K] ⧸ 𝓂[K])
    (GaloisField p (finrank (ZMod p) (𝒪[K] ⧸ 𝓂[K]) * n))
  set g := minpoly (𝒪[K] ⧸ 𝓂[K]) α
  have hαint : IsIntegral (𝒪[K] ⧸ 𝓂[K]) α := Algebra.IsIntegral.isIntegral α
  have hg : g.natDegree = n := by
    rw [← IntermediateField.adjoin.finrank hαint, hα, IntermediateField.finrank_top', hℓ]
  -- a monic lift `f` of `g` to `𝒪[K]`, irreducible over `K`
  obtain ⟨f, hf, hfdeg, hfmon⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (Ideal.Quotient.mk_surjective (I := 𝓂[K])) g) (minpoly.monic hαint)
  set F := f.map (algebraMap 𝒪[K] K)
  have hFmon : F.Monic := hfmon.map _
  have hFdeg : F.natDegree = n := by rw [hfmon.natDegree_map, hfdeg, hg]
  -- an irreducible factor `F'` of `F`; `L = K[X] / (F')`
  obtain ⟨F', hF'irr, hF'dvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu => by simpa [hFdeg, hn] using natDegree_eq_zero_of_isUnit hu) hFmon.ne_zero
  have : Fact (Irreducible F') := ⟨hF'irr⟩
  set L := AdjoinRoot F'
  have hLF' : finrank K L = F'.natDegree := by
    rw [(AdjoinRoot.powerBasis hF'irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hLle : finrank K L ≤ n := hLF' ▸ hFdeg ▸ natDegree_le_of_dvd hF'dvd hFmon.ne_zero
  have : FiniteDimensional K L := (AdjoinRoot.powerBasis hF'irr.ne_zero).finite
  let := valuativeRelOfFinite K L
  let := ValuativeRel.topologicalSpace L
  have := isNonarchimedeanLocalField_of_finite K L
  have := valuativeExtension_valuativeRelOfFinite K L
  have hef := ramificationIdx_mul_inertiaDeg K L
  have hpos := finrank_pos (R := K) (M := L)
  have he : ramificationIdx K L ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hef
    omega
  have hf0 : inertiaDeg K L ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hef
    omega
  have hfL : inertiaDeg K L ≤ finrank K L := by
    rw [← hef]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
  -- the root `θ` of `F'` is integral, and its residue class is a root of `g`
  have hθF : (F.map (algebraMap K L)).eval (AdjoinRoot.root F') = 0 := by
    rw [eval_map_algebraMap, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hF'dvd
  have hθ : AdjoinRoot.root F' ∈ 𝒪[L] := by
    rw [Valuation.mem_integer_iff, ← (valuation L).vle_one_iff]
    refine vle_one_of_eval_eq_zero (p := F.map (algebraMap K L)) (hFmon.map _)
      (fun i => ?_) hθF
    rw [coeff_map, coeff_map, ← map_one (algebraMap K L), ValuativeExtension.vle_iff_vle,
      (valuation K).vle_one_iff]
    exact (f.coeff i).2
  set x : 𝒪[L] := ⟨_, hθ⟩
  have hx : aeval x f = 0 := by
    apply Subtype.ext
    change (𝒪[L]).subtype (eval₂ (algebraMap 𝒪[K] 𝒪[L]) x f) = 0
    have hcomp : (𝒪[L]).subtype.comp (algebraMap 𝒪[K] 𝒪[L]) =
        (algebraMap K L).comp (𝒪[K]).subtype := RingHom.ext fun _ => rfl
    rw [hom_eval₂, hcomp, ← eval₂_map, ← eval_map]
    exact hθF
  let : Field (𝒪[L] ⧸ 𝓂[L]) := Ideal.Quotient.field _
  have hfin : finrank (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L]) = inertiaDeg K L :=
    (Ideal.inertiaDeg_eq_of_isMaximal 𝓂[K] 𝓂[L]).symm
  have : FiniteDimensional (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L]) :=
    Module.finite_of_finrank_pos (hfin ▸ Nat.pos_of_ne_zero hf0)
  have hg' : g = minpoly (𝒪[K] ⧸ 𝓂[K]) (algebraMap 𝒪[L] (𝒪[L] ⧸ 𝓂[L]) x) := by
    refine minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hαint) ?_
      (minpoly.monic hαint)
    rw [← hf, ← Ideal.Quotient.algebraMap_eq, aeval_map_algebraMap, aeval_algebraMap_apply, hx,
      map_zero]
  have hnf : n ≤ inertiaDeg K L := by
    rw [← hfin, ← hg, hg']
    exact minpoly.natDegree_le _
  have hLn : finrank K L = n := by omega
  have hunr : IsUnramified K L := by
    rw [isUnramified_iff_inertiaDeg_eq_finrank]
    omega
  refine ⟨L, inferInstance, inferInstance, ?_, hLn⟩
  have := hunr.isSplittingField
  rwa [hLn] at this

variable [IsSepClosure K Ω]

omit [IsSepClosure K Ω] in
/-- `Kₙ` is finite-dimensional over `K`: it is generated by the finitely many roots of a nonzero
polynomial (or is `K` itself when `n = 0`). -/
-- blueprint: def:unramified-of-degree
instance finiteDimensional_unramifiedOfDegree (n : ℕ) :
    FiniteDimensional K (unramifiedOfDegree K Ω n) :=
  IntermediateField.finiteDimensional_adjoin fun _ hx => (isAlgebraic_of_mem_rootSet hx).isIntegral

/-- For `n ≥ 1`, `Kₙ` is a splitting field of `X ^ (q ^ n) - X` over `K` (the polynomial is
separable, so it splits in the separable closure `Ω`). -/
-- blueprint: thm:unramified-of-degree
theorem isSplittingField_unramifiedOfDegree {n : ℕ} (hn : n ≠ 0) :
    IsSplittingField K (unramifiedOfDegree K Ω n) (X ^ (Nat.card 𝓀[K] ^ n) - X : K[X]) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact IntermediateField.adjoin_rootSet_isSplittingField
    (IsSepClosed.splits_codomain _ (separable_X_pow_card_pow_sub_X K hn))

/-- `[Kₙ : K] = n` for `n ≥ 1`. -/
-- blueprint: thm:unramified-of-degree
theorem finrank_unramifiedOfDegree {n : ℕ} (hn : n ≠ 0) :
    finrank K (unramifiedOfDegree K Ω n) = n := by
  obtain ⟨L, _, _, hL, hLn⟩ := exists_isSplittingField_finrank_eq K hn
  have := isSplittingField_unramifiedOfDegree K Ω hn
  refine Eq.trans ?_ hLn
  exact ((IsSplittingField.algEquiv (unramifiedOfDegree K Ω n) _).trans
    (IsSplittingField.algEquiv L (X ^ (Nat.card 𝓀[K] ^ n) - X : K[X])).symm).toLinearEquiv
      |>.finrank_eq

/-- `Kₙ / K` is unramified (for any compatible local-field structure on `Kₙ`). -/
-- blueprint: thm:unramified-of-degree
theorem isUnramified_unramifiedOfDegree {n : ℕ} (hn : n ≠ 0)
    [ValuativeRel (unramifiedOfDegree K Ω n)] [ValuativeExtension K (unramifiedOfDegree K Ω n)] :
    IsUnramified K (unramifiedOfDegree K Ω n) := by
  obtain rfl := valuativeRel_eq_valuativeRelOfFinite K (unramifiedOfDegree K Ω n) ‹_› ‹_›
  let := valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
  let := ValuativeRel.topologicalSpace (unramifiedOfDegree K Ω n)
  have := isNonarchimedeanLocalField_of_finite K (unramifiedOfDegree K Ω n)
  apply isUnramified_of_isSplittingField
  rw [finrank_unramifiedOfDegree K Ω hn]
  exact isSplittingField_unramifiedOfDegree K Ω hn

omit [IsSepClosure K Ω] in
/-- Every unramified `L ⊆ Ω` of degree `n` over `K` is `Kₙ`. -/
-- blueprint: thm:unramified-of-degree
theorem eq_unramifiedOfDegree (L : IntermediateField K Ω) [FiniteDimensional K L]
    [ValuativeRel L] [ValuativeExtension K L] (h : IsUnramified K L) :
    L = unramifiedOfDegree K Ω (finrank K L) := by
  obtain rfl := valuativeRel_eq_valuativeRelOfFinite K L ‹_› ‹_›
  let := valuativeRelOfFinite K L
  let := ValuativeRel.topologicalSpace L
  have := isNonarchimedeanLocalField_of_finite K L
  exact (IntermediateField.isSplittingField_iff.mp h.isSplittingField).2

/-- `Kₘ ⊆ Kₙ` iff `m ∣ n` (for `m, n ≥ 1`). -/
-- blueprint: thm:unramified-of-degree
theorem unramifiedOfDegree_le_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    unramifiedOfDegree K Ω m ≤ unramifiedOfDegree K Ω n ↔ m ∣ n := by
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  refine ⟨fun h => ?_, ?_⟩
  · have := IntermediateField.finrank_dvd_of_le_right h
    rwa [finrank_unramifiedOfDegree K Ω hm, finrank_unramifiedOfDegree K Ω hn] at this
  · rintro ⟨k, rfl⟩
    refine IntermediateField.adjoin.mono _ _ _ fun x hx => ?_
    rw [mem_rootSet_of_ne (FiniteField.X_pow_card_pow_sub_X_ne_zero K hm hq), map_sub, map_pow,
      aeval_X, sub_eq_zero] at hx
    rw [mem_rootSet_of_ne (FiniteField.X_pow_card_pow_sub_X_ne_zero K hn hq), map_sub, map_pow,
      aeval_X, sub_eq_zero]
    clear hn
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

/-- `Kⁿʳ / K` is Galois. -/
-- blueprint: thm:gal-max-unramified
theorem isGalois_maximalUnramified : IsGalois K (maximalUnramified K Ω) :=
  sorry

/-- The Frobenius `Frob ∈ Gal(Kⁿʳ/K)`, the compatible system of the Frobenius elements
`Frob_{Kₙ/K}`. -/
-- blueprint: thm:gal-max-unramified
noncomputable def frobeniusMaximalUnramified : Gal(maximalUnramified K Ω/K) :=
  sorry

/-- `Frob` restricts to `Frob_{Kₙ/K}` on every `Kₙ`, `n ≥ 1` (for any compatible local-field
structure on `Kₙ`): `Frob(x) = Frob_{Kₙ/K}(x)` for `x ∈ Kₙ ⊆ Kⁿʳ`. Since `Kⁿʳ = ⋃ₙ Kₙ`, this
determines `Frob`. -/
-- blueprint: thm:gal-max-unramified
theorem frobeniusMaximalUnramified_apply {n : ℕ} (hn : n ≠ 0)
    [ValuativeRel (unramifiedOfDegree K Ω n)] [TopologicalSpace (unramifiedOfDegree K Ω n)]
    [IsNonarchimedeanLocalField (unramifiedOfDegree K Ω n)]
    [ValuativeExtension K (unramifiedOfDegree K Ω n)] (x : unramifiedOfDegree K Ω n) :
    haveI : FiniteDimensional K (unramifiedOfDegree K Ω n) :=
      Module.finite_of_finrank_pos <| by
        rw [finrank_unramifiedOfDegree K Ω hn]
        exact Nat.pos_of_ne_zero hn
    haveI := (isUnramified_unramifiedOfDegree K Ω hn).isGalois
    ((frobeniusMaximalUnramified K Ω
        (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n) x) :
          maximalUnramified K Ω) : Ω) =
      (frobenius K (unramifiedOfDegree K Ω n) x : Ω) :=
  sorry

/-- `Gal(Kⁿʳ/K) ≅ Ẑ` as profinite groups, where `Ẑ` is the profinite completion of `ℤ`
(written multiplicatively). -/
-- blueprint: thm:gal-max-unramified
noncomputable def galMaximalUnramifiedEquivZHat :
    Gal(maximalUnramified K Ω/K) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ)) :=
  sorry

/-- The isomorphism `Gal(Kⁿʳ/K) ≅ Ẑ` sends `Frob` to `1`. -/
-- blueprint: thm:gal-max-unramified
theorem galMaximalUnramifiedEquivZHat_frobenius :
    galMaximalUnramifiedEquivZHat K Ω (frobeniusMaximalUnramified K Ω) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))
        (Multiplicative.ofAdd 1) :=
  sorry

end LocalField
