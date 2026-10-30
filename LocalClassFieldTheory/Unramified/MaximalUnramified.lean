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

omit [IsSepClosure K Ω] in
/-- `K₀ = K`: the polynomial `X ^ (q ^ 0) - X` is zero, so it has no roots. -/
-- blueprint: thm:gal-max-unramified
theorem unramifiedOfDegree_zero : unramifiedOfDegree K Ω 0 = ⊥ := by
  simp [unramifiedOfDegree]

/-- `Kₙ / K` is Galois for every `n` (a splitting field of the separable `X ^ (q ^ n) - X` for
`n ≥ 1`, and `K₀ = K`). -/
-- blueprint: thm:gal-max-unramified
instance isGalois_unramifiedOfDegree (n : ℕ) : IsGalois K (unramifiedOfDegree K Ω n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [unramifiedOfDegree_zero]
    infer_instance
  · have := isSplittingField_unramifiedOfDegree K Ω hn
    exact IsGalois.of_separable_splitting_field (separable_X_pow_card_pow_sub_X K hn)

/-- `Kⁿʳ / K` is Galois. -/
-- blueprint: thm:gal-max-unramified
theorem isGalois_maximalUnramified : IsGalois K (maximalUnramified K Ω) := by
  have : Normal K (maximalUnramified K Ω) := IntermediateField.normal_iSup K Ω _
  exact IsGalois.mk

/-- The family `n ↦ Kₙ` is directed: `Kₘ, Kₙ ⊆ Kₘₙ`. -/
-- blueprint: thm:gal-max-unramified
theorem directed_unramifiedOfDegree : Directed (· ≤ ·) (unramifiedOfDegree K Ω) := by
  intro m n
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨n, by rw [unramifiedOfDegree_zero]; exact bot_le, le_rfl⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨m, le_rfl, by rw [unramifiedOfDegree_zero]; exact bot_le⟩
  exact ⟨m * n, (unramifiedOfDegree_le_iff K Ω hm (mul_ne_zero hm hn)).2 (dvd_mul_right _ _),
    (unramifiedOfDegree_le_iff K Ω hn (mul_ne_zero hm hn)).2 (dvd_mul_left _ _)⟩

omit [IsSepClosure K Ω] in
/-- For `L / K` finite Galois, `Frob_{L/K}` acts on the roots of `X ^ N - X` (`N > 1`,
`N ∈ 𝓂[L]`) as `x ↦ x ^ q`: both `Frob_{L/K}(x)` and `x ^ q` are roots of `X ^ N - X`, congruent
modulo `𝓂[L]`, and distinct roots have distinct residues. -/
-- blueprint: thm:gal-max-unramified
theorem frobenius_apply_of_pow_eq_self (L : Type) [Field L] [ValuativeRel L] [Algebra K L]
    [ValuativeExtension K L] [FiniteDimensional K L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [IsGalois K L] {N : ℕ} (hN1 : 1 < N)
    (hN : (N : 𝒪[L]) ∈ 𝓂[L]) {x : L} (hx : x ^ N = x) :
    frobenius K L x = x ^ Nat.card 𝓀[K] := by
  have hxi := mem_integer_of_pow_eq_self L hN1 hx
  have h := isArithFrobAt_frobenius K L ⟨x, hxi⟩
  rw [← Ideal.over_def 𝓂[L] 𝓂[K]] at h
  have hx' : (⟨x, hxi⟩ : 𝒪[L]) ^ N = ⟨x, hxi⟩ := Subtype.ext hx
  have hσ : ((frobenius K L • (⟨x, hxi⟩ : 𝒪[L])) ^ N) = frobenius K L • (⟨x, hxi⟩ : 𝒪[L]) := by
    rw [← smul_pow', hx']
  have := IsLocalRing.eq_of_pow_eq_self_of_sub_mem hN hσ
    (s := (⟨x, hxi⟩ : 𝒪[L]) ^ Nat.card 𝓀[K]) (by rw [← pow_mul, mul_comm, pow_mul, hx']) h
  exact congrArg Subtype.val this

/-- `Frob_{Kₙ/K}` (for the canonical local field structure on `Kₙ`) as a `K`-embedding
`Kₙ → Kⁿʳ`. -/
-- blueprint: thm:gal-max-unramified
noncomputable def frobeniusUnramifiedOfDegreeHom (n : ℕ) :
    unramifiedOfDegree K Ω n →ₐ[K] maximalUnramified K Ω :=
  letI := valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
  letI := ValuativeRel.topologicalSpace (unramifiedOfDegree K Ω n)
  haveI := isNonarchimedeanLocalField_of_finite K (unramifiedOfDegree K Ω n)
  haveI := valuativeExtension_valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
  (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n)).comp
    (frobenius K (unramifiedOfDegree K Ω n) :
      unramifiedOfDegree K Ω n →ₐ[K] unramifiedOfDegree K Ω n)

/-- On a root `x` of `X ^ (q ^ m) - X`, `Frob_{Kₙ/K}(x) = x ^ q`. -/
-- blueprint: thm:gal-max-unramified
theorem frobenius_unramifiedOfDegree_apply_of_mem_rootSet {n m : ℕ}
    [ValuativeRel (unramifiedOfDegree K Ω n)] [TopologicalSpace (unramifiedOfDegree K Ω n)]
    [IsNonarchimedeanLocalField (unramifiedOfDegree K Ω n)]
    [ValuativeExtension K (unramifiedOfDegree K Ω n)] {x : unramifiedOfDegree K Ω n}
    (hx : (x : Ω) ∈ (X ^ (Nat.card 𝓀[K] ^ m) - X : K[X]).rootSet Ω) :
    (frobenius K (unramifiedOfDegree K Ω n) x : Ω) = (x : Ω) ^ Nat.card 𝓀[K] := by
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hx
  rw [mem_rootSet, map_sub, map_pow, aeval_X, sub_eq_zero] at hx
  have hx' : x ^ (Nat.card 𝓀[K] ^ m) = x := Subtype.ext hx.2
  have hN : ((Nat.card 𝓀[K] ^ m : ℕ) : 𝒪[unramifiedOfDegree K Ω n]) ∈
      𝓂[unramifiedOfDegree K Ω n] := by
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (natCast_card_residueField_mem_maximalIdeal K _) _
      (Nat.pos_of_ne_zero hm)
  rw [frobenius_apply_of_pow_eq_self K _ (Nat.one_lt_pow hm hq) hN hx']
  rfl

omit [IsSepClosure K Ω] in
/-- A `K`-algebra map out of `Kₙ` is determined by its values on the roots of
`X ^ (q ^ n) - X`. -/
-- blueprint: thm:gal-max-unramified
theorem unramifiedOfDegree_algHom_ext {B : Type*} [Ring B] [Algebra K B] {n : ℕ}
    {φ₁ φ₂ : unramifiedOfDegree K Ω n →ₐ[K] B}
    (h : ∀ x : unramifiedOfDegree K Ω n,
      (x : Ω) ∈ (X ^ (Nat.card 𝓀[K] ^ n) - X : K[X]).rootSet Ω → φ₁ x = φ₂ x) :
    φ₁ = φ₂ :=
  IntermediateField.adjoin_algHom_ext K fun x hx => h ⟨x, _⟩ hx

/-- `Frob_{Kₙ/K}` does not depend on the chosen local field structure on `Kₙ`. -/
-- blueprint: thm:gal-max-unramified
theorem coe_frobenius_unramifiedOfDegree_apply {n : ℕ}
    [ValuativeRel (unramifiedOfDegree K Ω n)] [TopologicalSpace (unramifiedOfDegree K Ω n)]
    [IsNonarchimedeanLocalField (unramifiedOfDegree K Ω n)]
    [ValuativeExtension K (unramifiedOfDegree K Ω n)] (x : unramifiedOfDegree K Ω n) :
    (frobenius K (unramifiedOfDegree K Ω n) x : Ω) =
      (frobeniusUnramifiedOfDegreeHom K Ω n x : Ω) := by
  have key : (unramifiedOfDegree K Ω n).val.comp
      (frobenius K (unramifiedOfDegree K Ω n) : unramifiedOfDegree K Ω n →ₐ[K] _) =
      (maximalUnramified K Ω).val.comp (frobeniusUnramifiedOfDegreeHom K Ω n) := by
    refine unramifiedOfDegree_algHom_ext K Ω fun y hy => ?_
    simp only [AlgHom.comp_apply, IntermediateField.coe_val, AlgEquiv.coe_toAlgHom]
    rw [frobenius_unramifiedOfDegree_apply_of_mem_rootSet K Ω hy]
    let := valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
    let := ValuativeRel.topologicalSpace (unramifiedOfDegree K Ω n)
    have := isNonarchimedeanLocalField_of_finite K (unramifiedOfDegree K Ω n)
    have := valuativeExtension_valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
    exact (frobenius_unramifiedOfDegree_apply_of_mem_rootSet K Ω hy).symm
  exact DFunLike.congr_fun key x

/-- The Frobenii `Frob_{Kₙ/K}` are compatible. -/
-- blueprint: thm:gal-max-unramified
theorem frobeniusUnramifiedOfDegreeHom_comp_inclusion {m n : ℕ}
    (h : unramifiedOfDegree K Ω m ≤ unramifiedOfDegree K Ω n) :
    (frobeniusUnramifiedOfDegreeHom K Ω n).comp (IntermediateField.inclusion h) =
      frobeniusUnramifiedOfDegreeHom K Ω m := by
  refine unramifiedOfDegree_algHom_ext K Ω fun y hy => ?_
  apply Subtype.ext
  let := valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
  let := ValuativeRel.topologicalSpace (unramifiedOfDegree K Ω n)
  have := isNonarchimedeanLocalField_of_finite K (unramifiedOfDegree K Ω n)
  have := valuativeExtension_valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
  let := valuativeRelOfFinite K (unramifiedOfDegree K Ω m)
  let := ValuativeRel.topologicalSpace (unramifiedOfDegree K Ω m)
  have := isNonarchimedeanLocalField_of_finite K (unramifiedOfDegree K Ω m)
  have := valuativeExtension_valuativeRelOfFinite K (unramifiedOfDegree K Ω m)
  rw [AlgHom.comp_apply, ← coe_frobenius_unramifiedOfDegree_apply,
    ← coe_frobenius_unramifiedOfDegree_apply,
    frobenius_unramifiedOfDegree_apply_of_mem_rootSet K Ω (x := IntermediateField.inclusion h _) hy,
    frobenius_unramifiedOfDegree_apply_of_mem_rootSet K Ω hy]
  rfl

/-- `Frob ∈ Gal(Kⁿʳ/K)` as a `K`-algebra endomorphism of `Kⁿʳ`, glued from the compatible system
`Frob_{Kₙ/K}` over the directed union `Kⁿʳ = ⋃ₙ Kₙ`. -/
-- blueprint: thm:gal-max-unramified
noncomputable def frobeniusMaximalUnramifiedHom :
    maximalUnramified K Ω →ₐ[K] maximalUnramified K Ω :=
  Subalgebra.iSupLift (fun n => (unramifiedOfDegree K Ω n).toSubalgebra)
    (fun m n => (directed_unramifiedOfDegree K Ω m n).imp fun _ h => h)
    (frobeniusUnramifiedOfDegreeHom K Ω)
    (fun _ _ h => (frobeniusUnramifiedOfDegreeHom_comp_inclusion K Ω h).symm)
    (maximalUnramified K Ω).toSubalgebra
    (IntermediateField.toSubalgebra_iSup_of_directed (directed_unramifiedOfDegree K Ω)).le

/-- `frobeniusMaximalUnramifiedHom` restricts to `Frob_{Kₙ/K}` on `Kₙ`. -/
-- blueprint: thm:gal-max-unramified
theorem frobeniusMaximalUnramifiedHom_apply (n : ℕ) (x : unramifiedOfDegree K Ω n) :
    frobeniusMaximalUnramifiedHom K Ω
        (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n) x) =
      frobeniusUnramifiedOfDegreeHom K Ω n x :=
  Subalgebra.iSupLift_mk (K := fun n => (unramifiedOfDegree K Ω n).toSubalgebra) x _

/-- The Frobenius `Frob ∈ Gal(Kⁿʳ/K)`, the compatible system of the Frobenius elements
`Frob_{Kₙ/K}`. -/
-- blueprint: thm:gal-max-unramified
noncomputable def frobeniusMaximalUnramified : Gal(maximalUnramified K Ω/K) :=
  haveI := isGalois_maximalUnramified K Ω
  AlgEquiv.ofBijective (frobeniusMaximalUnramifiedHom K Ω)
    (Algebra.IsAlgebraic.algHom_bijective _)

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
      (frobenius K (unramifiedOfDegree K Ω n) x : Ω) := by
  rw [coe_frobenius_unramifiedOfDegree_apply]
  exact congrArg Subtype.val (frobeniusMaximalUnramifiedHom_apply K Ω n x)

/-- `Frob ^ k` restricts to `Frob_{Kₙ/K} ^ k` on `Kₙ`, `n ≥ 1`. -/
-- blueprint: thm:gal-max-unramified
theorem zpow_frobeniusMaximalUnramified_apply {n : ℕ} (hn : n ≠ 0)
    [ValuativeRel (unramifiedOfDegree K Ω n)] [TopologicalSpace (unramifiedOfDegree K Ω n)]
    [IsNonarchimedeanLocalField (unramifiedOfDegree K Ω n)]
    [ValuativeExtension K (unramifiedOfDegree K Ω n)] (k : ℤ) (x : unramifiedOfDegree K Ω n) :
    (((frobeniusMaximalUnramified K Ω ^ k)
        (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n) x) :
          maximalUnramified K Ω) : Ω) =
      ((frobenius K (unramifiedOfDegree K Ω n) ^ k) x : Ω) := by
  let ι : unramifiedOfDegree K Ω n →ₐ[K] maximalUnramified K Ω :=
    IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n)
  let H : Subgroup (Gal(maximalUnramified K Ω/K) × Gal(unramifiedOfDegree K Ω n/K)) :=
    { carrier := {p | ∀ x, (p.1 (ι x) : Ω) = (p.2 x : Ω)}
      mul_mem' := fun {a b} ha hb x => by
        have : b.1 (ι x) = ι (b.2 x) := Subtype.ext (hb x)
        change ((a.1 * b.1) (ι x) : Ω) = ((a.2 * b.2) x : Ω)
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this]
        exact ha _
      one_mem' := fun x => rfl
      inv_mem' := fun {a} ha x => by
        have : a.1 (ι (a.2⁻¹ x)) = ι x := Subtype.ext ((ha _).trans (by simp; rfl))
        change ((a.1⁻¹) (ι x) : Ω) = ((a.2⁻¹) x : Ω)
        rw [← this, AlgEquiv.aut_inv]
        exact congrArg Subtype.val (a.1.symm_apply_apply _) }
  have hF : (frobeniusMaximalUnramified K Ω, frobenius K (unramifiedOfDegree K Ω n)) ∈ H :=
    fun x => frobeniusMaximalUnramified_apply K Ω hn x
  exact H.zpow_mem hF k x

/-- Every `σ ∈ Gal(Kⁿʳ/K)` restricts to an automorphism of `Kₙ`. -/
-- blueprint: thm:gal-max-unramified
theorem exists_algEquiv_restrict (σ : Gal(maximalUnramified K Ω/K)) (n : ℕ) :
    ∃ τ : Gal(unramifiedOfDegree K Ω n/K), ∀ x : unramifiedOfDegree K Ω n,
      ((σ (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n) x) :
        maximalUnramified K Ω) : Ω) = (τ x : Ω) := by
  refine ⟨(σ.liftNormal Ω).restrictNormal (unramifiedOfDegree K Ω n), fun x => ?_⟩
  have h1 := AlgEquiv.restrictNormal_commutes (σ.liftNormal Ω) (unramifiedOfDegree K Ω n) x
  have h2 := AlgEquiv.liftNormal_commutes σ Ω
    (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n) x)
  simp only [IntermediateField.algebraMap_apply] at h1 h2
  rw [h1, ← h2]
  rfl

/-- On each `Kₙ`, `n ≥ 1`, every `σ ∈ Gal(Kⁿʳ/K)` agrees with a power of `Frob`. -/
-- blueprint: thm:gal-max-unramified
theorem exists_zpow_frobeniusMaximalUnramified_eq (σ : Gal(maximalUnramified K Ω/K)) {n : ℕ}
    (hn : n ≠ 0) : ∃ k : ℤ, ∀ x : unramifiedOfDegree K Ω n,
      σ (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n) x) =
        (frobeniusMaximalUnramified K Ω ^ k)
          (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n) x) := by
  let := valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
  let := ValuativeRel.topologicalSpace (unramifiedOfDegree K Ω n)
  have := isNonarchimedeanLocalField_of_finite K (unramifiedOfDegree K Ω n)
  have := valuativeExtension_valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
  obtain ⟨τ, hτ⟩ := exists_algEquiv_restrict K Ω σ n
  obtain ⟨k, hk⟩ : τ ∈ Subgroup.zpowers (frobenius K (unramifiedOfDegree K Ω n)) := by
    rw [(isUnramified_unramifiedOfDegree K Ω hn).zpowers_frobenius]
    trivial
  refine ⟨k, fun x => Subtype.ext ?_⟩
  rw [hτ, zpow_frobeniusMaximalUnramified_apply K Ω hn, ← hk]

/-- Every finite subextension of `Kⁿʳ / K` lies in some `Kₙ`, `n ≥ 1`. -/
-- blueprint: thm:gal-max-unramified
theorem exists_le_unramifiedOfDegree (E : IntermediateField K (maximalUnramified K Ω))
    [FiniteDimensional K E] :
    ∃ n ≠ 0, ∀ y ∈ E, ((y : maximalUnramified K Ω) : Ω) ∈ unramifiedOfDegree K Ω n := by
  let b := Module.finBasis K E
  have hb : ∀ i, ∃ n, (((b i : E) : maximalUnramified K Ω) : Ω) ∈ unramifiedOfDegree K Ω n :=
    fun i => Set.mem_iUnion.mp <| by
      rw [← IntermediateField.coe_iSup_of_directed (directed_unramifiedOfDegree K Ω)]
      exact ((b i : E) : maximalUnramified K Ω).2
  choose N hN using hb
  obtain ⟨z, hz⟩ := (directed_unramifiedOfDegree K Ω).finset_le (Finset.univ.image N)
  obtain ⟨n, hn, hzn⟩ : ∃ n ≠ 0, unramifiedOfDegree K Ω z ≤ unramifiedOfDegree K Ω n := by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨1, one_ne_zero, by rw [unramifiedOfDegree_zero]; exact bot_le⟩
    · exact ⟨z, hz0, le_rfl⟩
  refine ⟨n, hn, fun y hy => ?_⟩
  let f : E →ₗ[K] Ω := ((maximalUnramified K Ω).val.comp E.val).toLinearMap
  have h := Submodule.mem_map_of_mem (f := f) (b.mem_span ⟨y, hy⟩)
  rw [Submodule.map_span, ← Set.range_comp] at h
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (unramifiedOfDegree K Ω n).toSubalgebra)
    |>.mpr ?_) h
  rintro _ ⟨i, rfl⟩
  exact hzn (hz _ (Finset.mem_image_of_mem N (Finset.mem_univ i)) (hN i))

/-- The powers of `Frob` are dense in `Gal(Kⁿʳ/K)`. -/
-- blueprint: thm:gal-max-unramified
theorem dense_zpowers_frobeniusMaximalUnramified :
    Dense (Subgroup.zpowers (frobeniusMaximalUnramified K Ω) :
      Set Gal(maximalUnramified K Ω/K)) := by
  intro σ
  rw [mem_closure_iff_nhds]
  intro U hU
  have hU' : (fun τ => σ * τ) ⁻¹' U ∈ nhds (1 : Gal(maximalUnramified K Ω/K)) :=
    (continuous_const_mul σ).continuousAt.preimage_mem_nhds (by rwa [mul_one])
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K _ _).mp hU'
  obtain ⟨n, hn, hEn⟩ := exists_le_unramifiedOfDegree K Ω E
  obtain ⟨k, hk⟩ := exists_zpow_frobeniusMaximalUnramified_eq K Ω σ hn
  refine ⟨frobeniusMaximalUnramified K Ω ^ k, ?_, k, rfl⟩
  have hmem : σ⁻¹ * frobeniusMaximalUnramified K Ω ^ k ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hy' : IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n)
        ⟨(y : Ω), hEn y hy⟩ = y := rfl
    rw [AlgEquiv.mul_apply, ← hy', ← hk, AlgEquiv.aut_inv]
    exact σ.symm_apply_apply _
  simpa using hEU hmem

open ProfiniteGrp.ProfiniteCompletion in
/-- The continuous homomorphism `Ẑ → Gal(Kⁿʳ/K)` extending `1 ↦ Frob` (universal property of the
profinite completion). -/
-- blueprint: thm:gal-max-unramified
noncomputable def zHatToGalMaximalUnramified :
    completion (GrpCat.of (Multiplicative ℤ)) →ₜ* Gal(maximalUnramified K Ω/K) :=
  haveI := isGalois_maximalUnramified K Ω
  (lift (P := InfiniteGalois.profiniteGalGrp K (maximalUnramified K Ω))
    (GrpCat.ofHom (zpowersHom _ (frobeniusMaximalUnramified K Ω)))).hom

open ProfiniteGrp.ProfiniteCompletion in
/-- `Ẑ → Gal(Kⁿʳ/K)` sends (the image of) `k ∈ ℤ` to `Frob ^ k`. -/
-- blueprint: thm:gal-max-unramified
theorem zHatToGalMaximalUnramified_etaFn (k : Multiplicative ℤ) :
    zHatToGalMaximalUnramified K Ω (etaFn (GrpCat.of (Multiplicative ℤ)) k) =
      frobeniusMaximalUnramified K Ω ^ k.toAdd := by
  have := isGalois_maximalUnramified K Ω
  have h := congrArg (fun f => f.hom k)
    (lift_eta (P := InfiniteGalois.profiniteGalGrp K (maximalUnramified K Ω))
      (GrpCat.ofHom (zpowersHom _ (frobeniusMaximalUnramified K Ω))))
  exact h

/-- `Ẑ → Gal(Kⁿʳ/K)` is surjective: its image is compact, hence closed, and contains the dense
subgroup generated by `Frob`. -/
-- blueprint: thm:gal-max-unramified
theorem zHatToGalMaximalUnramified_surjective :
    Function.Surjective (zHatToGalMaximalUnramified K Ω) := by
  have := isGalois_maximalUnramified K Ω
  have hcl : IsClosed (Set.range (zHatToGalMaximalUnramified K Ω)) :=
    (isCompact_range (zHatToGalMaximalUnramified K Ω).continuous).isClosed
  have hsub : (Subgroup.zpowers (frobeniusMaximalUnramified K Ω) : Set _) ⊆
      Set.range (zHatToGalMaximalUnramified K Ω) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨_, zHatToGalMaximalUnramified_etaFn K Ω (Multiplicative.ofAdd k)⟩
  intro σ
  have h := closure_minimal hsub hcl
  rw [(dense_zpowers_frobeniusMaximalUnramified K Ω).closure_eq] at h
  exact h (Set.mem_univ σ)

open ProfiniteGrp.ProfiniteCompletion in
/-- `Ẑ → Gal(Kⁿʳ/K)` is injective: if `z ↦ 1` and `H ≤ ℤ` has index `n`, approximate `z` by
`k ∈ ℤ` with `k ≡ z (mod H)` and `Frob ^ k` trivial on `Kₙ`; then `n = ord(Frob_{Kₙ/K}) ∣ k`, so
`k ∈ H`. -/
-- blueprint: thm:gal-max-unramified
theorem zHatToGalMaximalUnramified_injective :
    Function.Injective (zHatToGalMaximalUnramified K Ω) := by
  have := isGalois_maximalUnramified K Ω
  rw [injective_iff_map_eq_one]
  intro z hz
  apply Subtype.ext
  funext H
  set n := H.toSubgroup.index with hndef
  have hn : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have : DiscreteTopology ((diagram (GrpCat.of (Multiplicative ℤ))).obj H) := ⟨rfl⟩
  let F : IntermediateField K (maximalUnramified K Ω) :=
    IntermediateField.restrict (le_iSup (unramifiedOfDegree K Ω) n)
  have : FiniteDimensional K F :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv _).toLinearEquiv
  let U := (fun y : completion (GrpCat.of (Multiplicative ℤ)) => y.val H) ⁻¹' {z.val H} ∩
    zHatToGalMaximalUnramified K Ω ⁻¹' (F.fixingSubgroup : Set _)
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact (isOpen_discrete _).preimage ((continuous_apply H).comp continuous_subtype_val)
    · exact F.fixingSubgroup_isOpen.preimage (zHatToGalMaximalUnramified K Ω).continuous
  have hzU : z ∈ U := ⟨rfl, by simp [hz]⟩
  obtain ⟨k, hkH, hkF⟩ := (denseRange (GrpCat.of (Multiplicative ℤ))).exists_mem_open hU ⟨z, hzU⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hkH hkF
  rw [zHatToGalMaximalUnramified_etaFn] at hkF
  let := valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
  let := ValuativeRel.topologicalSpace (unramifiedOfDegree K Ω n)
  have := isNonarchimedeanLocalField_of_finite K (unramifiedOfDegree K Ω n)
  have := valuativeExtension_valuativeRelOfFinite K (unramifiedOfDegree K Ω n)
  have h1 : frobenius K (unramifiedOfDegree K Ω n) ^ Multiplicative.toAdd (α := ℤ) k = 1 := by
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    rw [← zpow_frobeniusMaximalUnramified_apply K Ω hn]
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hkF
      (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n) x)
      ((IntermediateField.mem_restrict _ _).mpr x.2)
    rw [this]
    rfl
  have h2 := orderOf_dvd_iff_zpow_eq_one.mpr h1
  rw [(isUnramified_unramifiedOfDegree K Ω hn).orderOf_frobenius,
    finrank_unramifiedOfDegree K Ω hn] at h2
  obtain ⟨j, hj⟩ := h2
  have hkmem : k ∈ H.toSubgroup := by
    have : k = ((Multiplicative.ofAdd (1 : ℤ)) ^ n) ^ j := by
      apply (Multiplicative.toAdd (α := ℤ)).injective
      simp [hj, mul_comm]
    rw [this]
    exact Subgroup.zpow_mem _ (Subgroup.pow_index_mem _ _) _
  rw [← hkH]
  exact (QuotientGroup.eq_one_iff k).mpr hkmem

/-- `Gal(Kⁿʳ/K) ≅ Ẑ` as profinite groups, where `Ẑ` is the profinite completion of `ℤ`
(written multiplicatively). -/
-- blueprint: thm:gal-max-unramified
noncomputable def galMaximalUnramifiedEquivZHat :
    Gal(maximalUnramified K Ω/K) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ)) :=
  haveI := isGalois_maximalUnramified K Ω
  let e := MulEquiv.ofBijective (zHatToGalMaximalUnramified K Ω)
    ⟨zHatToGalMaximalUnramified_injective K Ω, zHatToGalMaximalUnramified_surjective K Ω⟩
  let h := (zHatToGalMaximalUnramified K Ω).continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
  ContinuousMulEquiv.symm
    { e with
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

/-- The isomorphism `Gal(Kⁿʳ/K) ≅ Ẑ` sends `Frob` to the image of the generator
`Multiplicative.ofAdd (1 : ℤ)` of `ℤ`. -/
-- blueprint: thm:gal-max-unramified
theorem galMaximalUnramifiedEquivZHat_apply_frobenius :
    galMaximalUnramifiedEquivZHat K Ω (frobeniusMaximalUnramified K Ω) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))
        (Multiplicative.ofAdd (1 : ℤ)) := by
  rw [galMaximalUnramifiedEquivZHat, ContinuousMulEquiv.symm_apply_eq]
  exact ((zHatToGalMaximalUnramified_etaFn K Ω (Multiplicative.ofAdd (1 : ℤ))).trans
    (zpow_one _)).symm

/-- `Frob ≠ 1` in `Gal(Kⁿʳ/K)`: it restricts to `Frob_{K₂/K}`, of order `2`. -/
-- blueprint: thm:gal-max-unramified
theorem frobeniusMaximalUnramified_ne_one : frobeniusMaximalUnramified K Ω ≠ 1 := by
  intro h1
  let := valuativeRelOfFinite K (unramifiedOfDegree K Ω 2)
  let := ValuativeRel.topologicalSpace (unramifiedOfDegree K Ω 2)
  have := isNonarchimedeanLocalField_of_finite K (unramifiedOfDegree K Ω 2)
  have := valuativeExtension_valuativeRelOfFinite K (unramifiedOfDegree K Ω 2)
  have h2 : frobenius K (unramifiedOfDegree K Ω 2) = 1 := by
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    rw [← frobeniusMaximalUnramified_apply K Ω two_ne_zero, h1]
    rfl
  have h3 := (isUnramified_unramifiedOfDegree K Ω two_ne_zero).orderOf_frobenius
  rw [h2, orderOf_one, finrank_unramifiedOfDegree K Ω two_ne_zero] at h3
  exact absurd h3 (by norm_num)

/-- The isomorphism `Gal(Kⁿʳ/K) ≅ Ẑ` sends `Frob` to `1`. -/
-- blueprint: thm:gal-max-unramified
theorem galMaximalUnramifiedEquivZHat_frobenius :
    galMaximalUnramifiedEquivZHat K Ω (frobeniusMaximalUnramified K Ω) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))
        (Multiplicative.ofAdd 1) :=
  -- blueprint: thm:gal-max-unramified. Statement under review: `Multiplicative.ofAdd 1` elaborates
  -- with `1` the identity of `↑(GrpCat.of (Multiplicative ℤ))`, so the right-hand side is `1` and
  -- the statement is false (`frobeniusMaximalUnramified_ne_one`). The intended statement, with
  -- `Multiplicative.ofAdd (1 : ℤ)`, is `galMaximalUnramifiedEquivZHat_apply_frobenius`.
  sorry

end LocalField
