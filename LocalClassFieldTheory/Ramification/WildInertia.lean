/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Layers
public import LocalClassFieldTheory.UnitsCohomology.Basic

/-!
# The wild inertia group of a finite Galois extension of local fields

For `L / K` a finite Galois extension of nonarchimedean local fields with residue characteristic
`p`, `G = Gal(L/K)` has the normal series `G ⊇ G₀ ⊇ G₁` of the inertia group `G₀` (the kernel of
the reduction `G → Gal(𝓀[L]/𝓀[K])`) and the wild inertia group `G₁`, the elements `σ` with
`(σ - 1) 𝔪ⁱ ⊆ 𝔪ⁱ⁺¹` for all `i`, `𝔪 = 𝓂[L]`. Then:

* `G₁` is a normal `p`-subgroup of `G`: an element of `G₁` of order `n` prime to `p` moves no `x`,
  as `σʲ x - x ≡ j (σ x - x) mod 𝔪ᵐ⁺¹` when `σ x - x ∈ 𝔪ᵐ`;
* the tame character `θ : G₀ → 𝓀[L]ˣ`, `σ ↦ σ(π)/π mod 𝔪`, is a homomorphism with kernel `G₁`,
  so `[G₀ : G₁]` divides `#𝓀[L]ˣ` and is prime to `p` (a unit of a field of characteristic `p`
  of order `p` is `1`);
* `G/G₀` embeds in `Gal(𝓀[L]/𝓀[K])`, which is cyclic.

By group theory `G` then has a normal subgroup `N ⊇ G₁` with `[N : G₁]` prime to `p` and `G/N`
cyclic of `p`-power order (the preimage of the subgroup of `G/G₀` of order prime to `p`). For
`G_K = Gal(Kˢᵉᵖ/K)` and an open normal subgroup `U`, applied to the fixed field of `U`, this gives
open normal subgroups `U ≤ N ≤ M` of `G_K`, every element of `N` having a `p`-power in `U`, with
`[M : N]` prime to `p` and `G_K / M` cyclic of `p`-power order: the input of the wild case of the
local Euler–Poincaré formula (`LocalField.localEulerPoincare_of_natCard_eq_pow`).

## Main definitions

* `LocalField.wildInertia`: the wild inertia group `G₁` of `L / K`.
* `LocalField.tameCharacter`: the tame character `G₀ → 𝓀[L]ˣ`, `σ ↦ σ(π)/π mod 𝓂[L]`, for a
  uniformiser `π` of `L`.

## Main statements

* `LocalField.isPGroup_wildInertia`: `G₁` is a `p`-group, `p` the residue characteristic.
* `LocalField.ker_tameCharacter`: the kernel of the tame character is `G₁`.
* `LocalField.coprime_relIndex_wildInertia_inertia`: `[G₀ : G₁]` is prime to `p`.
* `LocalField.isCyclic_quotient_inertia`: `G / G₀` is cyclic.
* `LocalField.exists_normal_wildInertia_le_isCyclic_quotient`: a normal subgroup `N ⊇ G₁` with
  `[N : G₁]` prime to `p` and `G / N` cyclic of `p`-power order.
* `LocalField.exists_wild_tame_normal_subgroups`: the same for the finite quotients of `G_K`.
* `LocalField.ringChar_residueField_eq`: the residue characteristic is unchanged in a finite
  extension.

## Implementation notes

The inertia group is Mathlib's `Ideal.inertia` of `𝓂[L]`, which is the kernel of
`LocalField.galResidueHom` (`LocalField.ker_galResidueHom`). The wild inertia group is defined by
the condition `(σ - 1) 𝔪ⁱ ⊆ 𝔪ⁱ⁺¹` for all `i` rather than by `(σ - 1) 𝒪[L] ⊆ 𝔪²`: it is the kernel
of the tame character on the inertia group without any appeal to Teichmüller representatives, and
the order argument uses the condition for every `i`. (The two conditions agree, but this file does
not need it.)

This file formalises the node `thm:local-galois-structure` of blueprint chapter
`chap:poitou-tate`.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §5

## Tags

ramification group, wild inertia, tame character, local field, Galois group
-/

@[expose] public section

open ValuativeRel

/-- **Krull's intersection theorem, element form**: in a noetherian local ring, a nonzero element
lies in some power `𝔪ᵐ` of the maximal ideal but not in `𝔪ᵐ⁺¹`. -/
-- blueprint: thm:local-galois-structure
theorem IsLocalRing.exists_mem_maximalIdeal_pow_notMem_pow_succ {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {y : R} (hy : y ≠ 0) :
    ∃ m : ℕ, y ∈ maximalIdeal R ^ m ∧ y ∉ maximalIdeal R ^ (m + 1) := by
  have hex : ∃ i : ℕ, y ∉ maximalIdeal R ^ i := by
    by_contra! h
    have h0 : y ∈ ⨅ i : ℕ, maximalIdeal R ^ i := Submodule.mem_iInf _ |>.2 h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top,
      Ideal.mem_bot] at h0
    exact hy h0
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h0 => by
    have h := Nat.find_spec hex
    rw [h0, pow_zero, Ideal.one_eq_top] at h
    exact h Submodule.mem_top
  refine ⟨m, ?_, ?_⟩
  · by_contra h
    exact Nat.find_min hex (m := m) (by omega) h
  · rw [← Nat.succ_eq_add_one, ← hm]
    exact Nat.find_spec hex

/-- In a discrete valuation ring with uniformiser `π`, `x ∈ 𝔪ⁱ` iff `πⁱ ∣ x`. -/
-- blueprint: thm:local-galois-structure
theorem Irreducible.mem_maximalIdeal_pow_iff_dvd {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) {x : R} {i : ℕ} :
    x ∈ IsLocalRing.maximalIdeal R ^ i ↔ π ^ i ∣ x := by
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- **A normal subgroup with cyclic quotient of `p`-power order**: let `W ≤ I` be subgroups of a
finite group `G`, `I` normal with `G ⧸ I` cyclic, and `[I : W]` prime to the prime `p`. Then
there is a normal subgroup `N ⊇ W` of `G` with `[N : W]` prime to `p` and `G ⧸ N` cyclic of
`p`-power order: the preimage of the subgroup of `G ⧸ I` of order prime to `p`. -/
-- blueprint: thm:local-galois-structure
theorem Subgroup.exists_normal_isCyclic_quotient_index_eq_pow {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {W I : Subgroup G} [I.Normal] (hWI : W ≤ I)
    (hcop : (W.relIndex I).Coprime p) (hI : IsCyclic (G ⧸ I)) :
    ∃ (N : Subgroup G) (_ : N.Normal), W ≤ N ∧ (W.relIndex N).Coprime p ∧ IsCyclic (G ⧸ N) ∧
      ∃ a : ℕ, N.index = p ^ a := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := G ⧸ I)
  set f := I.index with hf
  have hf0 : f ≠ 0 := Subgroup.index_ne_zero_of_finite
  set a := f.factorization p
  have hoc : orderOf c = f := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hc, hf, Subgroup.index]
  have hdvd : p ^ a ∣ orderOf c := hoc ▸ Nat.ordProj_dvd f p
  -- `Q`, the subgroup of `G ⧸ I` of order prime to `p` and index `pᵃ`
  set Q := Subgroup.zpowers (c ^ p ^ a)
  have hcomm : ∀ x y : G ⧸ I, x * y = y * x := (IsCyclic.commGroup (α := G ⧸ I)).mul_comm
  have : Q.Normal := ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  have hQcard : Nat.card Q = ordCompl[p] f := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) hdvd, hoc]
  set N := Q.comap (QuotientGroup.mk' I)
  have hIN : I ≤ N := fun g hg => by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg]
    exact Q.one_mem
  refine ⟨N, inferInstance, hWI.trans hIN, ?_, ?_, a, ?_⟩
  · -- `[N : W] = [N : I] [I : W]` and `[N : I] = #Q`
    rw [← Subgroup.relIndex_mul_relIndex W I N hWI hIN, Nat.coprime_mul_iff_left]
    refine ⟨hcop, ?_⟩
    have h : I.relIndex N = Nat.card Q := by
      have h1 := Subgroup.relIndex_comap (⊥ : Subgroup (G ⧸ I)) (QuotientGroup.mk' I) N
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk',
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective I),
        Subgroup.relIndex_bot_left] at h1
      exact h1
    rw [h, hQcard]
    exact (Nat.coprime_ordCompl hp hf0).symm
  · -- `G ⧸ N` is a quotient of the cyclic group `G ⧸ I`
    refine isCyclic_of_surjective (QuotientGroup.map I N (MonoidHom.id G) hIN) fun x => ?_
    induction x using QuotientGroup.induction_on with
    | H g => exact ⟨g, rfl⟩
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective I)]
    have h := Q.card_mul_index
    rw [hQcard, ← Subgroup.index_eq_card, ← hf] at h
    refine Nat.eq_of_mul_eq_mul_left (Nat.ordCompl_pos p hf0) ?_
    rw [h, mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self f p).symm

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-! ### The wild inertia group -/

/-- The **wild inertia group** `G₁` of `L / K` (the first ramification group, lower numbering):
the `σ ∈ Gal(L/K)` with `σ x - x ∈ 𝔪ⁱ⁺¹` for every `x ∈ 𝔪ⁱ` and every `i`, `𝔪 = 𝓂[L]`, that is,
acting trivially on the graded pieces `𝔪ⁱ/𝔪ⁱ⁺¹`. -/
-- blueprint: thm:local-galois-structure
def wildInertia : Subgroup Gal(L/K) where
  carrier := {σ | ∀ (i : ℕ) (x : 𝒪[L]), x ∈ 𝓂[L] ^ i → σ • x - x ∈ 𝓂[L] ^ (i + 1)}
  mul_mem' {σ τ} hσ hτ i x hx := by
    have h : (σ * τ) • x - x = σ • (τ • x - x) + (σ • x - x) := by
      rw [smul_sub, mul_smul]
      abel
    rw [h]
    exact add_mem (smul_mem_maximalIdeal_pow K L σ (hτ i x hx)) (hσ i x hx)
  one_mem' i x _ := by
    rw [one_smul, sub_self]
    exact zero_mem _
  inv_mem' {σ} hσ i x hx := by
    have h : σ⁻¹ • x - x = -(σ • (σ⁻¹ • x) - σ⁻¹ • x) := by
      rw [smul_inv_smul]
      abel
    rw [h]
    exact neg_mem (hσ i _ (smul_mem_maximalIdeal_pow K L σ⁻¹ hx))

variable {K L} in
/-- Membership in the wild inertia group, unfolded. -/
-- blueprint: thm:local-galois-structure
theorem mem_wildInertia {σ : Gal(L/K)} :
    σ ∈ wildInertia K L ↔ ∀ (i : ℕ) (x : 𝒪[L]), x ∈ 𝓂[L] ^ i → σ • x - x ∈ 𝓂[L] ^ (i + 1) :=
  Iff.rfl

/-- The wild inertia group is normal: `Gal(L/K)` preserves the powers of `𝓂[L]`. -/
-- blueprint: thm:local-galois-structure
instance wildInertia_normal : (wildInertia K L).Normal where
  conj_mem σ hσ τ i x hx := by
    have h : (τ * σ * τ⁻¹) • x - x = τ • (σ • (τ⁻¹ • x) - τ⁻¹ • x) := by
      rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]
    rw [h]
    exact smul_mem_maximalIdeal_pow K L τ (hσ i _ (smul_mem_maximalIdeal_pow K L τ⁻¹ hx))

/-- The wild inertia group is contained in the inertia group (the case `i = 0`). -/
-- blueprint: thm:local-galois-structure
theorem wildInertia_le_inertia : wildInertia K L ≤ 𝓂[L].inertia Gal(L/K) := fun σ hσ x => by
  simpa using hσ 0 x (by simp)

/-! ### The inertia group and the residue Galois group -/

/-- The inertia group is the kernel of the reduction `Gal(L/K) → Gal(𝓀[L]/𝓀[K])`. -/
-- blueprint: thm:local-galois-structure
theorem ker_galResidueHom : (galResidueHom K L).ker = 𝓂[L].inertia Gal(L/K) := by
  ext σ
  -- `galResidueHom σ` is induced by `σ` on representatives (`LocalField.galResidueHom_apply_mk`,
  -- which is stated for local fields `L`)
  have hmk (x : 𝒪[L]) : galResidueHom K L σ (Ideal.Quotient.mk 𝓂[L] x) =
      Ideal.Quotient.mk 𝓂[L] (σ • x) := rfl
  rw [MonoidHom.mem_ker, Ideal.mem_inertia, AlgEquiv.ext_iff]
  constructor
  · intro h x
    have := h (Ideal.Quotient.mk 𝓂[L] x)
    rw [hmk, AlgEquiv.one_apply, Ideal.Quotient.eq] at this
    exact this
  · intro h x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hmk, AlgEquiv.one_apply, Ideal.Quotient.eq]
    exact h x

/-- The inertia group is normal (`LocalField.ker_galResidueHom`). -/
-- blueprint: thm:local-galois-structure
instance inertia_normal : (𝓂[L].inertia Gal(L/K)).Normal :=
  ker_galResidueHom K L ▸ MonoidHom.normal_ker _

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

variable {K L} in
/-- **An element of the wild inertia group of order prime to `p` is trivial**: if `σ ∈ G₁`,
`σⁿ = 1` and `n` is nonzero in `𝓀[L]`, then `σ = 1`. If `y = σ x - x ≠ 0` lies in `𝔪ᵐ` but not
in `𝔪ᵐ⁺¹`, then `σʲ x - x ≡ j y mod 𝔪ᵐ⁺¹` for all `j` (as `σ y ≡ y mod 𝔪ᵐ⁺¹`); for `j = n` this
gives `n y ∈ 𝔪ᵐ⁺¹`, and `n` is a unit. So `σ` fixes `𝒪[L]`, hence `L`. -/
-- blueprint: thm:local-galois-structure
theorem eq_one_of_mem_wildInertia_of_pow_eq_one {σ : Gal(L/K)} (hσ : σ ∈ wildInertia K L)
    {n : ℕ} (hn : σ ^ n = 1) (hn𝓀 : (n : 𝓀[L]) ≠ 0) : σ = 1 := by
  have hu : IsUnit (n : 𝒪[L]) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    exact hn𝓀
  -- `σ` fixes `𝒪[L]`
  have hfix (x : 𝒪[L]) : σ • x = x := by
    by_contra hne
    set y := σ • x - x with hy
    have hy' : σ • x = x + y := by
      rw [hy]
      abel
    have hs (t : 𝒪[L]) : σ • t = MulSemiringAction.toRingHom Gal(L/K) 𝒪[L] σ t := rfl
    obtain ⟨m, hym, hym'⟩ := IsLocalRing.exists_mem_maximalIdeal_pow_notMem_pow_succ
      (sub_ne_zero.2 hne)
    have hσy := hσ m y hym
    -- `σʲ x - x ≡ j y mod 𝔪ᵐ⁺¹`
    have key (j : ℕ) : σ ^ j • x - x - (j : 𝒪[L]) * y ∈ 𝓂[L] ^ (m + 1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h : σ ^ (j + 1) • x - x - ((j + 1 : ℕ) : 𝒪[L]) * y =
            σ • (σ ^ j • x - x - (j : 𝒪[L]) * y) + (j : 𝒪[L]) * (σ • y - y) := by
          rw [pow_succ', mul_smul, hs (σ ^ j • x - x - (j : 𝒪[L]) * y), map_sub, map_sub, map_mul,
            map_natCast, ← hs, ← hs, ← hs]
          push_cast
          linear_combination hy'
        rw [h]
        exact add_mem (smul_mem_maximalIdeal_pow K L σ ih) (Ideal.mul_mem_left _ _ hσy)
    have h := key n
    rw [hn, one_smul, sub_self, zero_sub, neg_mem_iff] at h
    exact hym' ((Ideal.unit_mul_mem_iff_mem _ hu).1 h)
  -- hence `L`: an element of `L` or its inverse lies in `𝒪[L]`
  refine AlgEquiv.ext fun z => ?_
  rcases le_total (valuation L z) 1 with hz | hz
  · exact congrArg Subtype.val (hfix ⟨z, hz⟩)
  · have hzi : valuation L z⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ hz
    have h := congrArg Subtype.val (hfix ⟨z⁻¹, hzi⟩)
    rw [coe_smul_integer] at h
    rw [AlgEquiv.one_apply]
    simpa [map_inv₀] using h

/-- **The wild inertia group is a `p`-group**, `p` the residue characteristic: for `σ ∈ G₁` of
order `pᵏ m` with `p ∤ m`, `σ^(pᵏ) ∈ G₁` has order dividing `m`, so it is trivial
(`LocalField.eq_one_of_mem_wildInertia_of_pow_eq_one`). -/
-- blueprint: thm:local-galois-structure
theorem isPGroup_wildInertia : IsPGroup (ringChar 𝓀[L]) (wildInertia K L) := by
  have hp : (ringChar 𝓀[L]).Prime := CharP.prime_ringChar 𝓀[L]
  intro σ
  set p := ringChar 𝓀[L]
  set n := orderOf σ
  have hn0 : n ≠ 0 := (orderOf_pos σ).ne'
  refine ⟨n.factorization p, Subtype.ext ?_⟩
  have h1 : ((σ ^ p ^ n.factorization p) ^ ordCompl[p] n : wildInertia K L) = 1 := by
    rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self, pow_orderOf_eq_one]
  have h2 : ((ordCompl[p] n : ℕ) : 𝓀[L]) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff 𝓀[L] p]
    exact Nat.not_dvd_ordCompl hp hn0
  exact eq_one_of_mem_wildInertia_of_pow_eq_one (σ ^ p ^ n.factorization p).property
    (by simpa using congrArg Subtype.val h1) h2

/-! ### The tame character -/

variable {K L} in
/-- For a uniformiser `π` of `L` and `σ ∈ Gal(L/K)`, `σ π = π u` for a unit `u` of `𝒪[L]`: `σ π`
is again irreducible, hence associated to `π`. -/
-- blueprint: thm:local-galois-structure
theorem exists_smul_eq_mul_unit {π : 𝒪[L]} (hπ : Irreducible π) (σ : Gal(L/K)) :
    ∃ u : 𝒪[L]ˣ, σ • π = π * u := by
  have h : Irreducible (σ • π) :=
    hπ.map (MulSemiringAction.toRingEquiv Gal(L/K) 𝒪[L] σ).toMulEquiv
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible 𝒪[L] hπ h
  exact ⟨u, hu.symm⟩

variable {K L} in
/-- The unit `σ(π)/π` of `𝒪[L]`, for a uniformiser `π` of `L`
(`LocalField.exists_smul_eq_mul_unit`). -/
-- blueprint: thm:local-galois-structure
noncomputable def smulUniformizerUnit {π : 𝒪[L]} (hπ : Irreducible π) (σ : Gal(L/K)) : 𝒪[L]ˣ :=
  (exists_smul_eq_mul_unit hπ σ).choose

variable {K L} in
/-- `σ π = π · σ(π)/π`. -/
-- blueprint: thm:local-galois-structure
theorem smul_eq_mul_smulUniformizerUnit {π : 𝒪[L]} (hπ : Irreducible π) (σ : Gal(L/K)) :
    σ • π = π * smulUniformizerUnit hπ σ :=
  (exists_smul_eq_mul_unit hπ σ).choose_spec

variable {K L} in
/-- An element of the inertia group acts trivially on the residue field. -/
-- blueprint: thm:local-galois-structure
theorem residue_smul_of_mem_inertia {σ : Gal(L/K)} (hσ : σ ∈ 𝓂[L].inertia Gal(L/K)) (t : 𝒪[L]) :
    IsLocalRing.residue 𝒪[L] (σ • t) = IsLocalRing.residue 𝒪[L] t := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact Ideal.mem_inertia.1 hσ t

variable {K L} in
/-- The **tame character** `θ : G₀ → 𝓀[L]ˣ`, `σ ↦ σ(π)/π mod 𝓂[L]`, on the inertia group `G₀`, for
a uniformiser `π` of `L`. It is a homomorphism, as `(στ)(π)/π = σ(π)/π · σ(τ(π)/π)` and `σ ∈ G₀`
acts trivially on the residue field. -/
-- blueprint: thm:local-galois-structure
noncomputable def tameCharacter {π : 𝒪[L]} (hπ : Irreducible π) :
    𝓂[L].inertia Gal(L/K) →* 𝓀[L]ˣ where
  toFun σ := Units.map (IsLocalRing.residue 𝒪[L]) (smulUniformizerUnit hπ (σ : Gal(L/K)))
  map_one' := by
    have h : smulUniformizerUnit hπ (1 : Gal(L/K)) = 1 := Units.ext <| mul_left_cancel₀ hπ.ne_zero
      (by rw [← smul_eq_mul_smulUniformizerUnit, one_smul, Units.val_one, mul_one])
    rw [OneMemClass.coe_one, h, map_one]
  map_mul' σ τ := by
    have h : (smulUniformizerUnit hπ ((σ * τ : 𝓂[L].inertia Gal(L/K)) : Gal(L/K)) : 𝒪[L]) =
        smulUniformizerUnit hπ (σ : Gal(L/K)) * ((σ : Gal(L/K)) •
          (smulUniformizerUnit hπ (τ : Gal(L/K)) : 𝒪[L])) := by
      refine mul_left_cancel₀ hπ.ne_zero ?_
      rw [← smul_eq_mul_smulUniformizerUnit, Subgroup.coe_mul, mul_smul,
        smul_eq_mul_smulUniformizerUnit hπ (τ : Gal(L/K)), smul_mul',
        smul_eq_mul_smulUniformizerUnit hπ (σ : Gal(L/K)), mul_assoc]
    ext
    rw [Units.coe_map, Units.val_mul, Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass, h,
      map_mul, residue_smul_of_mem_inertia σ.property]

variable {K L} in
/-- The tame character is the residue of `σ(π)/π`. -/
-- blueprint: thm:local-galois-structure
theorem coe_tameCharacter_apply {π : 𝒪[L]} (hπ : Irreducible π) (σ : 𝓂[L].inertia Gal(L/K)) :
    (tameCharacter hπ σ : 𝓀[L]) =
      IsLocalRing.residue 𝒪[L] (smulUniformizerUnit hπ (σ : Gal(L/K))) :=
  rfl

variable {K L} in
/-- **The kernel of the tame character is the wild inertia group**: for `σ ∈ G₀`,
`σ(π)/π ≡ 1 mod 𝔪` iff `σ ∈ G₁`. If `σ π = π u` with `u ≡ 1`, then for `x = πⁱ z`,
`σ x - x = πⁱ (uⁱ σ(z) - z)` and `uⁱ σ(z) ≡ z`; conversely `σ π - π = π (u - 1) ∈ 𝔪²` forces
`u - 1 ∈ 𝔪`. -/
-- blueprint: thm:local-galois-structure
theorem tameCharacter_eq_one_iff {π : 𝒪[L]} (hπ : Irreducible π) (σ : 𝓂[L].inertia Gal(L/K)) :
    tameCharacter hπ σ = 1 ↔ (σ : Gal(L/K)) ∈ wildInertia K L := by
  set u := smulUniformizerUnit hπ (σ : Gal(L/K))
  have hu : (σ : Gal(L/K)) • π = π * u := smul_eq_mul_smulUniformizerUnit hπ _
  have h1 : tameCharacter hπ σ = 1 ↔ (u : 𝒪[L]) - 1 ∈ 𝓂[L] := by
    rw [Units.ext_iff, coe_tameCharacter_apply, Units.val_one, ← sub_eq_zero, ← map_one
      (IsLocalRing.residue 𝒪[L]), ← map_sub, IsLocalRing.residue_eq_zero_iff]
  rw [h1]
  constructor
  · intro hu1 i x hx
    obtain ⟨z, rfl⟩ := hπ.mem_maximalIdeal_pow_iff_dvd.1 hx
    rw [hπ.mem_maximalIdeal_pow_iff_dvd]
    have hw : (u : 𝒪[L]) ^ i * ((σ : Gal(L/K)) • z) - z ∈ 𝓂[L] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul, map_pow,
        residue_smul_of_mem_inertia σ.property]
      have : IsLocalRing.residue 𝒪[L] (u : 𝒪[L]) = 1 := by
        rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[L]), ← map_sub,
          IsLocalRing.residue_eq_zero_iff]
        exact hu1
      rw [this, one_pow, one_mul, sub_self]
    obtain ⟨w, hw'⟩ := hπ.mem_maximalIdeal_pow_iff_dvd (i := 1).1 (by rwa [pow_one])
    refine ⟨w, ?_⟩
    rw [smul_mul', smul_pow', hu, mul_pow, mul_assoc, ← mul_sub, hw', pow_one, pow_succ, mul_assoc]
  · intro hσ
    have h := hσ 1 π (by rw [pow_one]; exact (IsLocalRing.mem_maximalIdeal _).2 hπ.not_isUnit)
    rw [hu, hπ.mem_maximalIdeal_pow_iff_dvd, ← mul_sub_one, pow_two,
      mul_dvd_mul_iff_left hπ.ne_zero] at h
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact h

variable {K L} in
/-- The kernel of the tame character is the wild inertia group, as a subgroup of the inertia
group. -/
-- blueprint: thm:local-galois-structure
theorem ker_tameCharacter {π : 𝒪[L]} (hπ : Irreducible π) :
    (tameCharacter (K := K) hπ).ker = (wildInertia K L).subgroupOf (𝓂[L].inertia Gal(L/K)) := by
  ext σ
  rw [MonoidHom.mem_ker, tameCharacter_eq_one_iff, Subgroup.mem_subgroupOf]

/-- **The index of the wild inertia group in the inertia group is prime to `p`**: `G₀/G₁` embeds
in `𝓀[L]ˣ` by the tame character (`LocalField.ker_tameCharacter`), and a unit `x` of `𝓀[L]` with
`xᵖ = 1` is `1`, as `(x - 1)ᵖ = xᵖ - 1` in characteristic `p`; so `G₀/G₁` has no element of order
`p`. -/
-- blueprint: thm:local-galois-structure
theorem coprime_relIndex_wildInertia_inertia :
    ((wildInertia K L).relIndex (𝓂[L].inertia Gal(L/K))).Coprime (ringChar 𝓀[L]) := by
  have hp : (ringChar 𝓀[L]).Prime := CharP.prime_ringChar 𝓀[L]
  have : Fact (ringChar 𝓀[L]).Prime := ⟨hp⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, Subgroup.relIndex, ← ker_tameCharacter hπ,
    Subgroup.index_ker]
  intro hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (ringChar 𝓀[L]) hdvd
  have h1 : ((x : 𝓀[L]ˣ) : 𝓀[L]) ^ ringChar 𝓀[L] = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, ← hx, pow_orderOf_eq_one,
      OneMemClass.coe_one, Units.val_one]
  have h2 : ((x : 𝓀[L]ˣ) : 𝓀[L]) = 1 := by
    have h3 : (((x : 𝓀[L]ˣ) : 𝓀[L]) - 1) ^ ringChar 𝓀[L] = 0 := by
      rw [sub_pow_char, h1, one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 h3)
  have hx1 : x = 1 := Subtype.ext (Units.ext h2)
  rw [hx1, orderOf_one] at hx
  exact hp.one_lt.ne hx

/-- **The quotient by the inertia group is cyclic**: it embeds in the Galois group of the residue
extension (`LocalField.ker_galResidueHom`), which is cyclic, as the residue fields are finite. -/
-- blueprint: thm:local-galois-structure
theorem isCyclic_quotient_inertia : IsCyclic (Gal(L/K) ⧸ 𝓂[L].inertia Gal(L/K)) := by
  let : Field (𝒪[K] ⧸ 𝓂[K]) := Ideal.Quotient.field _
  let : Field (𝒪[L] ⧸ 𝓂[L]) := Ideal.Quotient.field _
  have : IsCyclic (galResidueHom K L).range := Subgroup.isCyclic _
  exact isCyclic_of_surjective ((QuotientGroup.quotientKerEquivRange (galResidueHom K L)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (ker_galResidueHom K L))) (MulEquiv.surjective _)

/-- **The structure of the Galois group of a finite Galois extension of local fields**: there is
a normal subgroup `N` of `Gal(L/K)` containing the wild inertia group `G₁`, with `[N : G₁]` prime
to the residue characteristic `p` and `Gal(L/K) ⧸ N` cyclic of `p`-power order. With `G₀` the
inertia group, `G₁ ≤ G₀` (`LocalField.wildInertia_le_inertia`), `[G₀ : G₁]` is prime to `p`
(`LocalField.coprime_relIndex_wildInertia_inertia`) and `Gal(L/K) ⧸ G₀` is cyclic
(`LocalField.isCyclic_quotient_inertia`); conclude by
`Subgroup.exists_normal_isCyclic_quotient_index_eq_pow`. -/
-- blueprint: thm:local-galois-structure
theorem exists_normal_wildInertia_le_isCyclic_quotient :
    ∃ (N : Subgroup Gal(L/K)) (_ : N.Normal), wildInertia K L ≤ N ∧
      ((wildInertia K L).relIndex N).Coprime (ringChar 𝓀[L]) ∧ IsCyclic (Gal(L/K) ⧸ N) ∧
      ∃ a : ℕ, N.index = ringChar 𝓀[L] ^ a :=
  Subgroup.exists_normal_isCyclic_quotient_index_eq_pow (CharP.prime_ringChar 𝓀[L])
    (wildInertia_le_inertia K L) (coprime_relIndex_wildInertia_inertia K L)
    (isCyclic_quotient_inertia K L)

/-- **The residue characteristic is unchanged in a finite extension**: an integer is zero in
`𝓀[K]` iff it lies in `𝓂[K]`, iff its image lies in `𝓂[L]` (`𝒪[K] → 𝒪[L]` is a local
homomorphism, and an integer that is a unit of `𝒪[K]` stays a unit of `𝒪[L]`). -/
-- blueprint: thm:local-galois-structure
theorem ringChar_residueField_eq : ringChar 𝓀[L] = ringChar 𝓀[K] := by
  have : CharP 𝓀[L] (ringChar 𝓀[K]) := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff 𝓀[K] (ringChar 𝓀[K]), ← map_natCast (IsLocalRing.residue 𝒪[L]),
      ← map_natCast (IsLocalRing.residue 𝒪[K]), IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.residue_eq_zero_iff]
    constructor
    · intro h
      by_contra hn
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
      have hu := hn.map (algebraMap 𝒪[K] 𝒪[L])
      rw [map_natCast] at hu
      exact (IsLocalRing.mem_maximalIdeal _).1 h hu
    · intro h
      simpa using map_nonunit (algebraMap 𝒪[K] 𝒪[L]) _ h⟩
  exact ringChar.eq 𝓀[L] _

/-! ### The finite quotients of the absolute Galois group -/

open IntermediateField SeparableClosure

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **Wild and tame subgroups of the finite quotients of `G_K`**: for `U` open and normal in
`G_K = Gal(Kˢᵉᵖ/K)` there are normal subgroups `U ≤ N ≤ M` of `G_K` such that every element of `N`
has a `p`-th power power in `U` (`p` the residue characteristic), `[M : N]` is prime to `p`, and
`G_K ⧸ M` is cyclic of `p`-power order. These are the preimages, under `G_K → Gal(L/K)` for `L` the
fixed field of `U`, of the wild inertia group of `L / K` and of the subgroup of
`LocalField.exists_normal_wildInertia_le_isCyclic_quotient`. -/
-- blueprint: thm:local-galois-structure
theorem exists_wild_tame_normal_subgroups (U : Subgroup G_K) [U.Normal]
    (hU : IsOpen (U : Set G_K)) :
    ∃ (N M : Subgroup G_K) (_ : N.Normal) (_ : M.Normal), U ≤ N ∧ N ≤ M ∧
      (∀ g ∈ N, ∃ k : ℕ, g ^ ringChar 𝓀[K] ^ k ∈ U) ∧ (N.relIndex M).Coprime (ringChar 𝓀[K]) ∧
      IsCyclic (G_K ⧸ M) ∧ ∃ a : ℕ, M.index = ringChar 𝓀[K] ^ a := by
  set E := fixedField U
  have : FiniteDimensional K E := finiteDimensional_fixedField K ⟨U, hU⟩
  have : IsGalois K E := isGalois_fixedField K ⟨⟨U, hU⟩, inferInstance⟩
  let := valuativeRelOfFinite K E
  let := ValuativeRel.topologicalSpace E
  have := isNonarchimedeanLocalField_of_finite K E
  have := valuativeExtension_valuativeRelOfFinite K E
  have hp := ringChar_residueField_eq K E
  obtain ⟨N₀, hN₀n, hWN₀, hcop, hcyc, a, ha⟩ := exists_normal_wildInertia_le_isCyclic_quotient K E
  -- `ψ : G_K → Gal(E/K)`, onto with kernel `U`
  set ψ : G_K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hψ : Function.Surjective ψ := AlgEquiv.restrictNormalHom_surjective _
  have hker : ψ.ker = U := by
    rw [IntermediateField.restrictNormalHom_ker E,
      InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen hU⟩]
  refine ⟨(wildInertia K E).comap ψ, N₀.comap ψ, inferInstance, inferInstance, ?_,
    Subgroup.comap_mono hWN₀, ?_, ?_, ?_, a, ?_⟩
  · intro g hg
    have h1 : ψ g = 1 := by
      rw [← MonoidHom.mem_ker, hker]
      exact hg
    rw [Subgroup.mem_comap, h1]
    exact (wildInertia K E).one_mem
  · intro g hg
    obtain ⟨k, hk⟩ := isPGroup_wildInertia K E ⟨ψ g, hg⟩
    refine ⟨k, ?_⟩
    rw [← hker, MonoidHom.mem_ker, map_pow, ← hp]
    simpa using congrArg Subtype.val hk
  · rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hψ, ← hp]
    exact hcop
  · have hkerM : ((QuotientGroup.mk' N₀).comp ψ).ker = N₀.comap ψ := by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    have hsurj : Function.Surjective ((QuotientGroup.mk' N₀).comp ψ) := by
      rw [MonoidHom.coe_comp]
      exact (QuotientGroup.mk'_surjective N₀).comp hψ
    let e : Gal(E/K) ⧸ N₀ ≃* G_K ⧸ N₀.comap ψ :=
      (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).symm.trans
        (QuotientGroup.quotientMulEquivOfEq hkerM)
    exact isCyclic_of_surjective e e.surjective
  · rw [Subgroup.index_comap_of_surjective _ hψ, ha, hp]

end LocalField
