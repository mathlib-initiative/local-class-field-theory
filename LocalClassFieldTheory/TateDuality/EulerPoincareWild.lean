/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Ramification.WildInertia
public import LocalClassFieldTheory.TateDuality.EulerPoincare

/-!
# The wild case of the local Euler–Poincaré formula

For `K` a nonarchimedean local field with residue characteristic `p` and `A` a finite discrete
`G_K`-module of `p`-power order, nonzero in `K` (so `K` has characteristic `0` unless `A = 0`),
Tate's formula `χ(G_K, A) = ‖#A‖_K` (Neukirch–Schmidt–Wingberg VII 7.3.1) is reduced to the case
of a module killed by `p` on which `G_K` acts through a finite quotient of order prime to `p`
(`LocalField.localEulerPoincare_of_coprime`, the blueprint-anchored frontier of this file). With
the tame case (`LocalField.tateEulerChar_eq_one`) this gives the formula for every finite discrete
module of order nonzero in `K` (`LocalField.localEulerPoincare`).

Write `φ(A) = χ(G_K, A) / ‖#A‖_K`, a positive rational number, multiplicative in short exact
sequences. The reduction:

* by dévissage along `0 → pA → A → A/pA → 0`, it suffices to treat `A` killed by `p`
  (`LocalField.localEulerPoincare_of_nsmul_eq_zero`);
* let `U ⊴ G_K` be open, acting trivially on `A`; the structure of `Gal(L/K)`, `L` the fixed field
  of `U`, gives normal subgroups `U ≤ N ≤ M` of `G_K`, `N/U` a `p`-group, `[M : N]` prime to `p`
  and `G_K/M` cyclic of order `pᵃ` (`LocalField.exists_wild_tame_normal_subgroups`, from the wild
  inertia group of `L / K`);
* `A` has a filtration by `G_K`-submodules whose graded pieces are fixed by `N`: the invariants
  `A^N` are a `G_K`-submodule (`N` is normal), nonzero when `A ≠ 0`, as `N` acts through a
  `p`-group (`Rep.exists_ne_zero_mem_invariants`); so it suffices to treat `A` fixed by `N`
  (`LocalField.localEulerPoincare_of_nsmul_eq_zero_of_pow_mem`);
* for `A` fixed by `N`, `φ(A)^(pᵃ) = φ_{K'}(A)` with `K'` the fixed field of `M`: the
  Euler–Poincaré characteristic of the coinduced module along the cyclic `p`-group `G_K/M` is
  `χ(A)^(pᵃ)` (`LocalField.tateEulerChar_coindQuot_eq_pow`, `A` being killed by `p`), it is
  `χ(G_{K'}, A)` by Shapiro's lemma (`LocalField.tateEulerChar_pow_eq_fixedField`), and
  `‖#A‖_{K'} = ‖#A‖_K^[K' : K]` (`LocalField.moduleNorm_eq_pow_finrank`). Over `K'` the module is
  fixed by the image of `N`, of index `[M : N]` prime to `p`: this is the coprime case
  (`LocalField.localEulerPoincare_of_nsmul_eq_zero_of_relIndex_coprime`).

## Main statements

* `LocalField.localEulerPoincare_of_coprime`: `χ(G_K, A) = ‖#A‖_K` for `A` killed by `p`, on
  which `G_K` acts through a finite quotient of order prime to `p` (open: the frontier).
* `LocalField.localEulerPoincare_of_nsmul_eq_zero`: `χ(G_K, A) = ‖#A‖_K` for `A` killed by `p`.
* `LocalField.localEulerPoincare_of_natCard_eq_pow`: `χ(G_K, A) = ‖#A‖_K` when `#A` is a power of
  the residue characteristic `p` and nonzero in `K` (the wild case).
* `LocalField.localEulerPoincare`: `χ(G_K, A) = ‖#A‖_K` for every finite discrete `A` of order
  nonzero in `K`.
* `LocalField.moduleNorm_eq_pow_finrank`: `‖#A‖_{K'} = ‖#A‖_K^[K' : K]` for a finite extension
  `K'` of `K`.
* `LocalField.tateEulerChar_pow_eq_fixedField`: `χ(G_K, A)^(ℓᵃ) = χ(G_{K'}, A)` for `K'` the fixed
  field of an open normal subgroup with cyclic quotient of order `ℓᵃ` and `A` killed by `ℓ`.

## Implementation notes

The open input `LocalField.localEulerPoincare_of_coprime` is the step of Serre's proof
(*Galois Cohomology* II.5.7) after the reduction to finite quotients of order prime to `p`. For
`L` the fixed field of the subgroup, `μ_p ⊆ L` and `G = Gal(L/K)` of order prime to `p`, it amounts
to `H^i(G_K, A) = (H^i(G_L, 𝔽_p) ⊗ A)^G` and to the class of `Lˣ/Lˣᵖ` in the Grothendieck group
of `𝔽_p[G]`-modules, `[𝔽_p] + [μ_p] + [K : ℚ_p] [𝔽_p[G]]` (the logarithm and the normal basis
theorem). Neither the conjugation action of `G` on the cohomology of `G_L` nor that structure
theorem is available here; see the blueprint node `thm:local-euler-poincare-wild-coprime`.

This file formalises the nodes `thm:local-euler-poincare-wild-coprime`,
`thm:local-euler-poincare-wild` and `thm:local-euler-poincare` of blueprint chapter
`chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §3
* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.7
* J. S. Milne, *Arithmetic Duality Theorems*, Chapter I, Theorem 2.8

## Tags

Euler–Poincaré characteristic, Galois cohomology, local field, wild ramification
-/

@[expose] public section

open CategoryTheory ValuativeRel

/-- The invariants of a normal subgroup `N` in a representation are stable under the whole group:
for `n ∈ N` and `g`, `n g b = g (g⁻¹ n g) b = g b`. -/
-- blueprint: thm:local-euler-poincare-wild
theorem Rep.invariants_comp_subtype_le_comap {k : Type*} [CommRing k] {G : Type*} [Group G]
    (B : Rep k G) (N : Subgroup G) [N.Normal] (g : G) :
    Representation.invariants (B.ρ.comp N.subtype) ≤
      (Representation.invariants (B.ρ.comp N.subtype)).comap (B.ρ g) := by
  intro b hb
  rw [Submodule.mem_comap, Representation.mem_invariants]
  intro h
  have hh : g⁻¹ * (h : G) * g ∈ N := by
    simpa using (inferInstance : N.Normal).conj_mem (h : G) h.property g⁻¹
  have := (Representation.mem_invariants _ _).1 hb ⟨_, hh⟩
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply] at this ⊢
  calc B.ρ h (B.ρ g b) = B.ρ g (B.ρ (g⁻¹ * h * g) b) := by
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
        congr 2
        group
    _ = B.ρ g b := by rw [this]

/-- **A finite module of exponent `p` has nonzero invariants under a group acting through a
`p`-group**: if `B ≠ 0` is finite and killed by the prime `p`, and every element of `N` acts with
`p`-power order, then some `b ≠ 0` is fixed by `N`. The image of `N` in the automorphisms of `B` is
a `p`-group, so the number of its fixed points is `≡ #B ≡ 0 mod p`
(`IsPGroup.card_modEq_card_fixedPoints`), and `0` is one of them. -/
-- blueprint: thm:local-euler-poincare-wild
theorem Rep.exists_ne_zero_mem_invariants {G : Type*} [Group G] (B : Rep ℤ G) [Finite B]
    [Nontrivial B] {p : ℕ} (hp : p.Prime) (hpB : ∀ b : B, p • b = 0) (N : Subgroup G)
    (hN : ∀ g ∈ N, ∃ k : ℕ, ∀ b : B, B.ρ (g ^ p ^ k) b = b) :
    ∃ b ∈ Representation.invariants (B.ρ.comp N.subtype), b ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- the image `H` of `N` in the automorphisms of `B` is a `p`-group
  set H := (Representation.asGroupHom (B.ρ.comp N.subtype)).range
  have hH : IsPGroup p H := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := hN g g.property
    refine ⟨k, Subtype.ext (Units.ext (LinearMap.ext fun b => ?_))⟩
    simpa [Representation.asGroupHom_apply] using hk b
  have hcong := hH.card_modEq_card_fixedPoints B
  -- `p ∣ #B`, so `p` divides the number of fixed points
  obtain ⟨b₀, hb₀⟩ := exists_ne (0 : B)
  have hdvd : p ∣ Nat.card B := by
    have h1 : addOrderOf b₀ = p := by
      rcases (Nat.dvd_prime hp).1 (addOrderOf_dvd_of_nsmul_eq_zero (hpB b₀)) with h | h
      · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h) hb₀
      · exact h
    exact h1 ▸ addOrderOf_dvd_natCard b₀
  have hfix : p ∣ Nat.card (MulAction.fixedPoints H B) :=
    Nat.modEq_zero_iff_dvd.1 (hcong.symm.trans (Nat.modEq_zero_iff_dvd.2 hdvd))
  have h0 : (0 : B) ∈ MulAction.fixedPoints H B := fun h => smul_zero _
  have hpos : 0 < Nat.card (MulAction.fixedPoints H B) := Nat.card_pos_iff.2
    ⟨⟨⟨0, h0⟩⟩, inferInstance⟩
  have hlt : 1 < Nat.card (MulAction.fixedPoints H B) :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hfix)
  have : Nontrivial (MulAction.fixedPoints H B) := Finite.one_lt_card_iff_nontrivial.1 hlt
  obtain ⟨⟨b, hb⟩, hb0⟩ := exists_ne (⟨0, h0⟩ : MulAction.fixedPoints H B)
  refine ⟨b, (Representation.mem_invariants _ _).2 fun g => ?_, fun h => hb0 (Subtype.ext h)⟩
  have := hb ⟨_, g, rfl⟩
  simpa [Subgroup.smul_def, Units.smul_def, Representation.asGroupHom_apply] using this

namespace LocalField

open ContinuousCohomology IntermediateField SeparableClosure

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ### The module norm in a finite extension -/

/-- **The module norm in a finite extension**: for `K'` a finite extension of `K`,
`‖#A‖_{K'} = ‖#A‖_K^[K' : K]`, as `#𝓀[K'] = #𝓀[K]^f` and `v_{K'} = e v_K` on `K`, with
`e f = [K' : K]`. -/
-- blueprint: thm:local-euler-poincare-wild
theorem moduleNorm_eq_pow_finrank (K' : Type) [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] [Algebra K K'] [ValuativeExtension K K']
    [FiniteDimensional K K'] (A : Type*) :
    moduleNorm K' A = moduleNorm K A ^ Module.finrank K K' := by
  by_cases h : (Nat.card A : K) = 0
  · have h' : (Nat.card A : K') = 0 := by rw [← map_natCast (algebraMap K K'), h, map_zero]
    rw [moduleNorm_eq_zero.2 h', moduleNorm_eq_zero.2 h, zero_pow Module.finrank_pos.ne']
  have h' : (Nat.card A : K') ≠ 0 := by
    rw [← map_natCast (algebraMap K K')]
    exact (map_ne_zero _).2 h
  have hu : Units.mk0 (Nat.card A : K') h' =
      Units.map (algebraMap K K' : K →* K') (Units.mk0 (Nat.card A : K) h) :=
    Units.ext (by
      rw [Units.val_mk0, Units.coe_map, Units.val_mk0, MonoidHom.coe_ofClass, map_natCast])
  rw [moduleNorm_eq_zpow K' h', moduleNorm_eq_zpow K h, hu, addVal_algebraMap,
    natCard_residueField_eq_pow_inertiaDeg K K', Nat.cast_pow, ← zpow_natCast, ← zpow_mul,
    ← zpow_natCast, ← zpow_mul, ← ramificationIdx_mul_inertiaDeg K K']
  congr 1
  push_cast
  ring

/-- The module norm of a type with one element is `1`. -/
-- blueprint: thm:local-euler-poincare-wild
theorem moduleNorm_of_natCard_eq_one {A : Type*} (hA : Nat.card A = 1) : moduleNorm K A = 1 := by
  have : NeZero (Nat.card A : 𝓀[K]) := ⟨by
    rw [hA, Nat.cast_one]
    exact one_ne_zero⟩
  exact moduleNorm_eq_one K A

/-! ### Passing to a cyclic `ℓ`-extension -/

/-- **The Euler–Poincaré characteristic along a cyclic `ℓ`-extension**: for `M ⊴ G_K` open with
`G_K ⧸ M` cyclic of order `ℓᵃ` (`ℓ` prime), with fixed field `K'`, and `A` finite, discrete,
killed by `ℓ` and of order nonzero in `K`, `χ(G_K, A)^(ℓᵃ) = χ(G_{K'}, A)`: both are the
Euler–Poincaré characteristic of the coinduced module `Coind_M^{G_K} A`
(`LocalField.tateEulerChar_coindQuot_eq_pow`, `LocalField.tateEulerChar_coindQuot`). -/
-- blueprint: thm:local-euler-poincare-wild
theorem tateEulerChar_pow_eq_fixedField (M : Subgroup G_K) [M.Normal] (hM : IsOpen (M : Set G_K))
    (hcyc : IsCyclic (G_K ⧸ M)) {ℓ a : ℕ} (hℓ : ℓ.Prime) (hMa : M.index = ℓ ^ a) (A : Rep ℤ G_K)
    [Finite A] (hA : IsDiscrete A) (hℓA : ∀ x : A, ℓ • x = 0) [NeZero (Nat.card A : K)] :
    tateEulerChar K A ^ (ℓ ^ a) = tateEulerChar (IntermediateType (fixedField M))
      (Rep.res (absGalContinuousMulEquiv M (M.isClosed_of_isOpen hM)).toMulEquiv.toMonoidHom
        (Rep.res M.subtype A)) := by
  have : Finite (G_K ⧸ M) := M.quotient_finite_of_isOpen hM
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G_K ⧸ M)
  have hσ' (x : G_K ⧸ M) : ∃ i : ℕ, σ ^ i = x :=
    Submonoid.mem_powers_iff _ _ |>.1
      ((isOfFinOrder_of_finite σ).mem_powers_iff_mem_zpowers.2 (hσ x))
  rw [← tateEulerChar_coindQuot_eq_pow K M hM σ hσ' hℓ (by rw [← hMa, Subgroup.index]) A hA hℓA,
    tateEulerChar_coindQuot K M hM A hA]

/-! ### The coprime case -/

/-- **The local Euler–Poincaré characteristic for a module of exponent `p` on which `G_K` acts
through a finite quotient of order prime to `p`**, `p` the residue characteristic: for `A`
finite, killed by `p`, of order nonzero in `K` (so `K` has characteristic `0` unless `A = 0`),
fixed by an open normal subgroup `U` of index prime to `p`, `χ(G_K, A) = ‖#A‖_K`. This is the
case of Serre's proof (*Galois Cohomology* II.5.7) after the reduction to quotients of order prime
to `p`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem localEulerPoincare_of_coprime (A : Rep ℤ G_K) [Finite A] [NeZero (Nat.card A : K)]
    (hpA : ∀ a : A, ringChar 𝓀[K] • a = 0) (U : Subgroup G_K) [U.Normal]
    (hU : IsOpen (U : Set G_K)) (hUA : ∀ g ∈ U, ∀ a : A, A.ρ g a = a)
    (hUp : U.index.Coprime (ringChar 𝓀[K])) : tateEulerChar K A = moduleNorm K A :=
  sorry

/-- **The local Euler–Poincaré characteristic for a module of exponent `p` fixed by `N`**, where
`N ≤ M` are open normal subgroups of `G_K` with `[M : N]` prime to `p` and `G_K ⧸ M` cyclic of
order `pᵃ`: `χ(G_K, B) = ‖#B‖_K`. With `K'` the fixed field of `M`,
`χ(G_K, B)^(pᵃ) = χ(G_{K'}, B)` (`LocalField.tateEulerChar_pow_eq_fixedField`) and
`‖#B‖_K^(pᵃ) = ‖#B‖_{K'}` (`LocalField.moduleNorm_eq_pow_finrank`); over `K'` the module is fixed
by the image of `N`, of index `[M : N]` prime to `p`, so the coprime case
(`LocalField.localEulerPoincare_of_coprime`) applies; both sides are positive. -/
-- blueprint: thm:local-euler-poincare-wild
theorem localEulerPoincare_of_nsmul_eq_zero_of_relIndex_coprime (N M : Subgroup G_K) [N.Normal]
    [M.Normal] (hN : IsOpen (N : Set G_K)) (hM : IsOpen (M : Set G_K))
    (hcop : (N.relIndex M).Coprime (ringChar 𝓀[K])) (hcyc : IsCyclic (G_K ⧸ M)) {a : ℕ}
    (hMa : M.index = ringChar 𝓀[K] ^ a) (B : Rep ℤ G_K) [Finite B] (hB : IsDiscrete B)
    [NeZero (Nat.card B : K)] (hpB : ∀ b : B, ringChar 𝓀[K] • b = 0)
    (hNB : ∀ g ∈ N, ∀ b : B, B.ρ g b = b) : tateEulerChar K B = moduleNorm K B := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  have hMc := M.isClosed_of_isOpen hM
  set K' := IntermediateType (fixedField M)
  have : FiniteDimensional K (fixedField M) := finiteDimensional_fixedField K ⟨M, hM⟩
  let := valuativeRelOfFinite K K'
  let := ValuativeRel.topologicalSpace K'
  have := isNonarchimedeanLocalField_of_finite K K'
  have := valuativeExtension_valuativeRelOfFinite K K'
  set φ := absGalContinuousMulEquiv M hMc
  set B' := Rep.res φ.toMulEquiv.toMonoidHom (Rep.res M.subtype B)
  have : Finite B' := inferInstanceAs (Finite B)
  have : NeZero (Nat.card B' : K') := ⟨by
    rw [← map_natCast (algebraMap K K')]
    exact (map_ne_zero _).2 (NeZero.ne (Nat.card B : K))⟩
  have hfin : Module.finrank K K' = ringChar 𝓀[K] ^ a := by
    rw [← hMa]
    have h := IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (SeparableClosure K)
      (fixedField M)
    rw [InfiniteGalois.fixingSubgroup_fixedField ⟨M, hMc⟩] at h
    exact h
  -- over `K'`, the module is in the coprime case
  have hK' : tateEulerChar K' B' = moduleNorm K' B' := by
    refine localEulerPoincare_of_coprime K' B' (fun b => ?_)
      ((N.subgroupOf M).comap φ.toMulEquiv.toMonoidHom) ?_ (fun g hg b => ?_) ?_
    · rw [ringChar_residueField_eq K K']
      exact hpB b
    · rw [Subgroup.coe_comap, Subgroup.coe_subgroupOf]
      exact (hN.preimage continuous_subtypeVal).preimage φ.continuous
    · exact hNB _ hg b
    · rw [Subgroup.index_comap_of_surjective _ φ.surjective, ← Subgroup.relIndex,
        ringChar_residueField_eq K K']
      exact hcop
  have h1 := tateEulerChar_pow_eq_fixedField K M hM hcyc hp hMa B hB hpB
  have h2 : moduleNorm K' B' = moduleNorm K B ^ (ringChar 𝓀[K] ^ a) := by
    rw [moduleNorm_eq_pow_finrank K K', hfin]
  rw [← h1, h2] at hK'
  refine (pow_left_inj₀ (tateEulerChar_pos K B hB).le ?_ (pow_ne_zero _ hp.ne_zero)).1 hK'
  rw [moduleNorm_eq_zpow K (NeZero.ne _)]
  exact zpow_nonneg (Nat.cast_nonneg _) _

/-! ### Modules of exponent `p` -/

/-- **The local Euler–Poincaré characteristic for a module of exponent `p` fixed by `U`**, where
`U ≤ N ≤ M` are subgroups of `G_K`, `U` open, `N` and `M` normal, every element of `N` having a
`p`-power in `U`, `[M : N]` prime to `p` and `G_K ⧸ M` cyclic of order `pᵃ`:
`χ(G_K, B) = ‖#B‖_K`. By induction on `#B`: the invariants `B^N` are a nonzero submodule
(`Rep.exists_ne_zero_mem_invariants`, `N` acting through a `p`-group), stable under `G_K`
(`Rep.invariants_comp_subtype_le_comap`); on `B^N` the formula holds
(`LocalField.localEulerPoincare_of_nsmul_eq_zero_of_relIndex_coprime`), on `B/B^N` by induction,
and both sides are multiplicative (`LocalField.tateEulerChar_mul`, `LocalField.moduleNorm_mul`). -/
-- blueprint: thm:local-euler-poincare-wild
theorem localEulerPoincare_of_nsmul_eq_zero_of_pow_mem (U N M : Subgroup G_K) [N.Normal]
    [M.Normal] (hU : IsOpen (U : Set G_K)) (hUN : U ≤ N) (hNM : N ≤ M)
    (hpow : ∀ g ∈ N, ∃ k : ℕ, g ^ ringChar 𝓀[K] ^ k ∈ U)
    (hcop : (N.relIndex M).Coprime (ringChar 𝓀[K])) (hcyc : IsCyclic (G_K ⧸ M)) {a : ℕ}
    (hMa : M.index = ringChar 𝓀[K] ^ a) (B : Rep ℤ G_K) [Finite B] (hB : IsDiscrete B)
    [NeZero (Nat.card B : K)] (hpB : ∀ b : B, ringChar 𝓀[K] • b = 0)
    (hUB : ∀ g ∈ U, ∀ b : B, B.ρ g b = b) : tateEulerChar K B = moduleNorm K B := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  have hN : IsOpen (N : Set G_K) := Subgroup.isOpen_mono hUN hU
  have hM : IsOpen (M : Set G_K) := Subgroup.isOpen_mono hNM hN
  suffices key : ∀ n (B : Rep ℤ G_K) [Finite B], IsDiscrete B → (Nat.card B : K) ≠ 0 →
      (∀ b : B, ringChar 𝓀[K] • b = 0) → (∀ g ∈ U, ∀ b : B, B.ρ g b = b) → Nat.card B = n →
      tateEulerChar K B = moduleNorm K B from key _ B hB (NeZero.ne _) hpB hUB rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ hB hB0 hpB hUB hn
    have : NeZero (Nat.card B : K) := ⟨hB0⟩
    by_cases hsub : Subsingleton B
    · rw [tateEulerChar_of_subsingleton, moduleNorm_of_natCard_eq_one K Nat.card_unique]
    have : Nontrivial B := not_subsingleton_iff_nontrivial.1 hsub
    -- `0 → B^N → B → B / B^N → 0`
    set W := Representation.invariants (B.ρ.comp N.subtype)
    have hle (g : G_K) : W ≤ W.comap (B.ρ g) := Rep.invariants_comp_subtype_le_comap B N g
    have hS := TateCohomology.subrep_quotient_shortExact B W hle
    have : Finite (Rep.quotient B W hle) := Finite.of_surjective W.mkQ W.mkQ_surjective
    rw [tateEulerChar_mul K _ hS hB, moduleNorm_mul K _ hS]
    -- `N` fixes `B^N`
    have hW : tateEulerChar K (Rep.subrepresentation B W hle) =
        moduleNorm K (Rep.subrepresentation B W hle) := by
      have : NeZero (Nat.card (Rep.subrepresentation B W hle) : K) :=
        ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne (Nat.card B : K)) fun w =>
          Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact card_nsmul_eq_zero')⟩
      exact localEulerPoincare_of_nsmul_eq_zero_of_relIndex_coprime K N M hN hM hcop hcyc hMa _
        (isDiscrete_subrepresentation W hle hB)
        (fun w => Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact hpB w.val))
        (fun g hg w => Subtype.ext ((Representation.mem_invariants _ _).1 w.property ⟨g, hg⟩))
    -- `B / B^N` is smaller, as `B^N ≠ 0`
    have hQ : tateEulerChar K (Rep.quotient B W hle) = moduleNorm K (Rep.quotient B W hle) := by
      obtain ⟨b, hbW, hb0⟩ := Rep.exists_ne_zero_mem_invariants B hp hpB N fun g hg => by
        obtain ⟨k, hk⟩ := hpow g hg
        exact ⟨k, hUB _ hk⟩
      have hcard := Rep.natCard_X₂_eq_mul_of_shortExact hS
      have h1 : 1 < Nat.card (Rep.subrepresentation B W hle) := by
        have : Nontrivial W := ⟨⟨⟨b, hbW⟩, 0, fun h => hb0 (congrArg Subtype.val h)⟩⟩
        exact Finite.one_lt_card_iff_nontrivial.2 this
      have hlt : Nat.card (Rep.quotient B W hle) < n := by
        rw [← hn]
        exact lt_of_lt_of_le (lt_mul_left Nat.card_pos h1) (le_of_eq hcard.symm)
      refine ih _ hlt _ (isDiscrete_quotient W hle hB)
        (natCast_natCard_ne_zero_of_nsmul_eq_zero hB0 fun q => ?_) (fun q => ?_)
        (fun g hg q => ?_) rfl
      · obtain ⟨b, rfl⟩ := W.mkQ_surjective q
        rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
      · obtain ⟨b, rfl⟩ := W.mkQ_surjective q
        rw [← map_nsmul, hpB, map_zero]
      · obtain ⟨b, rfl⟩ := W.mkQ_surjective q
        exact congrArg W.mkQ (hUB g hg b)
    rw [hW, hQ]

/-- **The local Euler–Poincaré characteristic for a module of exponent `p`**, `p` the residue
characteristic: for `A` finite, discrete, killed by `p` and of order nonzero in `K`,
`χ(G_K, A) = ‖#A‖_K`. An open normal subgroup `U` fixes `A`
(`ContinuousCohomology.exists_openNormal_fixed`); the structure of the finite quotients of `G_K`
(`LocalField.exists_wild_tame_normal_subgroups`) gives `U ≤ N ≤ M` as in
`LocalField.localEulerPoincare_of_nsmul_eq_zero_of_pow_mem`. -/
-- blueprint: thm:local-euler-poincare-wild
theorem localEulerPoincare_of_nsmul_eq_zero (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A)
    [NeZero (Nat.card A : K)] (hpA : ∀ a : A, ringChar 𝓀[K] • a = 0) :
    tateEulerChar K A = moduleNorm K A := by
  obtain ⟨U, hU⟩ := exists_openNormal_fixed A hA
  obtain ⟨N, M, _, _, hUN, hNM, hpow, hcop, hcyc, a, ha⟩ :=
    exists_wild_tame_normal_subgroups K (U : Subgroup G_K) U.isOpen
  exact localEulerPoincare_of_nsmul_eq_zero_of_pow_mem K U N M U.isOpen hUN hNM hpow hcop hcyc ha
    A hA hpA fun g hg a => hU a ⟨g, hg⟩

/-! ### The wild case, and the formula -/

/-- **The local Euler–Poincaré characteristic, wild case**: for `A` a finite discrete
`G_K`-module whose order is a power of the residue characteristic `p` and nonzero in `K` (so `K`
has characteristic `0`, unless `A = 0`), `χ(G_K, A) = ‖#A‖_K`. For `A = ℤ/p` this is
`‖p‖_K = p^(-[K : ℚ_p])`.

By strong induction on `#A`: `0 → pA → A → A/pA → 0` has `A/pA` killed by `p`
(`LocalField.localEulerPoincare_of_nsmul_eq_zero`) and `pA` smaller, of `p`-power order
(Cauchy); both sides are multiplicative (`LocalField.tateEulerChar_mul`,
`LocalField.moduleNorm_mul`). -/
-- blueprint: thm:local-euler-poincare-wild
theorem localEulerPoincare_of_natCard_eq_pow (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) [NeZero (Nat.card A : K)] {n : ℕ}
    (hn : Nat.card A = ringChar 𝓀[K] ^ n) : tateEulerChar K A = moduleNorm K A := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  suffices key : ∀ N (A : Rep ℤ G_K) [Finite A], IsDiscrete A → (Nat.card A : K) ≠ 0 →
      (∃ n, Nat.card A = ringChar 𝓀[K] ^ n) → Nat.card A = N →
      tateEulerChar K A = moduleNorm K A from key _ A hA (NeZero.ne _) ⟨n, hn⟩ rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A _ hA hA0 ⟨n, hn⟩ hN
    have : NeZero (Nat.card A : K) := ⟨hA0⟩
    by_cases h1 : Nat.card A = 1
    · have : Subsingleton A := (Nat.card_eq_one_iff_unique.1 h1).1
      rw [tateEulerChar_of_subsingleton, moduleNorm_of_natCard_eq_one K h1]
    have hpA : ringChar 𝓀[K] ∣ Nat.card A := by
      rcases n with _ | n
      · exact absurd (by rw [hn, pow_zero]) h1
      · rw [hn, pow_succ]
        exact dvd_mul_left _ _
    -- `0 → pA → A → A/pA → 0`
    let W : Submodule ℤ A := LinearMap.range (ringChar 𝓀[K] • LinearMap.id)
    have hle : ∀ g, W ≤ W.comap (A.ρ g) := by
      rintro g _ ⟨a, rfl⟩
      exact ⟨A.ρ g a, by simp⟩
    have hS := TateCohomology.subrep_quotient_shortExact A W hle
    have : Finite (Rep.quotient A W hle) := Finite.of_surjective W.mkQ W.mkQ_surjective
    rw [tateEulerChar_mul K _ hS hA, moduleNorm_mul K _ hS]
    -- `A/pA` is killed by `p`
    have hQ : tateEulerChar K (Rep.quotient A W hle) = moduleNorm K (Rep.quotient A W hle) := by
      have : NeZero (Nat.card (Rep.quotient A W hle) : K) :=
        ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero hA0 fun q => by
          obtain ⟨a, rfl⟩ := W.mkQ_surjective q
          rw [← map_nsmul, card_nsmul_eq_zero', map_zero]⟩
      refine localEulerPoincare_of_nsmul_eq_zero K _ (isDiscrete_quotient W hle hA) fun b => ?_
      obtain ⟨a, rfl⟩ := W.mkQ_surjective b
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨a, by simp⟩
    -- `pA` is smaller: `p • ·` is not injective by Cauchy, hence not onto
    have hW : tateEulerChar K (Rep.subrepresentation A W hle) =
        moduleNorm K (Rep.subrepresentation A W hle) := by
      have : Fact (ringChar 𝓀[K]).Prime := ⟨hp⟩
      obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' (ringChar 𝓀[K]) hpA
      have hnotinj : ¬ Function.Injective (fun x : A => ringChar 𝓀[K] • x) := by
        intro hinj
        have ha0 : a = 0 := hinj (show ringChar 𝓀[K] • a = ringChar 𝓀[K] • 0 by
          rw [smul_zero, ← ha, addOrderOf_nsmul_eq_zero])
        rw [ha0, addOrderOf_zero] at ha
        exact hp.one_lt.ne ha
      obtain ⟨x, hx⟩ : ∃ x : A, x ∉ W := by
        by_contra! hall
        exact hnotinj (Finite.injective_iff_surjective.2 fun x => by
          obtain ⟨y, hy⟩ := hall x
          exact ⟨y, by simpa using hy⟩)
      have hWcard : ∃ m, Nat.card (Rep.subrepresentation A W hle) = ringChar 𝓀[K] ^ m := by
        have hdvd : Nat.card (Rep.subrepresentation A W hle) ∣ ringChar 𝓀[K] ^ n := by
          rw [← hn]
          exact AddSubgroup.card_addSubgroup_dvd_card W.toAddSubgroup
        obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 hdvd
        exact ⟨m, hm⟩
      refine ih _ (hN ▸ Finite.card_subtype_lt hx) _ (isDiscrete_subrepresentation W hle hA)
        (natCast_natCard_ne_zero_of_nsmul_eq_zero hA0 fun w => Subtype.ext ?_) hWcard rfl
      rw [Submodule.coe_smul_of_tower]
      exact card_nsmul_eq_zero'
    rw [hW, hQ]

/-- **Tate's local Euler–Poincaré characteristic formula** (Neukirch–Schmidt–Wingberg VII 7.3.1):
for `K` a nonarchimedean local field and `A` a finite discrete `G_K`-module whose order is nonzero
in `K`, `χ(G_K, A) = #Ĥ⁰(G_K, A) · #Ĥ²(G_K, A) / #Ĥ¹(G_K, A) = ‖#A‖_K`. Write `A` as the direct
sum of its `p`-primary part and its prime-to-`p` part, `p` the residue characteristic; both sides
are multiplicative (`LocalField.tateEulerChar_mul`, `LocalField.moduleNorm_mul`), the prime-to-`p`
part is the tame case (`LocalField.tateEulerChar_eq_one`, `LocalField.moduleNorm_eq_one`) and the
`p`-primary part the wild case (`LocalField.localEulerPoincare_of_natCard_eq_pow`). -/
-- blueprint: thm:local-euler-poincare
theorem localEulerPoincare (A : Rep ℤ G_K) [Finite A] (hA : ContinuousCohomology.IsDiscrete A)
    [NeZero (Nat.card A : K)] : tateEulerChar K A = moduleNorm K A := by
  -- `p` the residue characteristic, `#A = pᵉ · m` with `p ∤ m`
  have hp : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  set m := ordCompl[ringChar 𝓀[K]] (Nat.card A) with hm
  have hpm : ¬ ringChar 𝓀[K] ∣ m :=
    (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_ordCompl hp Nat.card_pos.ne')
  -- `W = mA` is the `p`-primary part of `A`, killed by `pᵉ`; `A / W` is killed by `m`
  let W : Submodule ℤ A := LinearMap.range (m • LinearMap.id)
  have hle : ∀ g, W ≤ W.comap (A.ρ g) := by
    rintro g _ ⟨a, rfl⟩
    exact ⟨A.ρ g a, by simp⟩
  have hS := TateCohomology.subrep_quotient_shortExact A W hle
  have : Finite (Rep.quotient A W hle) := Finite.of_surjective W.mkQ W.mkQ_surjective
  have hW : ∀ w : Rep.subrepresentation A W hle,
      ordProj[ringChar 𝓀[K]] (Nat.card A) • w = 0 := by
    rintro ⟨_, a, rfl⟩
    refine Subtype.ext ?_
    -- `-implicitDefEqProofs`: each rewrite enters the term as its lemma, not as a defeq cast
    simp -implicitDefEqProofs only [Submodule.coe_smul_of_tower, LinearMap.smul_apply,
      LinearMap.id_apply, ZeroMemClass.coe_zero]
    rw [smul_smul, hm, Nat.ordProj_mul_ordCompl_eq_self, card_nsmul_eq_zero']
  have hQ : ∀ b : Rep.quotient A W hle, m • b = 0 := by
    intro b
    obtain ⟨a, rfl⟩ := W.mkQ_surjective b
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨a, by simp⟩
  have : NeZero (Nat.card (Rep.subrepresentation A W hle) : K) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne (Nat.card A : K)) fun w =>
      Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact card_nsmul_eq_zero')⟩
  have : NeZero (Nat.card (Rep.quotient A W hle) : 𝓀[K]) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (by rwa [ne_eq, CharP.cast_eq_zero_iff 𝓀[K]
      (ringChar 𝓀[K])]) hQ⟩
  -- the order of `W` is a power of `p`: a prime dividing it is the order of an element killed
  -- by `pᵉ` (Cauchy)
  have hcard : Nat.card (Rep.subrepresentation A W hle) = ringChar 𝓀[K] ^
      (Nat.card (Rep.subrepresentation A W hle)).primeFactorsList.length := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hqW => ?_
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨w, hw⟩ := exists_prime_addOrderOf_dvd_card' q hqW
    have hdvd : q ∣ ringChar 𝓀[K] ^ (Nat.card A).factorization (ringChar 𝓀[K]) :=
      hw ▸ addOrderOf_dvd_of_nsmul_eq_zero (hW w)
    exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hdvd)
  -- both sides are multiplicative; the `p`-primary part is the wild case, the quotient the tame
  rw [tateEulerChar_mul K _ hS hA, moduleNorm_mul K _ hS,
    localEulerPoincare_of_natCard_eq_pow K _
      (ContinuousCohomology.isDiscrete_subrepresentation W hle hA) hcard,
    tateEulerChar_eq_one K _ (ContinuousCohomology.isDiscrete_quotient W hle hA),
    moduleNorm_eq_one K (Rep.quotient A W hle)]

end LocalField
