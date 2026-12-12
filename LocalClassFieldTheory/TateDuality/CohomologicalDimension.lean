/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Cyclotomic.H2Cyclotomic
public import LocalClassFieldTheory.TateDuality.NegativeDegrees
public import LocalClassFieldTheory.TateDuality.CorestrictionRestriction
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsion

/-!
# The cohomological dimension of a local field is at most two

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and `A` a
finite discrete `G_K`-module, the profinite Tate cohomology `Ĥⁱ(G_K, A)` vanishes for `i ≥ 3`:
`cd(G_K) ≤ 2`.

This file proves the top of the dimension shift, for `C_K = (Kˢᵉᵖ)ˣ` and for `μ_n`, and the
reduction of the general case to open subgroups of `G_K` and modules of prime order:

* `Ĥⁱ(G_K, C_K) = 0` for `i ≥ 3`. Local Tate–Nakayama duality (`LocalField.tateNakayamaDuality`
  at the module `ℤ`, with `Hom(ℤ, C_K) ≅ C_K`) identifies `Ĥⁱ(G_K, C_K)` with the Pontryagin dual
  of `Ĥ²⁻ⁱ(G_K, ℤ)`, and the negative-degree Tate cohomology of `G_K` with coefficients `ℤ`
  vanishes (`LocalField.isZero_tateProfinite_trivial_of_neg`).
* `Ĥⁱ(G_K, μ_n) = 0` for `i ≥ 3` and `n` nonzero in `K`. In the Tate long exact sequence of the
  Kummer sequence `0 → μ_n → C_K →ⁿ C_K → 0`, the piece
  `Ĥⁱ⁻¹(C_K) →ⁿ Ĥⁱ⁻¹(C_K) →ᵟ Ĥⁱ(μ_n) → Ĥⁱ(C_K)` has `Ĥⁱ(C_K) = 0` and `n` onto `Ĥⁱ⁻¹(C_K)`: for
  `i = 3` because `Br(K) ≃+ ℚ/ℤ` (`LocalField.brauerAddEquiv`) is divisible, for `i ≥ 4` because
  `Ĥⁱ⁻¹(C_K) = 0`.

## Main statements

* `LocalField.isZero_tateProfinite_unitsRep_of_three_le`: `Ĥⁱ(G_K, C_K) = 0` for `i ≥ 3`.
* `LocalField.surjective_nsmul_tateProfinite_unitsRep_two`: `Br(K)` is divisible.
* `LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le`: `Ĥⁱ(G_K, μ_n) = 0` for `i ≥ 3`
  and `n` nonzero in `K`.
* `ContinuousCohomology.isZero_tateProfinite_of_shortExact`: vanishing in a positive degree passes
  to extensions of discrete modules (the dévissage step).
* `ContinuousCohomology.isZero_tateProfinite_of_forall_prime`: vanishing in a positive degree for
  all finite discrete modules killed by a prime gives it for all finite discrete modules.
* `ContinuousCohomology.isZero_tateProfinite_of_isPGroup`: if `G` acts through an `ℓ`-group,
  vanishing in a positive degree for the modules of order `ℓ` with trivial action gives it for all
  finite discrete modules killed by `ℓ`.
* `ContinuousCohomology.isZero_tateProfinite_of_forall_isOpen`: the reduction of the modules killed
  by `ℓ` to open subgroups and the modules of order `ℓ` with trivial action.
* `AlgEquiv.apply_eq_self_of_pow_prime_pow_apply_eq_self`: an automorphism whose `ℓ^k`-th power
  fixes an `ℓ`-th root of unity fixes it.
* `LocalField.isZero_tateProfinite_trivial_of_isOpen`: `Ĥⁱ(H, B) = 0` for `H ≤ G_K` open fixing
  `μ_ℓ`, `B` of order `ℓ` with trivial action, and `i ≥ 3` (open: the residual of the node).
* `LocalField.isZero_tateProfinite_of_three_le_of_prime`: `Ĥⁱ(G_K, A) = 0` for `A` finite,
  discrete and killed by a prime, and `i ≥ 3`.
* `LocalField.isZero_tateProfinite_of_three_le`: `Ĥⁱ(G_K, A) = 0` for `A` finite and discrete and
  `i ≥ 3`.

## Implementation notes

`LocalField.isZero_tateProfinite_of_three_le` is proved from
`LocalField.isZero_tateProfinite_of_three_le_of_prime` by dévissage along short exact sequences of
finite modules (the long exact sequence of `ContinuousCohomology.tateProfinite`): strong induction
on `#A`, splitting off `A / ℓA` for a prime `ℓ ∣ #A`.

The prime-killed case is reduced to open subgroups: for `U ≤ G_K` open normal acting trivially on
`A` and on the `ℓ`-th roots of unity, and `H` the preimage of an `ℓ`-Sylow subgroup of `G_K/U`,
restriction to `H` is injective on `Ĥⁱ(G_K, A)` (corestriction after restriction is the index
`[G_K : H]`, prime to `ℓ`: `ContinuousCohomology.isZero_tateProfinite_of_isZero_res`), and over `H`
the module `A` is an iterated extension of modules of order `ℓ` with trivial action (`H` acts
through the `ℓ`-group `H/U`). What is left is the vanishing of `Ĥⁱ(H, ℤ/ℓ)` for such `H`, which
fixes `μ_ℓ`: `LocalField.isZero_tateProfinite_trivial_of_isOpen`, the open residual of the node
(task `pt-24-cd-two-prime`). It is the statement `cd(G_{K'}) ≤ 2` for the fixed field `K'` of `H`, a
finite extension of `K`: for `ℓ` nonzero in `K` it is the `μ_ℓ` top proved here
(`LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le`) over `K'`, transported along
`H ≅ G_{K'}`; for `ℓ = char K > 0` the `ℓ`-cohomological dimension is at most one
(Artin–Schreier).

The statement is over `Rep ℤ Gal(SeparableClosure K/K)` and CFT_clean's profinite Tate
cohomology `ContinuousCohomology.tateProfinite`, the stack of `SeparableClosure.unitsRep` and
`LocalField.brauerAddEquiv`.

This file formalises the Stage 2 node `thm:cd-two` of blueprint chapter `chap:poitou-tate`, with
its inputs `thm:units-high-degree-vanish`, `thm:brauer-divisible`,
`thm:roots-of-unity-high-degree-vanish`, `thm:tate-profinite-devissage`,
`thm:tate-profinite-devissage-pgroup`, `thm:cd-prime-open-reduction`,
`thm:pgroup-fixes-roots-of-unity`, `thm:cd-two-open` and `thm:cd-two-prime`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §1
* J.-P. Serre, *Galois Cohomology*, Chapter II, §2.2 and §5.3

## Tags

cohomological dimension, Galois cohomology, local field, Kummer sequence
-/

@[expose] public section

open CategoryTheory

universe u

namespace Rep

/-- **An `ℓ`-group has a nonzero fixed vector on a nonzero module killed by `ℓ`**: for `U ⊴ G`
with `G/U` an `ℓ`-group (`ℓ` prime) and `A` a nonzero finite `G`-module killed by `ℓ` on which `U`
acts trivially, some `b ≠ 0` in `A` is fixed by `G`. The number of fixed points of the `ℓ`-group
`G/U` on `A` is `≡ #A ≡ 0 mod ℓ` (`IsPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point`),
and `0` is one of them. -/
-- blueprint: thm:tate-profinite-devissage-pgroup
theorem exists_fixed_ne_zero_of_isPGroup {G : Type*} [Group G] {ℓ : ℕ}
    [Fact ℓ.Prime] (U : Subgroup G) [U.Normal] (hU : IsPGroup ℓ (G ⧸ U)) (A : Rep ℤ G) [Finite A]
    [Nontrivial A] (hℓA : ∀ a : A, ℓ • a = 0) (hUA : ∀ u ∈ U, ∀ a : A, A.ρ u a = a) :
    ∃ b : A, b ≠ 0 ∧ ∀ g : G, A.ρ g b = b := by
  let : MulAction (G ⧸ U) A := MulAction.compHom A (QuotientGroup.lift U A.ρ
    (le_iff_mem_imp_mem.2 fun u hu => MonoidHom.mem_ker.2 (LinearMap.ext fun a => hUA u hu a)))
  have hsmul : ∀ (g : G) (a : A), (QuotientGroup.mk g : G ⧸ U) • a = A.ρ g a := fun g a => by
    rw [MulAction.compHom_smul_def, QuotientGroup.lift_mk, Module.End.smul_def]
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hdvd : ℓ ∣ Nat.card A := addOrderOf_eq_prime (hℓA a) ha ▸ addOrderOf_dvd_natCard a
  have h0 : (0 : A) ∈ MulAction.fixedPoints (G ⧸ U) A := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hsmul, map_zero]
  obtain ⟨b, hb, hb0⟩ := hU.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hdvd h0
  exact ⟨b, hb0.symm, fun g => (hsmul g b).symm.trans (hb (QuotientGroup.mk g))⟩

end Rep

namespace AlgEquiv

/-- **An automorphism of `ℓ`-power order fixes the `ℓ`-th roots of unity**: for a field extension
`L / K`, `σ ∈ Aut(L/K)`, a prime `ℓ` and `ζ ∈ L` with `ζ^ℓ = 1`, if `σ^{ℓ^k}` fixes `ζ` then so
does `σ`. If `ζ ≠ 1` it is a primitive `ℓ`-th root, `σ ζ = ζ^c`, and `σ^{ℓ^k} ζ = ζ^{c^{ℓ^k}}`;
so `c^{ℓ^k} ≡ 1 mod ℓ`, while `c^{ℓ^k} ≡ c mod ℓ` (Fermat), hence `σ ζ = ζ^c = ζ`. -/
-- blueprint: thm:pgroup-fixes-roots-of-unity
theorem apply_eq_self_of_pow_prime_pow_apply_eq_self {K L : Type*} [Field K] [Field L]
    [Algebra K L] (σ : L ≃ₐ[K] L) {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) {ζ : L} (hζ : ζ ^ ℓ = 1)
    (hσ : (σ ^ ℓ ^ k) ζ = ζ) : σ ζ = ζ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rcases eq_or_ne ζ 1 with rfl | h1
  · exact map_one σ
  have hord : orderOf ζ = ℓ := orderOf_eq_prime hζ h1
  have hprim : IsPrimitiveRoot ζ ℓ := hord ▸ IsPrimitiveRoot.orderOf ζ
  obtain ⟨c, -, hc⟩ := hprim.eq_pow_of_pow_eq_one
    (show (σ ζ) ^ ℓ = 1 by rw [← map_pow, hζ, map_one])
  have hiter : ∀ m : ℕ, (σ ^ m) ζ = ζ ^ (c ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, pow_one, AlgEquiv.one_apply]
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, ← hc, ← pow_mul, pow_succ']
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨ℓ, hℓ.pos, hζ⟩
  rw [hiter] at hσ
  have h1' : c ^ ℓ ^ k ≡ 1 [MOD ℓ] := by
    have h := hfin.pow_eq_pow_iff_modEq.1 (hσ.trans (pow_one ζ).symm)
    rwa [hord] at h
  have hc1 : c ≡ 1 [MOD ℓ] := by
    rw [← ZMod.natCast_eq_natCast_iff] at h1' ⊢
    rwa [Nat.cast_pow, ZMod.pow_card_pow] at h1'
  rw [← hc]
  conv_rhs => rw [← pow_one ζ]
  rw [hfin.pow_eq_pow_iff_modEq, hord]
  exact hc1

end AlgEquiv

namespace ContinuousCohomology

section Discrete

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A subrepresentation of a discrete `G`-module is discrete: the stabiliser of `a ∈ W` is the
stabiliser of `a` in `A`. (This is the proof of CFT_clean's
`TateCohomology.isDiscrete_primeToPTorsionSubrep`, generalised from the prime-to-`p` torsion
subrepresentation to any subrepresentation.) -/
-- blueprint: thm:tate-profinite-devissage
theorem isDiscrete_subrepresentation {A : Rep ℤ G} (W : Submodule ℤ A)
    (le_comap : ∀ g, W ≤ W.comap (A.ρ g)) (hA : IsDiscrete A) :
    IsDiscrete (Rep.subrepresentation A W le_comap) := by
  intro a
  have hset : {g : G | (Rep.subrepresentation A W le_comap).ρ g a = a} =
      {g : G | A.ρ g a.val = a.val} := by
    ext g
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
    rfl
  rw [hset]
  exact hA a.val

variable [IsTopologicalGroup G]

/-- A quotient of a discrete `G`-module by a `G`-stable submodule is discrete: the stabiliser of
a coset `x + W` contains the left translates of the open stabiliser of `x` by its own elements.
(This is CFT_clean's `TateCohomology.isDiscrete_repQuotient`, whose module is not among the
dependencies built for this project.) -/
-- blueprint: thm:tate-profinite-devissage
theorem isDiscrete_quotient {A : Rep ℤ G} (W : Submodule ℤ A)
    (le_comap : ∀ g, W ≤ W.comap (A.ρ g)) (hA : IsDiscrete A) :
    IsDiscrete (Rep.quotient A W le_comap) := by
  have hrho : ∀ (g : G) (y : A),
      (Rep.quotient A W le_comap).ρ g (W.mkQ y) = W.mkQ (A.ρ g y) := fun _ _ => rfl
  intro a
  obtain ⟨x, rfl⟩ := W.mkQ_surjective a
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hsub : (fun g => s * g) '' {h : G | A.ρ h x = x} ⊆
      {g : G | (Rep.quotient A W le_comap).ρ g (W.mkQ x) = W.mkQ x} := by
    rintro _ ⟨h, hh, rfl⟩
    simp only [Set.mem_ofPred_eq] at hh ⊢
    rw [hrho, map_mul, mul_apply_eq_comp, hh, ← hrho]
    simpa only [Set.mem_ofPred_eq] using hs
  refine Filter.mem_of_superset ?_ hsub
  refine IsOpen.mem_nhds ?_ ⟨1, by simp, by simp⟩
  exact (Homeomorph.mulLeft s).isOpen_image.2 (hA x)

end Discrete

section Devissage

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Dévissage in positive degrees**: for a short exact sequence `0 → A' → A → A'' → 0` of
discrete `G`-modules and `n ≥ 1`, if `Ĥⁿ(G, A')` and `Ĥⁿ(G, A'')` vanish then so does `Ĥⁿ(G, A)`
(middle exactness of the Tate long exact sequence,
`ContinuousCohomology.tateProfiniteLES_exact₂_pos_general`). -/
-- blueprint: thm:tate-profinite-devissage
theorem isZero_tateProfinite_of_shortExact (S : CategoryTheory.ShortComplex (Rep k G))
    (hS : S.ShortExact) (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    {n : ℤ} (hn : 1 ≤ n) (h₁ : Limits.IsZero (tateProfinite S.X₁ n))
    (h₃ : Limits.IsZero (tateProfinite S.X₃ n)) : Limits.IsZero (tateProfinite S.X₂ n) :=
  (tateProfiniteLES_exact₂_pos_general S hS hd₁ hd₂ hd₃ n hn).isZero_X₂ (h₁.eq_of_src _ _)
    (h₃.eq_of_tgt _ _)

end Devissage

section Prime

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Dévissage to modules killed by a prime**: if, in a degree `n ≥ 1`, `Ĥⁿ(G, B)` vanishes for
every finite discrete `G`-module `B` killed by a prime, then `Ĥⁿ(G, A)` vanishes for every finite
discrete `G`-module `A`. By strong induction on `#A`: for a prime `ℓ` dividing `#A`, the
submodule `ℓA` is proper (by Cauchy's theorem `ℓ • ·` is not injective, hence not onto), and
`0 → ℓA → A → A/ℓA → 0` has `A/ℓA` killed by `ℓ`
(`ContinuousCohomology.isZero_tateProfinite_of_shortExact`). -/
-- blueprint: thm:tate-profinite-devissage
theorem isZero_tateProfinite_of_forall_prime {n : ℤ} (hn : 1 ≤ n)
    (h : ∀ (B : Rep ℤ G) [Finite B], IsDiscrete B → ∀ ℓ : ℕ, ℓ.Prime → (∀ b : B, ℓ • b = 0) →
      Limits.IsZero (tateProfinite B n))
    (A : Rep ℤ G) [Finite A] (hA : IsDiscrete A) : Limits.IsZero (tateProfinite A n) := by
  suffices key : ∀ N (A : Rep ℤ G) [Finite A], IsDiscrete A → Nat.card A = N →
      Limits.IsZero (tateProfinite A n) from key _ A hA rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A _ hA hN
    by_cases h1 : Nat.card A = 1
    · have : Subsingleton A := (Nat.card_eq_one_iff_unique.1 h1).1
      exact h A hA 2 Nat.prime_two fun b => Subsingleton.elim _ _
    obtain ⟨ℓ, hℓ, hℓA⟩ := Nat.exists_prime_and_dvd h1
    let W : Submodule ℤ A := LinearMap.range (ℓ • LinearMap.id)
    have hle : ∀ g, W ≤ W.comap (A.ρ g) := by
      rintro g _ ⟨a, rfl⟩
      exact ⟨A.ρ g a, by simp⟩
    have hW : Finite (Rep.subrepresentation A W hle) := inferInstanceAs (Finite W)
    have hQ : Finite (Rep.quotient A W hle) := Finite.of_surjective W.mkQ W.mkQ_surjective
    refine isZero_tateProfinite_of_shortExact _
      (TateCohomology.subrep_quotient_shortExact A W hle) (isDiscrete_subrepresentation W hle hA)
      hA (isDiscrete_quotient W hle hA) hn ?_ ?_
    · -- `ℓA` is a proper submodule: `ℓ • ·` is not injective by Cauchy, hence not onto
      have : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' ℓ hℓA
      have hnotinj : ¬ Function.Injective (fun x : A => ℓ • x) := by
        intro hinj
        have ha0 : a = 0 := hinj (show ℓ • a = ℓ • 0 by
          rw [smul_zero, ← ha, addOrderOf_nsmul_eq_zero])
        rw [ha0, addOrderOf_zero] at ha
        exact hℓ.one_lt.ne ha
      obtain ⟨x, hx⟩ : ∃ x : A, x ∉ W := by
        by_contra! hall
        exact hnotinj (Finite.injective_iff_surjective.2 fun x => by
          obtain ⟨y, hy⟩ := hall x
          exact ⟨y, by simpa using hy⟩)
      exact ih _ (hN ▸ Finite.card_subtype_lt hx) _ (isDiscrete_subrepresentation W hle hA) rfl
    · refine h _ (isDiscrete_quotient W hle hA) ℓ hℓ fun b => ?_
      obtain ⟨a, rfl⟩ := W.mkQ_surjective b
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨a, by simp⟩

end Prime

section PGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- The profinite Tate cohomology of the zero module vanishes in every degree: `𝟙 = 0` on a
subsingleton module, and `Ĥⁱ(G, ·)` sends the zero morphism to zero. -/
-- blueprint: thm:tate-profinite-devissage-pgroup
theorem isZero_tateProfinite_of_subsingleton (A : Rep ℤ G) [Subsingleton A] (n : ℤ) :
    Limits.IsZero (tateProfinite A n) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← tateProfiniteMap_id, ← tateProfiniteMap_zero_all A A n]
  congr 1
  ext a
  exact Subsingleton.elim _ _

/-- **Dévissage over an `ℓ`-group quotient**: let `U ⊴ G` be a normal subgroup such that `G/U` is
an `ℓ`-group (`ℓ` prime) and `n ≥ 1`. If `Ĥⁿ(G, B)` vanishes for every `G`-module `B` of order `ℓ`
with trivial action, then `Ĥⁿ(G, A)` vanishes for every finite discrete `G`-module `A` killed by
`ℓ` on which `U` acts trivially. By strong induction on `#A`: a nonzero such `A` has a nonzero
`G`-fixed vector `b` (`Rep.exists_fixed_ne_zero_of_isPGroup`), the subgroup
`ℤ b` has order `ℓ` and trivial action, and `A / ℤ b` is again such a module, smaller
(`ContinuousCohomology.isZero_tateProfinite_of_shortExact`). -/
-- blueprint: thm:tate-profinite-devissage-pgroup
theorem isZero_tateProfinite_of_isPGroup {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (U : Subgroup G) [U.Normal]
    (hU : IsPGroup ℓ (G ⧸ U)) {n : ℤ} (hn : 1 ≤ n)
    (h : ∀ B : Rep ℤ G, (∀ (g : G) (b : B), B.ρ g b = b) → Nat.card B = ℓ →
      Limits.IsZero (tateProfinite B n))
    (A : Rep ℤ G) [Finite A] (hA : IsDiscrete A) (hℓA : ∀ a : A, ℓ • a = 0)
    (hUA : ∀ u ∈ U, ∀ a : A, A.ρ u a = a) : Limits.IsZero (tateProfinite A n) := by
  suffices key : ∀ N (A : Rep ℤ G) [Finite A], IsDiscrete A → (∀ a : A, ℓ • a = 0) →
      (∀ u ∈ U, ∀ a : A, A.ρ u a = a) → Nat.card A = N → Limits.IsZero (tateProfinite A n) from
    key _ A hA hℓA hUA rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A _ hA hℓA hUA hN
    rcases subsingleton_or_nontrivial A with hsub | hnt
    · exact isZero_tateProfinite_of_subsingleton A n
    obtain ⟨b, hb0, hb⟩ := Rep.exists_fixed_ne_zero_of_isPGroup U hU A hℓA hUA
    let W : Submodule ℤ A := Submodule.span ℤ {b}
    have hWmem : ∀ x : A, x ∈ W ↔ x ∈ AddSubgroup.zmultiples b := fun x => by
      rw [Submodule.mem_span_singleton, AddSubgroup.mem_zmultiples_iff]
      refine exists_congr fun m => ?_
      rw [← Int.cast_smul_eq_zsmul ℤ m b, Int.cast_id]
    have hcardW : Nat.card W = ℓ := by
      rw [← addOrderOf_eq_prime (hℓA b) hb0, ← Nat.card_zmultiples]
      exact Nat.card_congr (Equiv.subtypeEquivRight hWmem)
    have hWb : ∀ w ∈ W, ∀ g : G, A.ρ g w = w := by
      intro w hw g
      obtain ⟨m, rfl⟩ := (hWmem w).1 hw
      rw [map_zsmul, hb]
    have hle : ∀ g, W ≤ W.comap (A.ρ g) := fun g w hw => by
      rw [Submodule.mem_comap, hWb w hw g]
      exact hw
    have hQ : Finite (Rep.quotient A W hle) := Finite.of_surjective W.mkQ W.mkQ_surjective
    refine isZero_tateProfinite_of_shortExact _
      (TateCohomology.subrep_quotient_shortExact A W hle) (isDiscrete_subrepresentation W hle hA)
      hA (isDiscrete_quotient W hle hA) hn ?_ ?_
    · exact h _ (fun g w => Subtype.ext (hWb w.val w.property g)) hcardW
    · have hcard : Nat.card (Rep.quotient A W hle) < N := by
        have hpos : 0 < Nat.card (A ⧸ W) := Nat.card_pos
        have hmul := W.card_eq_card_quotient_mul_card
        rw [hcardW, hN] at hmul
        rw [hmul]
        exact lt_mul_left hpos hℓ.out.one_lt
      refine ih _ hcard _ (isDiscrete_quotient W hle hA) (fun x => ?_) (fun u hu x => ?_) rfl
      · obtain ⟨a, rfl⟩ := W.mkQ_surjective x
        rw [← map_nsmul, hℓA, map_zero]
      · obtain ⟨a, rfl⟩ := W.mkQ_surjective x
        exact congrArg W.mkQ (hUA u hu a)

/-- **Reduction to open subgroups and modules of prime order**: let `ℓ` be a prime, `n ≥ 1` and
`U₀ ≤ G` an open subgroup. Suppose that for every open subgroup `H ≤ G` each of whose elements has
an `ℓ`-power-th power in `U₀`, `Ĥⁿ(H, B)` vanishes for every `H`-module `B` of order `ℓ` with
trivial action. Then `Ĥⁿ(G, A) = 0` for every finite discrete `G`-module `A` killed by `ℓ`.

Take `U ≤ U₀` open normal acting trivially on `A`, and `H` the preimage of an `ℓ`-Sylow subgroup
of `G/U`. Then `[G : H]` is prime to `ℓ`, so `Ĥⁿ(G, A) = 0` once `Ĥⁿ(H, A) = 0`
(`ContinuousCohomology.isZero_tateProfinite_of_isZero_res`), and `H` acts on `A` through the
`ℓ`-group `H/U` (`ContinuousCohomology.isZero_tateProfinite_of_isPGroup`). -/
-- blueprint: thm:cd-prime-open-reduction
theorem isZero_tateProfinite_of_forall_isOpen {ℓ : ℕ} (hℓ : ℓ.Prime) {n : ℤ} (hn : 1 ≤ n)
    (U₀ : Subgroup G) (hU₀ : IsOpen (U₀ : Set G))
    (h : ∀ (H : Subgroup G) [CompactSpace H], IsOpen (H : Set G) →
      (∀ g ∈ H, ∃ k : ℕ, g ^ ℓ ^ k ∈ U₀) → ∀ B : Rep ℤ H, (∀ (g : H) (b : B), B.ρ g b = b) →
        Nat.card B = ℓ → Limits.IsZero (tateProfinite B n))
    (A : Rep ℤ G) [Finite A] (hA : IsDiscrete A) (hℓA : ∀ a : A, ℓ • a = 0) :
    Limits.IsZero (tateProfinite A n) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  -- an open normal subgroup `U ≤ U₀` acting trivially on `A`
  obtain ⟨U₁, hU₁⟩ := exists_openNormal_fixed A hA
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU₀.inter U₁.isOpen) ⟨U₀.one_mem, U₁.one_mem⟩
  have hUU₀ : (U : Subgroup G) ≤ U₀ := fun g hg => (hU hg).1
  have hUA : ∀ g ∈ (U : Subgroup G), ∀ a : A, A.ρ g a = a := fun g hg a =>
    hU₁ a ⟨g, (hU hg).2⟩
  -- the preimage `H` of an `ℓ`-Sylow subgroup of `G/U`
  have : Finite (G ⧸ (U : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let P : Sylow ℓ (G ⧸ (U : Subgroup G)) := default
  let H : Subgroup G := (P : Subgroup (G ⧸ (U : Subgroup G))).comap (QuotientGroup.mk' _)
  have hUH : (U : Subgroup G) ≤ H := fun g hg => by
    simp only [H, Subgroup.mem_comap, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff g).2 hg, one_mem]
  have hHo : IsOpen (H : Set G) := Subgroup.isOpen_mono hUH U.isOpen
  have : CompactSpace H :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen H hHo).isCompact
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  have hpow : ∀ g ∈ H, ∃ k : ℕ, g ^ ℓ ^ k ∈ (U : Subgroup G) := fun g hg => by
    obtain ⟨k, hk⟩ := P.isPGroup ⟨QuotientGroup.mk' _ g, hg⟩
    refine ⟨k, (QuotientGroup.eq_one_iff _).1 ?_⟩
    rw [QuotientGroup.mk_pow]
    exact congrArg Subtype.val hk
  have hcop : ℓ.Coprime H.index := by
    have hidx : H.index = (P : Subgroup (G ⧸ (U : Subgroup G))).index :=
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
    rw [Nat.Prime.coprime_iff_not_dvd hℓ, hidx]
    exact P.not_dvd_index
  refine isZero_tateProfinite_of_isZero_res A H hHo (by omega) hℓA hcop ?_
  -- dévissage over `H`, which acts on `A` through the `ℓ`-group `H/U`
  have : ((U : Subgroup G).subgroupOf H).Normal := Subgroup.Normal.subgroupOf inferInstance H
  have : Finite (Rep.res H.subtype A) := ‹Finite A›
  refine isZero_tateProfinite_of_isPGroup ((U : Subgroup G).subgroupOf H) (fun x => ?_) hn
    (h H hHo fun g hg => (hpow g hg).imp fun k hk => hUU₀ hk) (Rep.res H.subtype A)
    (isDiscrete_res A H hA) hℓA (fun u hu a => hUA u hu a)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k, hk⟩ := hpow g g.property
  exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩

end PGroup

end ContinuousCohomology

namespace LocalField

open ContinuousCohomology ClassFieldTheory SeparableClosure

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **`Ĥⁱ(G_K, C_K) = 0` for `i ≥ 3`**, for `K` a nonarchimedean local field and
`C_K = (Kˢᵉᵖ)ˣ`. Local Tate–Nakayama duality at the module `ℤ` (`LocalField.tateNakayamaDuality`)
is an isomorphism `Ĥⁱ(G_K, Hom(ℤ, C_K)) ≃ Ĥ²⁻ⁱ(G_K, ℤ)^∨` onto the Pontryagin dual of a group that
vanishes, `2 - i` being negative (`LocalField.isZero_tateProfinite_trivial_of_neg`); and
`Hom(ℤ, C_K) ≅ C_K` (`ClassFieldTheory.ihomTrivialObjIso`). -/
-- blueprint: thm:units-high-degree-vanish
theorem isZero_tateProfinite_unitsRep_of_three_le {i : ℤ} (hi : 3 ≤ i) :
    Limits.IsZero (tateProfinite (unitsRep K) i) := by
  have hneg : Limits.IsZero (tateProfinite (Rep.trivial ℤ G_K ℤ) (2 - i)) :=
    isZero_tateProfinite_trivial_of_neg K (by omega)
  have : Module.Finite ℤ (Rep.trivial ℤ G_K ℤ) := Module.Finite.self ℤ
  have : Module.Free ℤ (Rep.trivial ℤ G_K ℤ) := Module.Free.self ℤ
  have : Subsingleton (tateProfinite (Rep.trivial ℤ G_K ℤ) (2 - i)) :=
    ModuleCat.subsingleton_of_isZero hneg
  have : Subsingleton (tateProfinite ((Rep.trivial ℤ G_K ℤ).ihom.obj (unitsRep K)) i) := by
    let := homTateTopologyAll (Rep.trivial ℤ G_K ℤ) isDiscrete_trivialZ (formationModule K) i
    let := aSideTopology (Rep.trivial ℤ G_K ℤ) (2 - i)
    refine ⟨fun x y =>
      (tateNakayamaDuality K (Rep.trivial ℤ G_K ℤ) isDiscrete_trivialZ i).injective ?_⟩
    ext z
    rw [Subsingleton.elim z 1, map_one, map_one]
  exact (ModuleCat.isZero_of_subsingleton _).of_iso
    (tateProfiniteMapIso (ihomTrivialObjIso _) i).symm

/-- **`Br(K)` is divisible**: for `n ≠ 0`, multiplication by `n` on
`Br(K) = Ĥ²(G_K, C_K)` is onto, since it is so on `ℚ/ℤ` and `LocalField.brauerAddEquiv` is an
additive isomorphism. -/
-- blueprint: thm:brauer-divisible
theorem surjective_nsmul_tateProfinite_unitsRep_two {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun x : tateProfinite (unitsRep K) 2 => n • x) := by
  intro y
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (show QModZ from brauerAddEquiv K y)
  refine ⟨(brauerAddEquiv K).symm (QuotientAddGroup.mk (r / n)), ?_⟩
  apply (brauerAddEquiv K).injective
  rw [map_nsmul, AddEquiv.apply_symm_apply, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hn), hr]

/-- **`Ĥⁱ(G_K, μ_n) = 0` for `i ≥ 3`**, for `K` a nonarchimedean local field and `n` nonzero in
`K`: the `μ_n` case of `cd(G_K) ≤ 2`. In the Tate long exact sequence of the Kummer sequence
`0 → μ_n → C_K →ⁿ C_K → 0`, the stretch `Ĥⁱ⁻¹(C_K) →ⁿ Ĥⁱ⁻¹(C_K) →ᵟ Ĥⁱ(μ_n) → Ĥⁱ(C_K)` is exact,
`Ĥⁱ(C_K) = 0` (`LocalField.isZero_tateProfinite_unitsRep_of_three_le`), and `n` is onto
`Ĥⁱ⁻¹(C_K)`, so that `δ = 0`: for `i = 3` by divisibility of `Br(K)`
(`LocalField.surjective_nsmul_tateProfinite_unitsRep_two`), for `i ≥ 4` because `Ĥⁱ⁻¹(C_K) = 0`. -/
-- blueprint: thm:roots-of-unity-high-degree-vanish
theorem isZero_tateProfinite_rootsOfUnityRep_of_three_le (n : ℕ) [NeZero (n : K)] {i : ℤ}
    (hi : 3 ≤ i) : Limits.IsZero (tateProfinite (rootsOfUnityRep K n) i) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m + 1 := ⟨i - 1, by ring⟩
  have hm : 1 ≤ m := by omega
  have hex₁ := tateProfiniteLES_exact₁_pos_general (kummerSequence K n)
    (kummerSequence_shortExact K n) (isDiscrete_rootsOfUnityRep K n) (isDiscrete_unitsRep K)
    (isDiscrete_unitsRep K) m hm
  have hex₃ := tateProfiniteLES_exact₃_pos_general (kummerSequence K n)
    (kummerSequence_shortExact K n) (isDiscrete_rootsOfUnityRep K n) (isDiscrete_unitsRep K)
    (isDiscrete_unitsRep K) m hm
  have hepi : Epi (tateProfiniteMap (unitsRep K) (unitsRep K) (nPowMap K n) m) := by
    rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
    · rw [ModuleCat.epi_iff_surjective, nPowMap, TateCohomology.tateProfiniteMap_nsmul]
      intro y
      obtain ⟨x, hx⟩ := surjective_nsmul_tateProfinite_unitsRep_two K
        (NeZero.of_neZero_natCast K (n := n)).out y
      exact ⟨x, hx⟩
    · exact (isZero_tateProfinite_unitsRep_of_three_le K hm3).epi _
  exact hex₁.isZero_X₂ (hex₃.epi_f_iff.1 hepi)
    ((isZero_tateProfinite_unitsRep_of_three_le K (by omega)).eq_of_tgt _ _)

/-- **`cd(H) ≤ 2` for an open subgroup `H ≤ G_K` and the modules of prime order**: for `K` a
nonarchimedean local field, `H ≤ G_K` an open subgroup fixing the `ℓ`-th roots of unity in `Kˢᵉᵖ`
(`ℓ` prime), `B` an `H`-module of order `ℓ` with trivial action, and `i ≥ 3`, `Ĥⁱ(H, B) = 0`.

`H` is the absolute Galois group of its fixed field `K'`, a finite extension of `K` and so again a
nonarchimedean local field. For `ℓ` nonzero in `K`, `B ≅ ℤ/ℓ ≅ μ_ℓ` as `G_{K'}`-modules (`H` fixes
`μ_ℓ`), and `Ĥⁱ(G_{K'}, μ_ℓ) = 0` (`LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le`
over `K'`). For `ℓ = char K > 0`, the Artin–Schreier sequence `0 → ℤ/ℓ → Kˢᵉᵖ →℘ Kˢᵉᵖ → 0` and the
vanishing of `Ĥⁱ(G_{K'}, Kˢᵉᵖ)` for `i ≥ 1` give `Ĥⁱ(G_{K'}, ℤ/ℓ) = 0` for `i ≥ 2`. -/
-- blueprint: thm:cd-two-open
-- SCAFFOLD (pt-24): the residual of `thm:cd-two-prime` after the reduction to open subgroups
-- (`ContinuousCohomology.isZero_tateProfinite_of_forall_isOpen`); its proof is the transport
-- `H ≃ G_{K'}` and the two cases above, task `pt-24-cd-two-prime`.
theorem isZero_tateProfinite_trivial_of_isOpen (H : Subgroup G_K) (hH : IsOpen (H : Set G_K))
    [CompactSpace H] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hμ : ∀ σ ∈ H, ∀ ζ : SeparableClosure K, ζ ^ ℓ = 1 → σ ζ = ζ) (B : Rep ℤ H)
    (htriv : ∀ (g : H) (b : B), B.ρ g b = b) (hcard : Nat.card B = ℓ) {i : ℤ} (hi : 3 ≤ i) :
    Limits.IsZero (tateProfinite B i) := by
  sorry

/-- **The prime-killed case of `cd(G_K) ≤ 2`**: for `K` a nonarchimedean local field, `A` a finite
discrete `G_K`-module killed by a prime `ℓ` and `i ≥ 3`, `Ĥⁱ(G_K, A) = 0`. The general case
reduces to this one by dévissage (`LocalField.isZero_tateProfinite_of_three_le`).

Let `U₀ ≤ G_K` be the open subgroup fixing the `ℓ`-th roots of unity. By the reduction to open
subgroups (`ContinuousCohomology.isZero_tateProfinite_of_forall_isOpen`: restriction to the
preimage `H` of an `ℓ`-Sylow subgroup of a finite quotient, of index prime to `ℓ`, then dévissage
over the `ℓ`-group through which `H` acts), it suffices that `Ĥⁱ(H, B) = 0` for `H` open whose
elements have an `ℓ`-power-th power in `U₀`, and `B` of order `ℓ` with trivial action. Such `H`
fixes the `ℓ`-th roots of unity (`AlgEquiv.apply_eq_self_of_pow_prime_pow_apply_eq_self`), and
`LocalField.isZero_tateProfinite_trivial_of_isOpen` applies. -/
-- blueprint: thm:cd-two-prime
theorem isZero_tateProfinite_of_three_le_of_prime (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓA : ∀ a : A, ℓ • a = 0)
    {i : ℤ} (hi : 3 ≤ i) : Limits.IsZero (ContinuousCohomology.tateProfinite A i) := by
  -- `U₀`: the open subgroup fixing the `ℓ`-th roots of unity
  let S : Finset (SeparableClosure K) := Polynomial.nthRootsFinset ℓ (1 : SeparableClosure K)
  let U₀ : Subgroup G_K := ⨅ ζ ∈ S, MulAction.stabilizer G_K ζ
  have hU₀ : IsOpen (U₀ : Set G_K) := by
    simp only [U₀, Subgroup.coe_iInf]
    exact S.finite_toSet.isOpen_biInter fun ζ _ => stabilizer_isOpen_of_isIntegral ζ
  refine isZero_tateProfinite_of_forall_isOpen hℓ (by omega) U₀ hU₀
    (fun H _ hH hHU₀ B htriv hcard => ?_) A hA hℓA
  refine isZero_tateProfinite_trivial_of_isOpen K H hH hℓ (fun σ hσ ζ hζ => ?_) B htriv hcard hi
  obtain ⟨k, hk⟩ := hHU₀ σ hσ
  have hζS : ζ ∈ S := (Polynomial.mem_nthRootsFinset hℓ.pos 1).2 hζ
  have hk' := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hk ζ) hζS
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hk'
  exact σ.apply_eq_self_of_pow_prime_pow_apply_eq_self hℓ k hζ hk'

/-- **The cohomological dimension of a local field is at most two**: for `K` a nonarchimedean
local field, `A` a finite discrete `G_K`-module and `i ≥ 3`, the profinite Tate cohomology group
`Ĥⁱ(G_K, A) = tateProfinite A i` is zero.

Dévissage (`ContinuousCohomology.isZero_tateProfinite_of_forall_prime`) reduces to `A` killed by a
prime `ℓ` (`LocalField.isZero_tateProfinite_of_three_le_of_prime`). For `ℓ` nonzero in `K` the
vanishing in degrees `≥ 3` comes by dimension shifting from the `μ_ℓ` top
(`LocalField.isZero_tateProfinite_rootsOfUnityRep_of_three_le`, from the Kummer sequence
`0 → μ_n → C_K →ⁿ C_K → 0`, the degree-two anchor `LocalField.h2CohMuIso` and
`Ĥⁱ(G_K, C_K) = 0` for `i ≥ 3`), after restriction to an open subgroup of index prime to `ℓ`; for
`ℓ = char K > 0` the `ℓ`-cohomological dimension of `G_K` is at most one. -/
-- blueprint: thm:cd-two
theorem isZero_tateProfinite_of_three_le (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) {i : ℤ} (hi : 3 ≤ i) :
    Limits.IsZero (ContinuousCohomology.tateProfinite A i) :=
  isZero_tateProfinite_of_forall_prime (by omega)
    (fun B _ hB _ hℓ hℓB => isZero_tateProfinite_of_three_le_of_prime K B hB hℓ hℓB hi) A hA

end LocalField
