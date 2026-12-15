/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.DualityPairing
public import LocalClassFieldTheory.TateDuality.Pairing
public import LocalClassFieldTheory.TateDuality.TateSequence

/-!
# Local Tate duality for finite modules: perfectness of the local Tate pairing

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)`, `A` a finite
discrete `G_K`-module whose order `#A` is nonzero in `K` (prime to the characteristic of `K`;
automatic in characteristic zero), `A' = Hom(A, C_K)` its Cartier dual (`LocalField.cartierDual`)
and `i ∈ ℤ`, the local Tate pairing `Ĥⁱ(G_K, A') × Ĥ²⁻ⁱ(G_K, A) → ℚ/ℤ`
(`LocalField.localTatePairing`) is perfect (Neukirch–Schmidt–Wingberg VII 7.2.6). Equivalently,
its adjoint is a topological isomorphism `Ĥⁱ(G_K, A') ≅ Ĥ²⁻ⁱ(G_K, A)^∨` onto the Pontryagin dual.

This file is the Stage 4 scaffold of blueprint chapter `chap:poitou-tate`: the statements are in
place, and their proofs are open but for those of the free resolution (node
`def:free-resolution-zfree`), of the dual Tate sequence (node `def:aside-les-dual`), of the
Cartier dual of the resolution (node `def:homside-les`) and of the squares of the ladder (node
`thm:duality-naturality`), which are proved (the `sorry`s of this file are the blueprint-anchored
frontier of the other nodes named below). The route is a dévissage from
CFT_clean's Tate–Nakayama duality for finitely generated `ℤ`-free modules
(`LocalField.tateNakayamaDuality`):

* a free resolution `0 → L₁ → L₀ → A → 0` by finitely generated `ℤ`-free discrete `G_K`-modules
  (`LocalField.freeResolutionZFree`, node `def:free-resolution-zfree`), built on CFT_clean's
  profinite free presentation `TateCohomology.exists_profiniteFreePresentation`;
* the Pontryagin dual of the Tate long exact sequence of a short exact sequence of finitely
  generated discrete modules is exact (`ContinuousCohomology.tateProfiniteLES_dual_exact_left`,
  `ContinuousCohomology.tateProfiniteLES_dual_exact_middle`,
  `ContinuousCohomology.tateProfiniteLES_dual_exact_right`, node `def:aside-les-dual`; proved,
  from the exactness of the Tate sequence, at the seam included
  (`ContinuousCohomology.exists_tateProfiniteMap_eq_of_tateProfiniteδ_eq_zero`,
  `ContinuousCohomology.exists_tateProfiniteδ_eq_of_tateProfiniteMap_eq_zero`), and the
  extension of characters into the circle group
  (`ContinuousCohomology.exists_pontryaginDual_tateProfinite_apply_eq`));
* `Ext¹_ℤ(A, C_K) = 0` for `#A` nonzero in `K`, so the Cartier dual
  `0 → A' → L₀' → L₁' → 0` of the resolution is again short exact
  (`SeparableClosure.exists_addMonoidHom_comp_subtype_eq`,
  `SeparableClosure.shortExact_ihomShortComplex_unitsRep`, node `def:homside-les`; proved, from
  the extension of homomorphisms along a subgroup of finite index into a group divisible by an
  exponent of the quotient, `AddSubgroup.exists_addMonoidHom_comp_subtype_eq_of_nsmul_mem`);
* Tate–Nakayama duality is natural in the module, and compatible with the local Tate pairing and
  with the connecting maps (`LocalField.tateNakayamaDuality_naturality`,
  `LocalField.localTatePairing_naturality`, `LocalField.localTatePairing_connecting`, node
  `thm:duality-naturality`; proved: Tate–Nakayama duality is the adjoint of CFT_clean's duality
  pairing (`LocalField.toMul_tateNakayamaDuality_apply_of_nonpos`,
  `LocalField.toMul_tateNakayamaDuality_apply_of_eq_one`,
  `LocalField.toMul_tateNakayamaDuality_apply_of_two_le`), which is natural in the module and
  compatible with the connecting maps over any profinite group (`TateDuality.DualityPairing`,
  node `thm:nakayama-pairing`));
* the five lemma on the resulting ladder gives the headline isomorphism
  `LocalField.localTateDuality` (node `thm:local-tate-duality`), which is the adjoint of the local
  Tate pairing (`LocalField.localTateDuality_apply`), so the pairing is perfect
  (`LocalField.localTatePairing_perfect`, node `def:local-tate-duality`).

## Main definitions

* `LocalField.freeResolutionZFree`: a short exact sequence `0 → L₁ → L₀ → A → 0` with `L₀`, `L₁`
  finitely generated, `ℤ`-free and discrete.
* `LocalField.localTateDuality`: the topological isomorphism `Ĥⁱ(G_K, A') ≅ Ĥ²⁻ⁱ(G_K, A)^∨`.

## Main statements

* `LocalField.localTateDuality_apply`: `LocalField.localTateDuality` sends `x` to the character
  `y ↦ inv_K(x ∪ y)` (through `ℚ/ℤ ↪ Circle`).
* `LocalField.localTatePairing_perfect`: both adjoints of the local Tate pairing are bijective.

## Implementation notes

The order hypothesis `[NeZero (Nat.card A : K)]` is the one of
`LocalField.finite_tateProfinite_of_finite` and of NSW VII 7.2.6, and it is necessary. For `K` of
characteristic `p > 0` and `A = ℤ/p`, the Cartier dual `Hom(ℤ/p, (Kˢᵉᵖ)ˣ) = μ_p(Kˢᵉᵖ)` is
trivial, so `Ĥ¹(G_K, A') = 0`, while `H¹(G_K, ℤ/p) ≅ K/℘(K)` is infinite, so its Pontryagin dual
is not trivial. The case of a module of `p`-power order over a field of characteristic `0` with
residue characteristic `p` (the "wild" case) satisfies the hypothesis and is covered by the same
dévissage: `Ext¹_ℤ(A, (Kˢᵉᵖ)ˣ) = 0` needs only that `(Kˢᵉᵖ)ˣ` is divisible by the elementary
divisors of `A`, which holds when `#A` is nonzero in `K`.
The necessity of the hypothesis is proved, in degree `2`, by
`LocalField.not_forall_nonempty_continuousAddEquiv_of_charP` (in `TateDuality.CharP`).

Both Tate groups of the headline are finite (`LocalField.finite_tateProfinite_of_finite`, and the
Cartier dual of `A` is finite), and they are given the discrete topology: on a finite group this
is the profinite topology of CFT_clean's convention (`ClassFieldTheory.aSideTopology`), and the
Pontryagin dual of a finite discrete group is finite and discrete.

The local-field instance arguments of `LocalField.localTateDuality` are binders of the definition
itself rather than section variables, as for `LocalField.localTatePairing`: a definition takes
only the section variables its type or body mentions, and the statement is false for a general
field (for `K = ℚ`, `H¹(G_ℚ, ℤ/2)` is infinite). The theorems take them as section variables.

The statements about general profinite groups (the dual exactness of the Tate long exact
sequence) are in namespace `ContinuousCohomology`, those about general abelian groups (extending a
homomorphism along a subgroup of finite index) in namespace `AddSubgroup`, those about
`C_K = (Kˢᵉᵖ)ˣ` over an arbitrary field in namespace `SeparableClosure`, and those about local
fields in namespace `LocalField`.

The connecting square `LocalField.localTatePairing_connecting` is stated for `i ≥ 2`, the degrees
in which CFT_clean provides the connecting map of the Tate sequence of `Hom(-, C_K)`
(`ContinuousCohomology.tateProfiniteδPosDisc`, positive degrees, discrete modules); CFT_clean's
Tate sequence in degrees `≤ 0` needs finitely generated (or level-compact) modules, and `C_K` is
neither. So the ladder runs as stated for `i = 2`, both sides vanish outside `0 ≤ i ≤ 2`, and the
degrees `i = 0, 1` need either that sequence for the Cartier dual of the resolution or the
reductions of blueprint remark `rem:pt-stage4-route` (double duality `A ≅ A''` for `i = 0`,
effacement by finite modules for `i = 1`). The squares of the module maps and with the local Tate
pairing hold in every degree and commute on the nose (the sign of
`LocalField.localTatePairing_naturality` is `1`), and the connecting square commutes up to the
sign `(-1)ⁱ` of the graded Leibniz rule, which suffices for the five lemma.

This file formalises the Stage 4 nodes `def:free-resolution-zfree`, `def:aside-les-dual`,
`def:homside-les`, `thm:duality-naturality`, `thm:local-tate-duality` and `def:local-tate-duality`
of blueprint chapter `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §2
* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.2

## Tags

local Tate duality, perfect pairing, Cartier dual, Pontryagin dual, Tate–Nakayama duality,
local field
-/

@[expose] public section

open CategoryTheory SeparableClosure

/-! ### The Pontryagin dual of the Tate long exact sequence -/

namespace ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **The dual Tate sequence is exact at `Ĥʲ(G, X₂)^∨`.** For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of finitely generated discrete `G`-modules over a profinite group `G` and
`j ∈ ℤ`, every continuous character of `Ĥʲ(G, X₂)` that is trivial on the image of
`Ĥʲ(G, X₁)` factors through `Ĥʲ(G, X₂) → Ĥʲ(G, X₃)` as a continuous character of `Ĥʲ(G, X₃)`.
The Tate groups carry CFT_clean's topology (`ClassFieldTheory.aSideTopology`: profinite in degrees
`j ≤ 0`, discrete in degrees `j ≥ 1`). -/
-- blueprint: def:aside-les-dual
theorem tateProfiniteLES_dual_exact_middle (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (j : ℤ) :
    letI := ClassFieldTheory.aSideTopology S.X₂ j
    letI := ClassFieldTheory.aSideTopology S.X₃ j
    ∀ χ : PontryaginDual (Multiplicative (tateProfinite S.X₂ j)),
      (∀ x, χ (Multiplicative.ofAdd ((tateProfiniteMap S.X₁ S.X₂ S.f j).hom x)) = 1) →
        ∃ ψ : PontryaginDual (Multiplicative (tateProfinite S.X₃ j)),
          ∀ y, χ (Multiplicative.ofAdd y) =
            ψ (Multiplicative.ofAdd ((tateProfiniteMap S.X₂ S.X₃ S.g j).hom y)) := by
  intro χ hχ
  refine exists_pontryaginDual_tateProfinite_apply_eq S.X₂ S.X₃ (tateProfiniteMap S.X₂ S.X₃ S.g j)
    (fun hj => ⟨hj, continuous_tateProfiniteMap_aSideTopology S.X₂ S.X₃ S.g hj⟩) χ
    fun y hy => ?_
  obtain ⟨x, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (tateProfiniteLES_exact₂_all S hS hd₁ hd₂ hd₃ j) y hy
  exact hχ x

/-- **The dual Tate sequence is exact at `Ĥʲ(G, X₃)^∨`.** For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of finitely generated `G`-modules fixed by an open normal subgroup `U₀` of
the profinite group `G` and `j ∈ ℤ`, every continuous character of `Ĥʲ(G, X₃)` that is trivial on
the image of `Ĥʲ(G, X₂)` is `ψ ∘ δ` for a continuous character `ψ` of `Ĥʲ⁺¹(G, X₁)`, where
`δ : Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)` is the connecting map (`ContinuousCohomology.tateProfiniteδ`). The
Tate groups carry CFT_clean's topology (`ClassFieldTheory.aSideTopology`). -/
-- blueprint: def:aside-les-dual
theorem tateProfiniteLES_dual_exact_right (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G) (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j : ℤ) :
    letI := ClassFieldTheory.aSideTopology S.X₃ j
    letI := ClassFieldTheory.aSideTopology S.X₁ (j + 1)
    ∀ χ : PontryaginDual (Multiplicative (tateProfinite S.X₃ j)),
      (∀ x, χ (Multiplicative.ofAdd ((tateProfiniteMap S.X₂ S.X₃ S.g j).hom x)) = 1) →
        ∃ ψ : PontryaginDual (Multiplicative (tateProfinite S.X₁ (j + 1))),
          ∀ y, χ (Multiplicative.ofAdd y) =
            ψ (Multiplicative.ofAdd ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ j).hom y)) := by
  intro χ hχ
  refine exists_pontryaginDual_tateProfinite_apply_eq S.X₃ S.X₁ (tateProfiniteδ S hS U₀ h₁ h₂ h₃ j)
    (fun hj => ⟨by omega, ?_⟩) χ fun y hy => ?_
  · rw [tateProfiniteδ_neg S hS U₀ h₁ h₂ h₃ j (by omega)]
    exact continuous_tateProfiniteδNeg_aSideTopology S hS U₀ h₁ h₂ h₃ j (by omega)
  · obtain ⟨x, rfl⟩ := exists_tateProfiniteMap_eq_of_tateProfiniteδ_eq_zero S hS U₀ h₁ h₂ h₃ j y hy
    exact hχ x

omit [TotallyDisconnectedSpace G] in
/-- **The dual Tate sequence is exact at `Ĥʲ⁺¹(G, X₁)^∨`.** For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of finitely generated `G`-modules fixed by an open normal subgroup `U₀` of
the profinite group `G` and `j ∈ ℤ`, every continuous character of `Ĥʲ⁺¹(G, X₁)` that is trivial
on the image of the connecting map `δ : Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)`
(`ContinuousCohomology.tateProfiniteδ`) factors through `Ĥʲ⁺¹(G, X₁) → Ĥʲ⁺¹(G, X₂)` as a
continuous character of `Ĥʲ⁺¹(G, X₂)`. The Tate groups carry CFT_clean's topology
(`ClassFieldTheory.aSideTopology`). At this spot the proof does not use that `G` is totally
disconnected, so only compactness of `G` is assumed. -/
-- blueprint: def:aside-les-dual
theorem tateProfiniteLES_dual_exact_left (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G) (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j : ℤ) :
    letI := ClassFieldTheory.aSideTopology S.X₁ (j + 1)
    letI := ClassFieldTheory.aSideTopology S.X₂ (j + 1)
    ∀ χ : PontryaginDual (Multiplicative (tateProfinite S.X₁ (j + 1))),
      (∀ x, χ (Multiplicative.ofAdd ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ j).hom x)) = 1) →
        ∃ ψ : PontryaginDual (Multiplicative (tateProfinite S.X₂ (j + 1))),
          ∀ y, χ (Multiplicative.ofAdd y) =
            ψ (Multiplicative.ofAdd ((tateProfiniteMap S.X₁ S.X₂ S.f (j + 1)).hom y)) := by
  intro χ hχ
  refine exists_pontryaginDual_tateProfinite_apply_eq S.X₁ S.X₂
    (tateProfiniteMap S.X₁ S.X₂ S.f (j + 1))
    (fun hj => ⟨hj, continuous_tateProfiniteMap_aSideTopology S.X₁ S.X₂ S.f hj⟩) χ
    fun y hy => ?_
  obtain ⟨x, rfl⟩ := exists_tateProfiniteδ_eq_of_tateProfiniteMap_eq_zero S hS U₀ h₁ h₂ h₃ j y hy
  exact hχ x

end ContinuousCohomology

/-! ### Extending homomorphisms along a subgroup of finite index -/

namespace AddSubgroup

variable {N C : Type*} [AddCommGroup N] [AddCommGroup C]

/-- **Extending a homomorphism by one element.** Let `M` be a subgroup of an abelian group `N`,
`x ∈ N`, and `m` the order of `x` modulo `M` (the additive order of its class in `N ⧸ M`). A
homomorphism `ψ : M →+ C` to an abelian group extends to the subgroup `M ⊔ ℤ ∙ x` generated by `M`
and `x` as soon as `ψ (m • x) = m • y` for some `y ∈ C`. The extension sends `a + k • x` to
`ψ a + k • y`; it is well defined because `a + k • x = 0` with `a ∈ M` forces `m ∣ k`. The
hypothesis is stated for every `a ∈ M` with `a = m • x`, so that no membership proof appears in the
statement. -/
-- blueprint: def:homside-les
theorem exists_addMonoidHom_comp_inclusion_eq_of_addOrderOf_nsmul_eq (M : AddSubgroup N) (x : N)
    (ψ : M →+ C) (y : C)
    (hy : ∀ a : M, (a : N) = addOrderOf (x : N ⧸ M) • x → addOrderOf (x : N ⧸ M) • y = ψ a) :
    ∃ φ : ↥(M ⊔ zmultiples x) →+ C, φ.comp (inclusion le_sup_left) = ψ := by
  set m := addOrderOf (x : N ⧸ M) with hm
  -- `π : (a, k) ↦ a + k • x`, from `M × ℤ` onto `M ⊔ ℤ ∙ x`
  obtain ⟨π, hπ⟩ : ∃ π : M × ℤ →+ ↥(M ⊔ zmultiples x), ∀ p, (π p : N) = p.1 + p.2 • x :=
    ⟨(M.subtype.coprod (zmultiplesHom N x)).codRestrict _ fun p => by
        rw [AddMonoidHom.coprod_apply, coe_subtype, zmultiplesHom_apply]
        exact add_mem (mem_sup_left p.1.property) (mem_sup_right (zsmul_mem_zmultiples x p.2)),
      fun p => by
        rw [AddMonoidHom.codRestrict_apply, Subtype.coe_mk, AddMonoidHom.coprod_apply,
          coe_subtype, zmultiplesHom_apply]⟩
  have hπs : Function.Surjective π := AddMonoidHom.range_eq_top.1 <| (eq_top_iff' _).2 fun z => by
    obtain ⟨a, ha, w, hw, hz⟩ := mem_sup.1 z.property
    obtain ⟨k, rfl⟩ := mem_zmultiples_iff.1 hw
    exact AddMonoidHom.mem_range.2 ⟨(⟨a, ha⟩, k), Subtype.ext ((hπ _).trans hz)⟩
  have hmx : m • x ∈ M := by
    rw [hm, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  -- `(a, k) ↦ ψ a + k • y` vanishes on the kernel of `π`
  have hker : π.ker ≤ (ψ.coprod (zmultiplesHom C y)).ker := by
    rintro ⟨a, k⟩ hak
    have hak' : (a : N) + k • x = 0 := by
      rw [← hπ (a, k), AddMonoidHom.mem_ker.1 hak, ZeroMemClass.coe_zero]
    obtain ⟨j, rfl⟩ : (m : ℤ) ∣ k := by
      rw [hm, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
        QuotientAddGroup.eq_zero_iff, eq_neg_of_add_eq_zero_right hak']
      exact neg_mem a.property
    have ha : a = -(j • (⟨m • x, hmx⟩ : M)) := Subtype.ext <| by
      rw [eq_neg_of_add_eq_zero_left hak', NegMemClass.coe_neg, AddSubgroupClass.coe_zsmul,
        mul_comm, mul_zsmul, natCast_zsmul]
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coprod_apply, zmultiplesHom_apply, ha, map_neg,
      map_zsmul, ← hy _ rfl, mul_comm, mul_zsmul, natCast_zsmul, neg_add_cancel]
  refine ⟨π.liftOfSurjective hπs ⟨_, hker⟩, AddMonoidHom.ext fun a => ?_⟩
  have h : inclusion le_sup_left a = π (a, 0) := Subtype.ext <| by
    rw [hπ, zero_zsmul, add_zero, coe_inclusion]
  rw [AddMonoidHom.comp_apply, h, AddMonoidHom.liftOfSurjective,
    AddMonoidHom.liftOfRightInverse_comp_apply, AddMonoidHom.coprod_apply, zmultiplesHom_apply,
    zero_zsmul, add_zero]

/-- **Extending a homomorphism along a subgroup of finite index.** Let `M` be a subgroup of finite
index of an abelian group `N`, and `n` a natural number with `n • x ∈ M` for every `x ∈ N` (for
instance the index of `M`, `AddSubgroup.nsmul_index_mem`). If every element of the abelian group
`C` is divisible by `n`, every homomorphism `ψ : M →+ C` extends to `N` (the hypotheses only involve
`N ⧸ M`, so this is `Ext¹_ℤ(N ⧸ M, C) = 0`). By induction on the index, adjoining one element
`x ∉ M` at a time (`AddSubgroup.exists_addMonoidHom_comp_inclusion_eq_of_addOrderOf_nsmul_eq`):
the order `m` of `x` modulo `M` divides `n`, so `ψ (m • x)` is divisible by `m` in `C`. -/
-- blueprint: def:homside-les
theorem exists_addMonoidHom_comp_subtype_eq_of_nsmul_mem (n : ℕ)
    (hC : ∀ c : C, ∃ d : C, n • d = c) (M : AddSubgroup N) [M.FiniteIndex]
    (hM : ∀ x : N, n • x ∈ M) (ψ : M →+ C) : ∃ φ : N →+ C, φ.comp M.subtype = ψ := by
  induction hk : M.index using Nat.strong_induction_on generalizing M with
  | _ k ih =>
  by_cases htop : M = ⊤
  · subst htop
    refine ⟨ψ.comp ((AddMonoidHom.id N).codRestrict ⊤ fun _ => mem_top _),
      AddMonoidHom.ext fun a => ?_⟩
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.codRestrict_apply,
      AddMonoidHom.id_apply, coe_subtype]
  obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
    by_contra! h
    exact htop ((eq_top_iff' M).2 h)
  -- the order `m` of `x` modulo `M` divides `n = m * l`; `m • (l • d) = ψ (m • x)` if
  -- `n • d = ψ (m • x)`
  obtain ⟨l, hl⟩ : addOrderOf (x : N ⧸ M) ∣ n := addOrderOf_dvd_of_nsmul_eq_zero <| by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hM x
  have hmx : addOrderOf (x : N ⧸ M) • x ∈ M := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨d, hd⟩ := hC (ψ ⟨_, hmx⟩)
  obtain ⟨ψ', hψ'⟩ := exists_addMonoidHom_comp_inclusion_eq_of_addOrderOf_nsmul_eq M x ψ (l • d)
    fun a ha => by
      rw [← mul_nsmul', ← hl, hd]
      exact congrArg ψ (Subtype.ext ha.symm)
  -- `M ⊔ ℤ ∙ x` has smaller index, so `ψ'` extends to `N` by induction
  have hlt : M < M ⊔ zmultiples x :=
    lt_iff_le_and_exists_mem_notMem.2 ⟨le_sup_left, x, mem_sup_right (mem_zmultiples x), hx⟩
  have := finiteIndex_of_le hlt.le
  obtain ⟨φ, hφ⟩ := ih _ (hk ▸ index_strictAnti hlt) (M ⊔ zmultiples x)
    (fun z => hlt.le (hM z)) ψ' rfl
  refine ⟨φ, ?_⟩
  rw [← subtype_comp_inclusion hlt.le, ← AddMonoidHom.comp_assoc, hφ, hψ']

end AddSubgroup

/-! ### The Cartier dual of a short exact sequence with finite cokernel -/

namespace SeparableClosure

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **`Ext¹_ℤ(N/M, (Kˢᵉᵖ)ˣ) = 0` for `N/M` finite of order nonzero in `K`.** If `M` is a subgroup
of an abelian group `N` with `N/M` finite of order nonzero in `K` (prime to the characteristic of
`K`), every homomorphism from `M` to `C_K = (Kˢᵉᵖ)ˣ` (written additively, the carrier of
`SeparableClosure.unitsRep K`) extends to `N`. `N/M` is killed by its order `n = #(N/M)`
(`AddSubgroup.nsmul_index_mem`) and `C_K` is `n`-divisible (the `n`-th power map is surjective,
`SeparableClosure.surjective_nPowMap`), so this is
`AddSubgroup.exists_addMonoidHom_comp_subtype_eq_of_nsmul_mem` at `n`. -/
-- blueprint: def:homside-les
theorem exists_addMonoidHom_comp_subtype_eq {N : Type} [AddCommGroup N] (M : AddSubgroup N)
    [Finite (N ⧸ M)] [NeZero (Nat.card (N ⧸ M) : K)] (ψ : M →+ unitsRep K) :
    ∃ φ : N →+ unitsRep K, φ.comp M.subtype = ψ := by
  have := AddSubgroup.finiteIndex_of_finite_quotient (H := M)
  refine AddSubgroup.exists_addMonoidHom_comp_subtype_eq_of_nsmul_mem (Nat.card (N ⧸ M))
    (fun c => ?_) M (fun x => ?_) ψ
  · exact ⟨_, (nPowMap_hom_apply K _ _).symm.trans
      (Function.surjInv_eq (surjective_nPowMap K (Nat.card (N ⧸ M))) c)⟩
  · rw [← AddSubgroup.index_eq_card]
    exact M.nsmul_index_mem x

/-- **The Cartier dual of a short exact sequence with finite cokernel is short exact.** For a short
exact sequence `0 → X₁ → X₂ → X₃ → 0` of `G_K`-modules with `X₃` finite of order nonzero in `K`,
the sequence `0 → Hom(X₃, C_K) → Hom(X₂, C_K) → Hom(X₁, C_K) → 0` of internal homs into
`C_K = (Kˢᵉᵖ)ˣ` (`TateCohomology.ihomShortComplex`, which is CFT_clean's `groupCohomology.dualSC`
by `groupCohomology.dualSC_eq_ihomShortComplex`) is short exact. It is left exact for every `X₃`
(CFT_clean's `TateCohomology.ihomShortComplex_mono_f` and
`TateCohomology.ihomShortComplex_functionExact`); it is right exact because
`Ext¹_ℤ(X₃, C_K) = 0` (`SeparableClosure.exists_addMonoidHom_comp_subtype_eq`): a homomorphism
`X₁ → C_K` extends along `X₁ ↪ X₂`, whose cokernel is `X₃`. -/
-- blueprint: def:homside-les
theorem shortExact_ihomShortComplex_unitsRep (S : ShortComplex (Rep ℤ G_K)) (hS : S.ShortExact)
    [Finite S.X₃] [NeZero (Nat.card S.X₃ : K)] :
    (TateCohomology.ihomShortComplex S (unitsRep K)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (TateCohomology.ihomShortComplex_mono_f hS _) ?_
  · apply Functor.reflects_exact_of_faithful (forget₂ (Rep ℤ G_K) (ModuleCat ℤ))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact TateCohomology.ihomShortComplex_functionExact hS _
  -- right exactness: every `ψ : X₁ → C_K` extends along `X₁ ↪ X₂`, whose cokernel is `X₃`
  rw [TateCohomology.ihomShortComplex_g, Rep.epi_iff_surjective,
    ← Representation.IntertwiningMap.coe_toLinearMap, ← LinearMap.range_eq_top,
    Submodule.eq_top_iff']
  intro (ψ : S.X₁.V →ₗ[ℤ] (unitsRep K).V)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : S.X₁ →+ S.X₂, ⇑f₀ = ⇑S.f.hom :=
    ⟨S.f.hom.toLinearMap.toAddMonoidHom, by
      rw [LinearMap.toAddMonoidHom_coe, Representation.IntertwiningMap.coe_toLinearMap]⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : S.X₂ →+ S.X₃, ⇑g₀ = ⇑S.g.hom :=
    ⟨S.g.hom.toLinearMap.toAddMonoidHom, by
      rw [LinearMap.toAddMonoidHom_coe, Representation.IntertwiningMap.coe_toLinearMap]⟩
  have hf : Function.Injective f₀ := by
    rw [hf₀]
    exact (Rep.mono_iff_injective S.f).1 hS.mono_f
  have hg : Function.Surjective g₀ := by
    rw [hg₀]
    exact (Rep.epi_iff_surjective S.g).1 hS.epi_g
  have hex : g₀.ker = f₀.range := Function.Exact.addMonoidHom_ker_eq <| by
    rw [hf₀, hg₀]
    exact TateCohomology.shortExact_function_exact hS
  -- `X₂ ⧸ X₁ ≃ X₃` is finite of order nonzero in `K`
  let e : S.X₂ ⧸ f₀.range ≃+ S.X₃ := (QuotientAddGroup.quotientAddEquivOfEq hex.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g₀ hg)
  have : Finite (S.X₂ ⧸ f₀.range) := Finite.of_equiv _ e.symm.toEquiv
  have : NeZero (Nat.card (S.X₂ ⧸ f₀.range) : K) :=
    ⟨by rw [Nat.card_congr e.toEquiv]; exact NeZero.ne _⟩
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_comp_subtype_eq K f₀.range
    (ψ.toAddMonoidHom.comp (AddMonoidHom.ofInjective hf).symm.toAddMonoidHom)
  refine LinearMap.mem_range.2
    ⟨{ toFun := φ
       map_add' := map_add φ
       map_smul' := fun r z => (congrArg φ (Int.cast_smul_eq_zsmul ℤ r z)).trans
         ((map_zsmul φ r z).trans (Int.cast_smul_eq_zsmul ℤ r (φ z)).symm) }, ?_⟩
  rw [TateCohomology.ihomPrecomp_hom]
  refine LinearMap.ext fun z => ?_
  have key := DFunLike.congr_fun hφ (AddMonoidHom.ofInjective hf z)
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
    AddMonoidHom.ofInjective_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
    LinearMap.toAddMonoidHom_coe, hf₀] at key
  rw [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, key]

end SeparableClosure

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-! ### A free resolution of a finite module -/

/-- **A free resolution of a finite module**: for `A` a finite discrete `G_K`-module, a short
complex `0 → L₁ → L₀ → A → 0` of `G_K`-modules whose last term is `A`
(`LocalField.freeResolutionZFree_X₃`). It is short exact
(`LocalField.freeResolutionZFree_shortExact`), its left term `L₁ = X₁` and middle term
`L₀ = X₂` are finitely generated, `ℤ`-free and discrete
(`LocalField.moduleFinite_freeResolutionZFree_left`,
`LocalField.moduleFree_freeResolutionZFree_left`, `LocalField.isDiscrete_freeResolutionZFree_left`
and their `_middle` versions), and all three terms are fixed by a common open normal subgroup of
`G_K` (`LocalField.exists_isFixedBy_freeResolutionZFree`). The finiteness of `A` and the
nonvanishing of its order in `K` are transported to the last term as instances
(`LocalField.finite_freeResolutionZFree_right`,
`LocalField.neZero_natCard_freeResolutionZFree_right`), so that instance synthesis finds them there
(and the finite generation of the last term from its finiteness); the discreteness of `A` is
transported as a theorem (`LocalField.isDiscrete_freeResolutionZFree_right`).

It is CFT_clean's profinite free presentation (`TateCohomology.exists_profiniteFreePresentation`:
descend to a finite quotient `G_K/U₀` acting on `A`, take the syzygy presentation
`0 → ΩA → ℤ[G_K/U₀]ⁿ → A → 0` there and restrict back to `G_K`), with its last map composed with
the identification of its last term with `A`, so that the last term is `A` itself. -/
-- blueprint: def:free-resolution-zfree
noncomputable def freeResolutionZFree (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) : ShortComplex (Rep ℤ G_K) :=
  let P := (TateCohomology.exists_profiniteFreePresentation A hA).some
  ShortComplex.mk P.sa.f (P.sa.g ≫ eqToHom P.hX₃)
    (by rw [← Category.assoc, P.sa.zero, Limits.zero_comp])

/-- The last term of the free resolution of a finite discrete module `A` is `A` itself. It is
proved through the equation lemma of `LocalField.freeResolutionZFree` rather than by `rfl`, so that
`simp` rewrites with it instead of unfolding the definition. -/
-- blueprint: def:free-resolution-zfree
@[simp]
theorem freeResolutionZFree_X₃ (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) : (freeResolutionZFree K A hA).X₃ = A := by
  rw [freeResolutionZFree]

/-- The free resolution `0 → L₁ → L₀ → A → 0` of a finite discrete module is short exact: it is
isomorphic to the short exact profinite free presentation it is built on, by the identity on the
first two terms and the identification of the last term with `A`. -/
-- blueprint: def:free-resolution-zfree
theorem freeResolutionZFree_shortExact (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) : (freeResolutionZFree K A hA).ShortExact := by
  rw [freeResolutionZFree]
  let P := (TateCohomology.exists_profiniteFreePresentation A hA).some
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := P.sa) (Iso.refl _) (Iso.refl _) (eqToIso P.hX₃)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by rw [Iso.refl_hom, Category.id_comp, eqToIso.hom])) P.hse

/-- The kernel `L₁` of the free resolution of a finite discrete module is a finitely generated
`ℤ`-module. -/
-- blueprint: def:free-resolution-zfree
instance moduleFinite_freeResolutionZFree_left (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) : Module.Finite ℤ (freeResolutionZFree K A hA).X₁ := by
  rw [freeResolutionZFree]
  exact (TateCohomology.exists_profiniteFreePresentation A hA).some.finR

/-- The kernel `L₁` of the free resolution of a finite discrete module is a free `ℤ`-module. -/
-- blueprint: def:free-resolution-zfree
instance moduleFree_freeResolutionZFree_left (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) : Module.Free ℤ (freeResolutionZFree K A hA).X₁ := by
  rw [freeResolutionZFree]
  exact (TateCohomology.exists_profiniteFreePresentation A hA).some.freeR

/-- The cover `L₀` of the free resolution of a finite discrete module is a finitely generated
`ℤ`-module. -/
-- blueprint: def:free-resolution-zfree
instance moduleFinite_freeResolutionZFree_middle (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) : Module.Finite ℤ (freeResolutionZFree K A hA).X₂ := by
  rw [freeResolutionZFree]
  exact (TateCohomology.exists_profiniteFreePresentation A hA).some.finF

/-- The cover `L₀` of the free resolution of a finite discrete module is a free `ℤ`-module. -/
-- blueprint: def:free-resolution-zfree
instance moduleFree_freeResolutionZFree_middle (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) : Module.Free ℤ (freeResolutionZFree K A hA).X₂ := by
  rw [freeResolutionZFree]
  exact (TateCohomology.exists_profiniteFreePresentation A hA).some.freeF

/-- The kernel `L₁` of the free resolution of a finite discrete module is discrete. -/
-- blueprint: def:free-resolution-zfree
theorem isDiscrete_freeResolutionZFree_left (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) :
    ContinuousCohomology.IsDiscrete (freeResolutionZFree K A hA).X₁ := by
  rw [freeResolutionZFree]
  exact (TateCohomology.exists_profiniteFreePresentation A hA).some.hRd

/-- The cover `L₀` of the free resolution of a finite discrete module is discrete. -/
-- blueprint: def:free-resolution-zfree
theorem isDiscrete_freeResolutionZFree_middle (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) :
    ContinuousCohomology.IsDiscrete (freeResolutionZFree K A hA).X₂ := by
  rw [freeResolutionZFree]
  exact (TateCohomology.exists_profiniteFreePresentation A hA).some.hFd

/-- The last term `A` of the free resolution of a finite discrete module `A` is finite. -/
-- blueprint: def:free-resolution-zfree
instance finite_freeResolutionZFree_right (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) : Finite (freeResolutionZFree K A hA).X₃ := by
  rw [freeResolutionZFree_X₃]
  infer_instance

/-- The order of the last term `A` of the free resolution of a finite discrete module `A` is
nonzero in `K` if the order of `A` is. -/
-- blueprint: def:free-resolution-zfree
instance neZero_natCard_freeResolutionZFree_right (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) [NeZero (Nat.card A : K)] :
    NeZero (Nat.card (freeResolutionZFree K A hA).X₃ : K) := by
  rw [freeResolutionZFree_X₃]
  infer_instance

/-- The last term `A` of the free resolution of a finite discrete module `A` is discrete. -/
-- blueprint: def:free-resolution-zfree
theorem isDiscrete_freeResolutionZFree_right (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) :
    ContinuousCohomology.IsDiscrete (freeResolutionZFree K A hA).X₃ := by
  rw [freeResolutionZFree_X₃]
  exact hA

/-- The three terms of the free resolution `0 → L₁ → L₀ → A → 0` of a finite discrete module are
fixed by a common open normal subgroup `U₀` of `G_K`, the trivialising subgroup of the connecting
maps of its Tate sequence (`ContinuousCohomology.tateProfiniteδ`). It exists since the three terms
are finitely generated and discrete (`ContinuousCohomology.exists_trivializingSubgroup_int`). -/
-- blueprint: def:free-resolution-zfree
theorem exists_isFixedBy_freeResolutionZFree (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) :
    ∃ U₀ : OpenNormalSubgroup G_K,
      ContinuousCohomology.IsFixedBy (freeResolutionZFree K A hA).X₁ (U₀ : Subgroup G_K) ∧
        ContinuousCohomology.IsFixedBy (freeResolutionZFree K A hA).X₂ (U₀ : Subgroup G_K) ∧
          ContinuousCohomology.IsFixedBy (freeResolutionZFree K A hA).X₃ (U₀ : Subgroup G_K) :=
  ContinuousCohomology.exists_trivializingSubgroup_int _
    (isDiscrete_freeResolutionZFree_left K A hA) (isDiscrete_freeResolutionZFree_middle K A hA)
    (isDiscrete_freeResolutionZFree_right K A hA)

/-! ### The local Tate duality isomorphism -/

/-- **Local Tate duality** (Neukirch–Schmidt–Wingberg VII 7.2.6): for `K` a nonarchimedean local
field, `A` a finite discrete `G_K`-module whose order is nonzero in `K` and `i ∈ ℤ`, a topological
isomorphism `Ĥⁱ(G_K, A') ≅ Ĥ²⁻ⁱ(G_K, A)^∨` from the Tate cohomology of the Cartier dual
`A' = Hom(A, C_K)` (`LocalField.cartierDual`) onto the Pontryagin dual of `Ĥ²⁻ⁱ(G_K, A)`. It is the
adjoint of the local Tate pairing (`LocalField.localTateDuality_apply`). Both groups are finite and
carry the discrete topology.

Outside `0 ≤ i ≤ 2` both groups vanish. In degree `2` the isomorphism comes from the five lemma on
the ladder comparing the Tate sequence of the Cartier dual `0 → A' → L₀' → L₁' → 0` of the free
resolution `0 → L₁ → L₀ → A → 0` (`LocalField.freeResolutionZFree`,
`SeparableClosure.shortExact_ihomShortComplex_unitsRep`) with the Pontryagin dual of the Tate
sequence of the resolution (`ContinuousCohomology.tateProfiniteLES_dual_exact_middle` and its
variants), whose rungs at `L₀` and `L₁` are local Tate–Nakayama duality
(`LocalField.tateNakayamaDuality`). The degrees `0` and `1` need the Tate sequence of the Cartier
dual in degrees `≤ 0`, or the reductions of the module docstring. -/
-- blueprint: thm:local-tate-duality
noncomputable def localTateDuality [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) [NeZero (Nat.card A : K)] (i : ℤ) :
    letI : TopologicalSpace (ContinuousCohomology.tateProfinite (cartierDual K A) i) := ⊥
    letI : TopologicalSpace (ContinuousCohomology.tateProfinite A (2 - i)) := ⊥
    ContinuousAddEquiv (ContinuousCohomology.tateProfinite (cartierDual K A) i)
      (Additive (PontryaginDual (Multiplicative (ContinuousCohomology.tateProfinite A (2 - i))))) :=
  sorry

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ### The ladder: naturality of Tate–Nakayama duality -/

/-- **Local Tate–Nakayama duality is the adjoint of the duality pairing, in degrees `i ≤ 0`**: for
a finitely generated `ℤ`-free discrete `G_K`-module `A`, `LocalField.tateNakayamaDuality` sends
`x ∈ Ĥⁱ(G_K, Hom(A, C_K))` to the character `y ↦ ⟨x, y⟩` of `Ĥ²⁻ⁱ(G_K, A)`, read in `Circle`
through `ℚ/ℤ ↪ Circle` (`ContinuousCohomology.qCircleHom`), where `⟨x, y⟩ = inv_K(x ∪ y)` is
CFT_clean's duality pairing `TateCohomology.dualityPairing` at the local formation module
(`ClassFieldTheory.toMul_nakayamaTateProfinite_apply_of_nonpos`). -/
-- blueprint: thm:duality-naturality
theorem toMul_tateNakayamaDuality_apply_of_nonpos (A : Rep ℤ G_K) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : ContinuousCohomology.IsDiscrete A) {i : ℤ} (hi : i ≤ 0)
    (x : ContinuousCohomology.tateProfinite ((Rep.ihom A).obj (unitsRep K)) i)
    (y : ContinuousCohomology.tateProfinite A (2 - i)) :
    letI := ClassFieldTheory.aSideTopology A (2 - i)
    (tateNakayamaDuality K A hA i x).toMul (Multiplicative.ofAdd y) =
      ContinuousCohomology.qCircleHom (Multiplicative.ofAdd
        (TateCohomology.dualityPairing A (unitsRep K) (formationModule K) (isDiscrete_unitsRep K) i
          hi x y)) := by
  rw [tateNakayamaDuality]
  exact ClassFieldTheory.toMul_nakayamaTateProfinite_apply_of_nonpos A (unitsRep K) hA
    (formationModule K) (isDiscrete_unitsRep K) hi x y

/-- **Local Tate–Nakayama duality is the adjoint of the duality pairing, in degree `1`**: for a
finitely generated `ℤ`-free discrete `G_K`-module `A` and `i = 1`, `LocalField.tateNakayamaDuality`
sends `x ∈ Ĥⁱ(G_K, Hom(A, C_K))` to the character `y ↦ ⟨x, y⟩` of `Ĥ²⁻ⁱ(G_K, A)`, read in
`Circle`, where `⟨x, y⟩ = inv_K(x ∪ y)` is CFT_clean's duality pairing
`TateCohomology.dualityPairing₁` at the local formation module, with `x` and `y` read in degree `1`
through `eqToHom` (`ClassFieldTheory.toMul_nakayamaTateProfinite_apply_of_eq_one`). -/
-- blueprint: thm:duality-naturality
theorem toMul_tateNakayamaDuality_apply_of_eq_one (A : Rep ℤ G_K) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : ContinuousCohomology.IsDiscrete A) {i : ℤ} (hi : i = 1)
    (x : ContinuousCohomology.tateProfinite ((Rep.ihom A).obj (unitsRep K)) i)
    (y : ContinuousCohomology.tateProfinite A (2 - i)) :
    letI := ClassFieldTheory.aSideTopology A (2 - i)
    (tateNakayamaDuality K A hA i x).toMul (Multiplicative.ofAdd y) =
      ContinuousCohomology.qCircleHom (Multiplicative.ofAdd
        (TateCohomology.dualityPairing₁ A (unitsRep K) (formationModule K) (isDiscrete_unitsRep K)
          ((eqToHom (congrArg (ContinuousCohomology.tateProfinite (cartierDual K A)) hi)).hom x)
          ((eqToHom (congrArg (ContinuousCohomology.tateProfinite A)
            (show 2 - i = 1 by omega))).hom y))) := by
  rw [tateNakayamaDuality]
  exact ClassFieldTheory.toMul_nakayamaTateProfinite_apply_of_eq_one A (unitsRep K) hA
    (formationModule K) (isDiscrete_unitsRep K) hi x y

/-- **Local Tate–Nakayama duality is the adjoint of the duality pairing, in degrees `i ≥ 2`**: for
a finitely generated `ℤ`-free discrete `G_K`-module `A`, `LocalField.tateNakayamaDuality` sends
`x ∈ Ĥⁱ(G_K, Hom(A, C_K))` to the character `y ↦ ⟨x, y⟩` of `Ĥ²⁻ⁱ(G_K, A)`, read in `Circle`,
where `⟨x, y⟩ = inv_K(x ∪ y)` is CFT_clean's duality pairing `TateCohomology.dualityPairing₂` at
the local formation module (`ClassFieldTheory.toMul_nakayamaTateProfinite_apply_of_two_le`). -/
-- blueprint: thm:duality-naturality
theorem toMul_tateNakayamaDuality_apply_of_two_le (A : Rep ℤ G_K) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : ContinuousCohomology.IsDiscrete A) {i : ℤ} (hi : 2 ≤ i)
    (x : ContinuousCohomology.tateProfinite ((Rep.ihom A).obj (unitsRep K)) i)
    (y : ContinuousCohomology.tateProfinite A (2 - i)) :
    letI := ClassFieldTheory.aSideTopology A (2 - i)
    (tateNakayamaDuality K A hA i x).toMul (Multiplicative.ofAdd y) =
      ContinuousCohomology.qCircleHom (Multiplicative.ofAdd
        (TateCohomology.dualityPairing₂ A (unitsRep K) (formationModule K) (isDiscrete_unitsRep K) i
          hi x y)) := by
  rw [tateNakayamaDuality]
  exact ClassFieldTheory.toMul_nakayamaTateProfinite_apply_of_two_le A (unitsRep K) hA
    (formationModule K) (isDiscrete_unitsRep K) hi x y

/-- **Local Tate–Nakayama duality is natural in the module.** For a map `f : L → M` of finitely
generated `ℤ`-free discrete `G_K`-modules, `x ∈ Ĥⁱ(G_K, Hom(M, C_K))` and `y ∈ Ĥ²⁻ⁱ(G_K, L)`, the
character `LocalField.tateNakayamaDuality` of `x` at `f_* y` is the character of `f^* x` at `y`,
where `f^* : Hom(M, C_K) → Hom(L, C_K)` is precomposition with `f`
(`TateCohomology.ihomPrecomp`). Both characters are values of CFT_clean's duality pairing
(`LocalField.toMul_tateNakayamaDuality_apply_of_nonpos` and its variants for `i = 1` and `i ≥ 2`),
which is natural in the module (`TateCohomology.dualityPairing_tateProfiniteMap` and its
variants). -/
-- blueprint: thm:duality-naturality
theorem tateNakayamaDuality_naturality {L M : Rep ℤ G_K} [Module.Finite ℤ L] [Module.Free ℤ L]
    [Module.Finite ℤ M] [Module.Free ℤ M] (hL : ContinuousCohomology.IsDiscrete L)
    (hM : ContinuousCohomology.IsDiscrete M) (f : L ⟶ M) (i : ℤ)
    (x : ContinuousCohomology.tateProfinite ((Rep.ihom M).obj (unitsRep K)) i)
    (y : ContinuousCohomology.tateProfinite L (2 - i)) :
    letI := ClassFieldTheory.aSideTopology L (2 - i)
    letI := ClassFieldTheory.aSideTopology M (2 - i)
    (tateNakayamaDuality K M hM i x).toMul
        (Multiplicative.ofAdd ((ContinuousCohomology.tateProfiniteMap L M f (2 - i)).hom y)) =
      (tateNakayamaDuality K L hL i
          ((ContinuousCohomology.tateProfiniteMap _ _
            (TateCohomology.ihomPrecomp f (unitsRep K)) i).hom x)).toMul
        (Multiplicative.ofAdd y) := by
  rcases le_or_gt i 0 with h0 | h0
  · rw [toMul_tateNakayamaDuality_apply_of_nonpos K M hM h0,
      toMul_tateNakayamaDuality_apply_of_nonpos K L hL h0,
      TateCohomology.dualityPairing_tateProfiniteMap]
  rcases eq_or_lt_of_le (show 1 ≤ i by omega) with h1 | h1
  · rw [toMul_tateNakayamaDuality_apply_of_eq_one K M hM h1.symm,
      toMul_tateNakayamaDuality_apply_of_eq_one K L hL h1.symm,
      ← ContinuousCohomology.tateProfiniteMap_hom_eqToHom_hom (h := by omega),
      TateCohomology.dualityPairing₁_tateProfiniteMap,
      ← ContinuousCohomology.tateProfiniteMap_hom_eqToHom_hom (h := h1.symm)]
  · have h2 : 2 ≤ i := by omega
    rw [toMul_tateNakayamaDuality_apply_of_two_le K M hM h2,
      toMul_tateNakayamaDuality_apply_of_two_le K L hL h2,
      TateCohomology.dualityPairing₂_tateProfiniteMap]

/-- **The local Tate pairing and Tate–Nakayama duality are compatible.** For a map `g : L → A`
from a finitely generated `ℤ`-free discrete `G_K`-module to a finite one, there is a sign
`ε = ±1` such that for all `x ∈ Ĥⁱ(G_K, A')` and `y ∈ Ĥ²⁻ⁱ(G_K, L)`, `ε` times the local Tate
pairing of `x` with `g_* y`, read in `Circle` through `ℚ/ℤ ↪ Circle`, is the character
`LocalField.tateNakayamaDuality` of `g^* x` at `y`, where `g^* : A' = Hom(A, C_K) → Hom(L, C_K)` is
precomposition with `g` (`TateCohomology.ihomPrecomp`). The sign `ε = 1` works: the local Tate
pairing is CFT_clean's duality pairing of `A` (`LocalField.localTatePairing_of_nonpos` and its
variants), the character is the duality pairing of `L`
(`LocalField.toMul_tateNakayamaDuality_apply_of_nonpos` and its variants), and the duality
pairing is natural in the module (`TateCohomology.dualityPairing_tateProfiniteMap` and its
variants). -/
-- blueprint: thm:duality-naturality
theorem localTatePairing_naturality {L A : Rep ℤ G_K} [Module.Finite ℤ L] [Module.Free ℤ L]
    (hL : ContinuousCohomology.IsDiscrete L) [Finite A] (g : L ⟶ A) (i : ℤ) :
    letI := ClassFieldTheory.aSideTopology L (2 - i)
    ∃ ε : ℤˣ, ∀ (x : ContinuousCohomology.tateProfinite (cartierDual K A) i)
      (y : ContinuousCohomology.tateProfinite L (2 - i)),
      ContinuousCohomology.qCircleHom (Multiplicative.ofAdd ((ε : ℤ) •
          localTatePairing K A i x ((ContinuousCohomology.tateProfiniteMap L A g (2 - i)).hom y))) =
        (tateNakayamaDuality K L hL i
            ((ContinuousCohomology.tateProfiniteMap _ _
              (TateCohomology.ihomPrecomp g (unitsRep K)) i).hom x)).toMul
          (Multiplicative.ofAdd y) := by
  refine ⟨1, fun x y => ?_⟩
  rw [Units.val_one, one_smul]
  rcases le_or_gt i 0 with h0 | h0
  · rw [localTatePairing_of_nonpos K A h0, toMul_tateNakayamaDuality_apply_of_nonpos K L hL h0,
      TateCohomology.dualityPairing_tateProfiniteMap]
  rcases eq_or_lt_of_le (show 1 ≤ i by omega) with h1 | h1
  · rw [localTatePairing_of_eq_one K A h1.symm,
      toMul_tateNakayamaDuality_apply_of_eq_one K L hL h1.symm,
      ← ContinuousCohomology.tateProfiniteMap_hom_eqToHom_hom (h := by omega),
      TateCohomology.dualityPairing₁_tateProfiniteMap,
      ← ContinuousCohomology.tateProfiniteMap_hom_eqToHom_hom (h := h1.symm)]
  · have h2 : 2 ≤ i := by omega
    rw [localTatePairing_of_two_le K A h2, toMul_tateNakayamaDuality_apply_of_two_le K L hL h2,
      TateCohomology.dualityPairing₂_tateProfiniteMap]

/-- **The local Tate pairing and Tate–Nakayama duality are compatible with the connecting maps**,
in degrees `i ≥ 2`. Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence of `G_K`-modules fixed
by an open normal subgroup `U₀` (hence discrete), with `X₁` finitely generated and `ℤ`-free, `X₂`
finitely generated and `X₃` finite, whose Cartier dual `0 → X₃' → X₂' → X₁' → 0`
(`TateCohomology.ihomShortComplex`) is short exact
(`SeparableClosure.shortExact_ihomShortComplex_unitsRep`). There is a sign `ε = ±1` such that for
all `x ∈ Ĥⁱ⁻¹(G_K, X₁')` and `y ∈ Ĥ²⁻ⁱ(G_K, X₃)`, `ε` times the local Tate pairing of `δ'x` with
`y`, read in `Circle`, is the character `LocalField.tateNakayamaDuality` of `x` at `δy`. Here
`δ' : Ĥⁱ⁻¹(G_K, X₁') → Ĥⁱ(G_K, X₃')` is the connecting map of the Cartier dual sequence
(`ContinuousCohomology.tateProfiniteδPosDisc`, defined in positive degrees) and
`δ : Ĥ²⁻ⁱ(G_K, X₃) → Ĥ³⁻ⁱ(G_K, X₁)` that of the sequence itself
(`ContinuousCohomology.tateProfiniteδ`), with the degrees `i - 1 + 1 = i` and
`2 - i + 1 = 2 - (i - 1)` identified. It is the graded Leibniz rule for the cup product and the
connecting maps (`TateCohomology.dualityPairing₂_tateProfiniteδPosDisc`), which gives the sign
`ε = (-1)ⁱ`; the character is the duality pairing of `X₁` in degree `i - 1`, through the
both-positive cup product for `i = 2` and the swapped one for `i ≥ 3`. -/
-- blueprint: thm:duality-naturality
theorem localTatePairing_connecting (S : ShortComplex (Rep ℤ G_K)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Free ℤ S.X₁] [Module.Finite ℤ S.X₂] [Finite S.X₃]
    (U₀ : OpenNormalSubgroup G_K) (h₁ : ContinuousCohomology.IsFixedBy S.X₁ (U₀ : Subgroup G_K))
    (h₂ : ContinuousCohomology.IsFixedBy S.X₂ (U₀ : Subgroup G_K))
    (h₃ : ContinuousCohomology.IsFixedBy S.X₃ (U₀ : Subgroup G_K))
    (hS' : (TateCohomology.ihomShortComplex S (unitsRep K)).ShortExact) (i : ℤ) (hi : 2 ≤ i) :
    letI := ClassFieldTheory.aSideTopology S.X₁ (2 - (i - 1))
    ∃ ε : ℤˣ, ∀ (x : ContinuousCohomology.tateProfinite ((Rep.ihom S.X₁).obj (unitsRep K)) (i - 1))
      (y : ContinuousCohomology.tateProfinite S.X₃ (2 - i)),
      ContinuousCohomology.qCircleHom (Multiplicative.ofAdd ((ε : ℤ) •
          localTatePairing K S.X₃ i
            ((eqToHom (congrArg (ContinuousCohomology.tateProfinite (cartierDual K S.X₃))
                (show i - 1 + 1 = i by ring))).hom
              ((ContinuousCohomology.tateProfiniteδPosDisc
                  (TateCohomology.ihomShortComplex S (unitsRep K)) hS'
                  (TateCohomology.isDiscrete_homRep S.X₃ (unitsRep K)
                    (TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₃)
                    (isDiscrete_unitsRep K))
                  (TateCohomology.isDiscrete_homRep S.X₂ (unitsRep K)
                    (TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₂)
                    (isDiscrete_unitsRep K))
                  (TateCohomology.isDiscrete_homRep S.X₁ (unitsRep K)
                    (TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₁)
                    (isDiscrete_unitsRep K))
                  (i - 1) (by omega)).hom x)) y)) =
        (tateNakayamaDuality K S.X₁ (TateCohomology.isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₁)
            (i - 1) x).toMul
          (Multiplicative.ofAdd
            ((eqToHom (congrArg (ContinuousCohomology.tateProfinite S.X₁)
                (show 2 - i + 1 = 2 - (i - 1) by ring))).hom
              ((ContinuousCohomology.tateProfiniteδ S hS U₀ h₁ h₂ h₃ (2 - i)).hom y))) := by
  refine ⟨(-1) ^ i.natAbs, fun x y => ?_⟩
  have hε : (((-1 : ℤˣ) ^ i.natAbs : ℤˣ) : ℤ) * (-1 : ℤ) ^ i.natAbs = 1 := by
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_pow, neg_one_mul, neg_neg,
      one_pow]
  rw [localTatePairing_of_two_le K S.X₃ hi]
  rcases eq_or_lt_of_le hi with h2 | h3
  · -- `i = 2`: the right-hand side is the degree-`1` duality pairing of `X₁`
    obtain ⟨cup, hcup⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
      (TateCohomology.homRep S.X₁ (unitsRep K)) S.X₁ (unitsRep K)
      (TateCohomology.evalPairingHomRep S.X₁ (unitsRep K)) (i - 1) (2 - (i - 1)) (by omega)
      (by omega)
    rw [TateCohomology.dualityPairing₂_tateProfiniteδPosDisc S hS (unitsRep K) (formationModule K)
        (isDiscrete_unitsRep K) U₀ h₁ h₂ h₃ hS' _ _ _ i hi cup hcup x y,
      toMul_tateNakayamaDuality_apply_of_eq_one K S.X₁ _ (show i - 1 = 1 by omega),
      TateCohomology.dualityPairing₁_eqToHom_hom_eq_invG _ _ _ _ (by omega) (by omega) cup hcup,
      smul_smul, hε, one_smul]
  · -- `i ≥ 3`: the right-hand side is the duality pairing of `X₁` in degree `i - 1 ≥ 2`
    rw [TateCohomology.dualityPairing₂_tateProfiniteδPosDisc S hS (unitsRep K) (formationModule K)
        (isDiscrete_unitsRep K) U₀ h₁ h₂ h₃ hS' _ _ _ i hi _
        (TateCohomology.isProfiniteEvalCupPairing_profiniteCupSwapped _ _ _ _ (i - 1)
          (2 - (i - 1)) (by omega) (by omega) (by omega)) x y,
      toMul_tateNakayamaDuality_apply_of_two_le K S.X₁ _ (show 2 ≤ i - 1 by omega),
      TateCohomology.dualityPairing₂_apply, smul_smul, hε, one_smul]

/-! ### Perfectness of the local Tate pairing -/

/-- **Local Tate duality is the adjoint of the local Tate pairing**: `LocalField.localTateDuality`
sends `x ∈ Ĥⁱ(G_K, A')` to the character `y ↦ inv_K(x ∪ y)` of `Ĥ²⁻ⁱ(G_K, A)`, the local Tate
pairing (`LocalField.localTatePairing`) read in `Circle` through `ℚ/ℤ ↪ Circle`
(`ContinuousCohomology.qCircleHom`). -/
-- blueprint: def:local-tate-duality
theorem localTateDuality_apply (A : Rep ℤ G_K) [Finite A] (hA : ContinuousCohomology.IsDiscrete A)
    [NeZero (Nat.card A : K)] (i : ℤ)
    (x : ContinuousCohomology.tateProfinite (cartierDual K A) i)
    (y : ContinuousCohomology.tateProfinite A (2 - i)) :
    letI : TopologicalSpace (ContinuousCohomology.tateProfinite A (2 - i)) := ⊥
    (localTateDuality K A hA i x).toMul (Multiplicative.ofAdd y) =
      ContinuousCohomology.qCircleHom (Multiplicative.ofAdd (localTatePairing K A i x y)) :=
  sorry

/-- **The local Tate pairing is perfect** (Neukirch–Schmidt–Wingberg VII 7.2.6): for `A` a finite
discrete `G_K`-module whose order is nonzero in `K` and `i ∈ ℤ`, both adjoints of the local Tate
pairing `Ĥⁱ(G_K, A') × Ĥ²⁻ⁱ(G_K, A) → ℚ/ℤ` are bijective: every homomorphism
`Ĥ²⁻ⁱ(G_K, A) → ℚ/ℤ` is `⟨x, -⟩` for exactly one `x ∈ Ĥⁱ(G_K, A')`, and every homomorphism
`Ĥⁱ(G_K, A') → ℚ/ℤ` is `⟨-, y⟩` for exactly one `y ∈ Ĥ²⁻ⁱ(G_K, A)`. The first adjoint is
`LocalField.localTateDuality` (`LocalField.localTateDuality_apply`), as every character of a
finite group takes values in `ℚ/ℤ ⊆ Circle`; the second follows by counting, both groups being
finite. -/
-- blueprint: def:local-tate-duality
theorem localTatePairing_perfect (A : Rep ℤ G_K) [Finite A] (hA : ContinuousCohomology.IsDiscrete A)
    [NeZero (Nat.card A : K)] (i : ℤ) :
    Function.Bijective (localTatePairing K A i) ∧
      Function.Bijective (localTatePairing K A i).flip :=
  sorry

end LocalField
