/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.DoubleDual
public import LocalClassFieldTheory.TateDuality.Effacement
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

This file proves it (blueprint chapter `chap:poitou-tate`, Stage 4). The route is a dévissage from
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
* the five lemma on the resulting ladder makes the local Tate pairing perfect in degrees `i ≥ 2`
  (`LocalField.bijective_localTatePairing_of_shortExact`,
  `LocalField.bijective_localTatePairing_of_two_le`), both groups vanish in degrees `i < 0`
  (`LocalField.bijective_localTatePairing_of_neg`), and the degrees `1` and `0` follow, in this
  order, by effacement with finite modules (`TateDuality.Effacement`,
  `LocalField.injective_localTatePairing_flip_of_bijective`, with the graded Leibniz rule at the
  seam `LocalField.localTatePairing_tateProfiniteδ_add`) and counting through the double Cartier
  dual `A ≅ A''` (`TateDuality.DoubleDual`): `LocalField.bijective_localTatePairing`, node
  `thm:local-tate-duality`;
* the headline isomorphism `LocalField.localTateDuality` is the pairing followed by the
  identification of the characters into `ℚ/ℤ` with the continuous characters into the circle
  group (`LocalField.localTateDuality_apply`), and both adjoints of the pairing are bijective
  (`LocalField.localTatePairing_perfect`, node `def:local-tate-duality`).

## Main definitions

* `LocalField.freeResolutionZFree`: a short exact sequence `0 → L₁ → L₀ → A → 0` with `L₀`, `L₁`
  finitely generated, `ℤ`-free and discrete.
* `LocalField.localTateDuality`: the topological isomorphism `Ĥⁱ(G_K, A') ≅ Ĥ²⁻ⁱ(G_K, A)^∨`.

## Main statements

* `LocalField.bijective_localTatePairing`: the local Tate pairing `x ↦ ⟨x, -⟩` is a bijection
  `Ĥⁱ(G_K, A') → Hom(Ĥ²⁻ⁱ(G_K, A), ℚ/ℤ)`, in every degree.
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
neither. So the ladder runs in degrees `i ≥ 2` only. The squares of the module maps and with the
local Tate pairing hold in every degree and commute on the nose (the sign of
`LocalField.localTatePairing_naturality` is `1`), and the connecting square commutes up to the
sign `(-1)ⁱ` of the graded Leibniz rule; the chase of the ladder is done on elements, the signs
being absorbed in the preimages.

The degrees `0` and `1` are reached from degree `2` without that sequence. For `i ∈ {0, 1}`, a
class `y ∈ Ĥ²⁻ⁱ(G_K, A)` orthogonal to `Ĥⁱ(G_K, A')` is killed by an embedding of `A` into a finite
discrete module `B` (`ContinuousCohomology.exists_mono_tateProfiniteMap_eq_zero`), so it is `δc`
for the sequence `0 → A → B → C → 0` of finite modules, whose Tate sequence and that of its
(short exact) Cartier dual are CFT_clean's in every degree; the Leibniz rule at the seam and the
perfectness in degree `i + 1` for `B` and `C` give `y = 0`. So the second adjoint is injective,
the first surjective, and a count of orders makes it bijective: `#Ĥ¹(A) ≤ #Ĥ¹(A')` for every `A`
and `#Ĥ¹(A'') = #Ĥ¹(A)` (`LocalField.isIso_cartierDualDual`) in degree `1`, and
`#Ĥ⁰(A') = #Ĥ²(A'') = #Ĥ²(A)` from degree `2` for `A'` in degree `0`.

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

omit [TotallyDisconnectedSpace G] in
/-- **The dual Tate sequence is exact at `Ĥᵏ(G, X₁)^∨`, for `k = j + 1`**:
`ContinuousCohomology.tateProfiniteLES_dual_exact_left` with the target degree `j + 1` of the
connecting map `δ : Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)` read in any degree `k = j + 1`, through `eqToHom`.
-/
-- blueprint: thm:local-tate-duality
theorem tateProfiniteLES_dual_exact_left_of_eq (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G) (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j k : ℤ)
    (hjk : j + 1 = k) :
    letI := ClassFieldTheory.aSideTopology S.X₁ k
    letI := ClassFieldTheory.aSideTopology S.X₂ k
    ∀ χ : PontryaginDual (Multiplicative (tateProfinite S.X₁ k)),
      (∀ x, χ (Multiplicative.ofAdd ((eqToHom (congrArg (tateProfinite S.X₁) hjk)).hom
          ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ j).hom x))) = 1) →
        ∃ ψ : PontryaginDual (Multiplicative (tateProfinite S.X₂ k)),
          ∀ y, χ (Multiplicative.ofAdd y) =
            ψ (Multiplicative.ofAdd ((tateProfiniteMap S.X₁ S.X₂ S.f k).hom y)) := by
  subst hjk
  intro χ hχ
  exact tateProfiniteLES_dual_exact_left S hS U₀ h₁ h₂ h₃ j χ (by simpa using hχ)

/-- **The dual Tate sequence is exact at `Ĥʲ(G, X₃)^∨`, with `δ` read in degree `k = j + 1`**:
`ContinuousCohomology.tateProfiniteLES_dual_exact_right` with the connecting map
`δ : Ĥʲ(G, X₃) → Ĥʲ⁺¹(G, X₁)` followed by the identification of `Ĥʲ⁺¹(G, X₁)` with
`Ĥᵏ(G, X₁)`. -/
-- blueprint: thm:local-tate-duality
theorem tateProfiniteLES_dual_exact_right_of_eq (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G) (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (j k : ℤ)
    (hjk : j + 1 = k) :
    letI := ClassFieldTheory.aSideTopology S.X₃ j
    letI := ClassFieldTheory.aSideTopology S.X₁ k
    ∀ χ : PontryaginDual (Multiplicative (tateProfinite S.X₃ j)),
      (∀ x, χ (Multiplicative.ofAdd ((tateProfiniteMap S.X₂ S.X₃ S.g j).hom x)) = 1) →
        ∃ ψ : PontryaginDual (Multiplicative (tateProfinite S.X₁ k)),
          ∀ y, χ (Multiplicative.ofAdd y) =
            ψ (Multiplicative.ofAdd ((eqToHom (congrArg (tateProfinite S.X₁) hjk)).hom
              ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ j).hom y))) := by
  subst hjk
  intro χ hχ
  simpa using tateProfiniteLES_dual_exact_right S hS U₀ h₁ h₂ h₃ j χ hχ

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

section LocalTateDuality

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

/-! ### Local Tate duality for finite modules -/

/-- **The local Tate pairing is natural in the module**: for a map `g : L → A` of finite
`G_K`-modules, `x ∈ Ĥⁱ(G_K, A')` and `y ∈ Ĥ²⁻ⁱ(G_K, L)`, `⟨x, g_* y⟩_A = ⟨g^* x, y⟩_L`, where
`g^* : A' = Hom(A, C_K) → L' = Hom(L, C_K)` is precomposition with `g`
(`TateCohomology.ihomPrecomp`). The local Tate pairing is CFT_clean's duality pairing
(`LocalField.localTatePairing_of_nonpos` and its variants), which is natural in the module
(`TateCohomology.dualityPairing_tateProfiniteMap` and its variants). -/
-- blueprint: thm:local-tate-duality
theorem localTatePairing_tateProfiniteMap {L A : Rep ℤ G_K} [Finite L] [Finite A] (g : L ⟶ A)
    (i : ℤ) (x : ContinuousCohomology.tateProfinite (cartierDual K A) i)
    (y : ContinuousCohomology.tateProfinite L (2 - i)) :
    localTatePairing K A i x ((ContinuousCohomology.tateProfiniteMap L A g (2 - i)).hom y) =
      localTatePairing K L i
        ((ContinuousCohomology.tateProfiniteMap _ _ (TateCohomology.ihomPrecomp g (unitsRep K))
          i).hom x) y := by
  rcases le_or_gt i 0 with h0 | h0
  · rw [localTatePairing_of_nonpos K A h0, localTatePairing_of_nonpos K L h0,
      TateCohomology.dualityPairing_tateProfiniteMap]
  rcases eq_or_lt_of_le (show 1 ≤ i by omega) with h1 | h1
  · rw [localTatePairing_of_eq_one K A h1.symm, localTatePairing_of_eq_one K L h1.symm,
      ← ContinuousCohomology.tateProfiniteMap_hom_eqToHom_hom (h := by omega),
      TateCohomology.dualityPairing₁_tateProfiniteMap,
      ← ContinuousCohomology.tateProfiniteMap_hom_eqToHom_hom (h := h1.symm)]
  · have h2 : 2 ≤ i := by omega
    rw [localTatePairing_of_two_le K A h2, localTatePairing_of_two_le K L h2,
      TateCohomology.dualityPairing₂_tateProfiniteMap]

/-- Two identifications of equal objects of `ModuleCat ℤ`, one after the other, are one. -/
private theorem eqToHom_hom_eqToHom_hom {X Y Z : ModuleCat.{0} ℤ} (h₁ : X = Y) (h₂ : Y = Z)
    (x : X) : (eqToHom h₂).hom ((eqToHom h₁).hom x) = (eqToHom (h₁.trans h₂)).hom x := by
  rw [← ModuleCat.comp_apply, eqToHom_trans]

open MonoidalCategory in
/-- **The local Tate pairing and the connecting maps of finite modules, in degrees `0` and `1`.**
Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence of `G_K`-modules fixed by an open normal
subgroup `U_T`, with `X₁` and `X₃` finite, whose Cartier dual `0 → X₃' → X₂' → X₁' → 0`
(`TateCohomology.ihomShortComplex`) is short exact and fixed by an open normal subgroup `U_S`.
For `i ∈ {0, 1}`, `x ∈ Ĥⁱ(G_K, X₁')` and `c ∈ Ĥ¹⁻ⁱ(G_K, X₃)`,
`⟨δ'x, c⟩_{X₃} + (-1)ⁱ ⟨x, δc⟩_{X₁} = 0`, where `δ' : Ĥⁱ(G_K, X₁') → Ĥⁱ⁺¹(G_K, X₃')` and
`δ : Ĥ¹⁻ⁱ(G_K, X₃) → Ĥ²⁻ⁱ(G_K, X₁)` are the connecting maps of the two sequences
(`ContinuousCohomology.tateProfiniteδ`, defined in every degree for modules with a common
trivialising subgroup); `c` is taken in degree `2 - i - 1`, and the degrees
`2 - i - 1 = 2 - (i + 1)` and `2 - i - 1 + 1 = 2 - i` are identified. For `i = 0` the connecting
map `δ'` is at the seam `Ĥ⁰ → Ĥ¹`, for `i = 1` the connecting map `δ` is.

It is CFT_clean's two-sided graded Leibniz rule `ContinuousCohomology.profiniteCup_delta_both`
for the evaluation pairings (whose compatibilities are the naturality of evaluation,
`groupCohomology.evalPairing_pre`), pushed through the invariant map: the local Tate pairing of
`X₁` in degree `i` is the cup product of degrees `(i, 2 - i)` and that of `X₃` in degree `i + 1`
the one of degrees `(i + 1, 1 - i)`. -/
-- blueprint: thm:local-tate-duality
theorem localTatePairing_tateProfiniteδ_add (T : ShortComplex (Rep ℤ G_K)) (hT : T.ShortExact)
    [Finite T.X₁] [Finite T.X₃] (UT : OpenNormalSubgroup G_K)
    (hT₁ : ContinuousCohomology.IsFixedBy T.X₁ (UT : Subgroup G_K))
    (hT₂ : ContinuousCohomology.IsFixedBy T.X₂ (UT : Subgroup G_K))
    (hT₃ : ContinuousCohomology.IsFixedBy T.X₃ (UT : Subgroup G_K))
    (hS : (TateCohomology.ihomShortComplex T (unitsRep K)).ShortExact)
    (US : OpenNormalSubgroup G_K)
    (hS₁ : ContinuousCohomology.IsFixedBy (TateCohomology.ihomShortComplex T (unitsRep K)).X₁
      (US : Subgroup G_K))
    (hS₂ : ContinuousCohomology.IsFixedBy (TateCohomology.ihomShortComplex T (unitsRep K)).X₂
      (US : Subgroup G_K))
    (hS₃ : ContinuousCohomology.IsFixedBy (TateCohomology.ihomShortComplex T (unitsRep K)).X₃
      (US : Subgroup G_K))
    (i : ℤ) (hi : i = 0 ∨ i = 1)
    (x : ContinuousCohomology.tateProfinite (cartierDual K T.X₁) i)
    (c : ContinuousCohomology.tateProfinite T.X₃ (2 - i - 1)) :
    localTatePairing K T.X₃ (i + 1)
        ((ContinuousCohomology.tateProfiniteδ (TateCohomology.ihomShortComplex T (unitsRep K)) hS
          US hS₁ hS₂ hS₃ i).hom x)
        ((eqToHom (congrArg (ContinuousCohomology.tateProfinite T.X₃)
          (show 2 - i - 1 = 2 - (i + 1) by ring))).hom c) +
      ((-1 : ℤ) ^ i.natAbs) • localTatePairing K T.X₁ i x
        ((eqToHom (congrArg (ContinuousCohomology.tateProfinite T.X₁)
          (show 2 - i - 1 + 1 = 2 - i by ring))).hom
          ((ContinuousCohomology.tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (2 - i - 1)).hom c)) = 0 := by
  -- the evaluation pairing of `X₂` kills `Hom(X₃, C_K) ⊗ X₁`
  have hann : MonoidalCategory.tensorHom ((MonoidalClosed.pre T.g).app (unitsRep K)) T.f ≫
      groupCohomology.evalPairing T.X₂ (unitsRep K) = 0 := by
    rw [← Category.id_comp ((MonoidalClosed.pre T.g).app (unitsRep K)), ← Category.comp_id T.f,
      ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
      ← groupCohomology.evalPairing_pre, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, T.zero,
      MonoidalCategory.id_tensorHom, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]
  -- the graded Leibniz rule, for any evaluation cup products of the right degrees
  have key := fun (cupRight : ContinuousCohomology.tateProfinite
      (TateCohomology.homRep T.X₃ (unitsRep K)) (i + 1) ⊗
        ContinuousCohomology.tateProfinite T.X₃ (2 - i - 1) ⟶
          ContinuousCohomology.tateProfinite (unitsRep K) ((i + 1) + (2 - i - 1)))
    (cupLeft : ContinuousCohomology.tateProfinite (TateCohomology.homRep T.X₁ (unitsRep K)) i ⊗
      ContinuousCohomology.tateProfinite T.X₁ (2 - i) ⟶
        ContinuousCohomology.tateProfinite (unitsRep K) (i + (2 - i)))
    (hcupRight : ContinuousCohomology.IsProfiniteEvalCupPairing
      (TateCohomology.homRep T.X₃ (unitsRep K)) T.X₃ (unitsRep K)
      (TateCohomology.evalPairingHomRep T.X₃ (unitsRep K)) (i + 1) (2 - i - 1) cupRight)
    (hcupLeft : ContinuousCohomology.IsProfiniteEvalCupPairing
      (TateCohomology.homRep T.X₁ (unitsRep K)) T.X₁ (unitsRep K)
      (groupCohomology.evalPairing T.X₁ (unitsRep K)) i (2 - i) cupLeft) =>
    ContinuousCohomology.profiniteCup_delta_both (TateCohomology.ihomShortComplex T (unitsRep K))
      T hS hT (unitsRep K) (groupCohomology.evalPairing T.X₂ (unitsRep K))
      (TateCohomology.evalPairingHomRep T.X₃ (unitsRep K))
      (groupCohomology.evalPairing T.X₁ (unitsRep K)) hann
      (groupCohomology.evalPairing_pre (unitsRep K) T.f)
      (groupCohomology.evalPairing_pre (unitsRep K) T.g).symm US hS₁ hS₂ hS₃ UT hT₁ hT₂ hT₃
      i (2 - i) (by ring) cupRight cupLeft hcupRight hcupLeft x c
  rcases hi with rfl | rfl
  · -- `i = 0`: the degree-`1` pairing of `X₃` and the degree-`0` pairing of `X₁`
    obtain ⟨cupR, hcupR⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
      (TateCohomology.homRep T.X₃ (unitsRep K)) T.X₃ (unitsRep K)
      (TateCohomology.evalPairingHomRep T.X₃ (unitsRep K)) (0 + 1) (2 - 0 - 1) (by norm_num)
      (by norm_num)
    have hL := Classical.choose_spec (ContinuousCohomology.exists_profiniteCupPairing
      (TateCohomology.homRep T.X₁ (unitsRep K)) T.X₁ (unitsRep K)
      (groupCohomology.evalPairing T.X₁ (unitsRep K)) 0 (2 - 0) le_rfl (by norm_num)
      (by norm_num))
    have h := congrArg (fun z => TateCohomology.invG (unitsRep K) (formationModule K)
      (isDiscrete_unitsRep K) ((eqToHom (congrArg (ContinuousCohomology.tateProfinite (unitsRep K))
        (show (0 : ℤ) + (2 - 0) = 2 by norm_num))).hom z))
      (key cupR _ hcupR ⟨fun _ _ _ => hL, fun hp => absurd hp (by norm_num),
        fun hp => absurd hp (by norm_num)⟩)
    simp only [map_add, map_zsmul, map_zero, eqToHom_hom_eqToHom_hom] at h
    rw [localTatePairing_of_eq_one K T.X₃ (show (0 : ℤ) + 1 = 1 by norm_num),
      localTatePairing_of_nonpos K T.X₁ le_rfl, TateCohomology.dualityPairing_apply,
      eqToHom_hom_eqToHom_hom, TateCohomology.dualityPairing₁_eqToHom_hom_eq_invG _ _ _ _
        (by norm_num) (by norm_num) cupR hcupR]
    rw [← h]
    congr 1
  · -- `i = 1`: the degree-`2` pairing of `X₃` and the degree-`1` pairing of `X₁`
    obtain ⟨cupL, hcupL⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairingBothPos
      (TateCohomology.homRep T.X₁ (unitsRep K)) T.X₁ (unitsRep K)
      (TateCohomology.evalPairingHomRep T.X₁ (unitsRep K)) 1 (2 - 1) le_rfl (by norm_num)
    have h := congrArg (fun z => TateCohomology.invG (unitsRep K) (formationModule K)
      (isDiscrete_unitsRep K) ((eqToHom (congrArg (ContinuousCohomology.tateProfinite (unitsRep K))
        (show (1 : ℤ) + (2 - 1) = 2 by norm_num))).hom z))
      (key _ cupL (TateCohomology.isProfiniteEvalCupPairing_profiniteCupSwapped
        (TateCohomology.homRep T.X₃ (unitsRep K)) T.X₃ (unitsRep K)
        (TateCohomology.evalPairingHomRep T.X₃ (unitsRep K)) (1 + 1) (2 - 1 - 1)
        (by norm_num) (by norm_num) (by norm_num)) hcupL)
    rw [ContinuousCohomology.profiniteCupSwapped_hom_tmul_eq_eqToHom_hom _ _ _ _ rfl
        (show (2 : ℤ) - 1 - 1 = 2 - (1 + 1) by norm_num) _ _ _ (by norm_num) (by norm_num)
        (by norm_num)] at h
    simp only [map_add, map_zsmul, map_zero, eqToHom_refl, ModuleCat.id_apply] at h
    rw [localTatePairing_of_two_le K T.X₃ (show (2 : ℤ) ≤ 1 + 1 by norm_num),
      localTatePairing_of_eq_one K T.X₁ rfl, TateCohomology.dualityPairing₂_apply,
      TateCohomology.dualityPairing₁_eqToHom_hom_eq_invG _ _ _ _ (by norm_num) (by norm_num) cupL
        hcupL, ModuleCat.comp_apply, ModuleCat.comp_apply]
    simp only [eqToHom_refl, ModuleCat.id_apply]
    rw [← h]

section Bijectivity

open ContinuousCohomology TateCohomology ClassFieldTheory

/-- **Local Tate duality in degrees `i ≥ 2`, through a resolution**: let
`0 → X₁ → X₂ → X₃ → 0` be a short exact sequence of `G_K`-modules fixed by an open normal
subgroup `U₀`, with `X₁` and `X₂` finitely generated and `ℤ`-free and `X₃` finite of order nonzero
in `K`, whose Cartier dual `0 → X₃' → X₂' → X₁' → 0` is short exact. For `i ≥ 2` the local Tate
pairing `Ĥⁱ(G_K, X₃') → Hom(Ĥ²⁻ⁱ(G_K, X₃), ℚ/ℤ)` is bijective.

This is the five lemma on the ladder comparing the Tate sequence of the Cartier dual sequence in
degrees `i - 1` and `i`,
`Ĥⁱ⁻¹(X₂') → Ĥⁱ⁻¹(X₁') → Ĥⁱ(X₃') → Ĥⁱ(X₂') → Ĥⁱ(X₁')`
(exact by CFT_clean's positive-degree Tate sequence of discrete modules,
`ContinuousCohomology.tateProfiniteLES_exact₁_pos_general` and
`ContinuousCohomology.tateProfiniteLES_exact₂_pos_general`), with the Pontryagin dual of the Tate
sequence `Ĥ²⁻ⁱ(X₁) → Ĥ²⁻ⁱ(X₂) → Ĥ²⁻ⁱ(X₃) → Ĥ³⁻ⁱ(X₁) → Ĥ³⁻ⁱ(X₂)` (exact,
`ContinuousCohomology.tateProfiniteLES_dual_exact_left_of_eq` and
`ContinuousCohomology.tateProfiniteLES_dual_exact_right_of_eq`). The rungs at `X₁` and `X₂` are
local Tate–Nakayama duality (`LocalField.tateNakayamaDuality`), bijective, the rung at `X₃` is the
local Tate pairing, and the squares commute up to signs
(`LocalField.tateNakayamaDuality_naturality`, `LocalField.localTatePairing_naturality`,
`LocalField.localTatePairing_connecting`). The chase is
done on elements, the signs being absorbed in the preimages; the characters of the finite group
`Ĥ²⁻ⁱ(X₃)` are continuous, `Ĥ²⁻ⁱ(X₃)` being finite and Hausdorff, hence discrete, for
CFT_clean's topology. -/
-- blueprint: thm:local-tate-duality
theorem bijective_localTatePairing_of_shortExact (S : ShortComplex (Rep ℤ G_K))
    (hS : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Free ℤ S.X₁] [Module.Finite ℤ S.X₂]
    [Module.Free ℤ S.X₂] [Finite S.X₃] [NeZero (Nat.card S.X₃ : K)]
    (U₀ : OpenNormalSubgroup G_K) (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G_K))
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G_K)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G_K))
    (hS' : (ihomShortComplex S (unitsRep K)).ShortExact) {i : ℤ} (hi : 2 ≤ i) :
    Function.Bijective (localTatePairing K S.X₃ i) := by
  have hd₁ := isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₁
  have hd₂ := isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₂
  have hd₃ := isDiscrete_of_isFixedBy U₀.toOpenSubgroup h₃
  have hd₃' := isDiscrete_homRep S.X₃ (unitsRep K) hd₃ (isDiscrete_unitsRep K)
  have hd₂' := isDiscrete_homRep S.X₂ (unitsRep K) hd₂ (isDiscrete_unitsRep K)
  have hd₁' := isDiscrete_homRep S.X₁ (unitsRep K) hd₁ (isDiscrete_unitsRep K)
  -- the topologies of the Tate groups in the two rows
  let := aSideTopology S.X₁ (2 - (i - 1))
  let := aSideTopology S.X₂ (2 - (i - 1))
  let := aSideTopology S.X₁ (2 - i)
  let := aSideTopology S.X₂ (2 - i)
  let := aSideTopology S.X₃ (2 - i)
  let := homTateTopologyAll S.X₁ hd₁ (formationModule K) (i - 1)
  let := homTateTopologyAll S.X₂ hd₂ (formationModule K) (i - 1)
  let := homTateTopologyAll S.X₁ hd₁ (formationModule K) i
  let := homTateTopologyAll S.X₂ hd₂ (formationModule K) i
  -- the squares of the ladder that carry a sign
  obtain ⟨ε, hε⟩ := localTatePairing_naturality K hd₂ S.g i
  obtain ⟨ε', hε'⟩ := localTatePairing_connecting K S hS U₀ h₁ h₂ h₃ hS' i hi
  -- the composite `X₁ → X₂ → X₃` induces zero
  have hgf (y : tateProfinite S.X₁ (2 - i)) : (tateProfiniteMap S.X₂ S.X₃ S.g (2 - i)).hom
      ((tateProfiniteMap S.X₁ S.X₂ S.f (2 - i)).hom y) = 0 := by
    rw [← ModuleCat.comp_apply, ← tateProfiniteMap_comp, S.zero, tateProfiniteMap_zero_all]
    rfl
  constructor
  · -- injectivity: `⟨x, -⟩ = 0` gives `g^* x = 0`, so `x = δ' z`, and `θ(z)` kills the image of
    -- `δ`, so it comes from `X₂`, so `z` comes from `X₂'` and `x = 0`
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hv : (tateProfiniteMap _ _ (ihomPrecomp S.g (unitsRep K)) i).hom x = 0 := by
      apply (tateNakayamaDuality K S.X₂ hd₂ i).injective
      rw [map_zero]
      refine PontryaginDual.additive_ext fun y => ?_
      rw [← hε x y, hx, AddMonoidHom.zero_apply, smul_zero, ofAdd_zero, map_one, toMul_zero,
        PontryaginDual.one_apply]
    have hex := (ShortComplex.moduleCat_exact_iff _).mp
      (tateProfiniteLES_exact₁_pos_general _ hS' hd₃' hd₂' hd₁' (i - 1) (by omega))
    have hv' : (tateProfiniteMap (ihomShortComplex S (unitsRep K)).X₁
        (ihomShortComplex S (unitsRep K)).X₂ (ihomShortComplex S (unitsRep K)).f i).hom x = 0 := by
      rw [ihomShortComplex_f]
      exact hv
    have hw : (tateProfiniteMap _ _ (ihomShortComplex S (unitsRep K)).f (i - 1 + 1)).hom
        ((eqToHom (congrArg (tateProfinite (ihomShortComplex S (unitsRep K)).X₁)
          (show i = i - 1 + 1 by ring))).hom x) = 0 := by
      rw [tateProfiniteMap_hom_eqToHom_hom _ _ _ (show i = i - 1 + 1 by ring), hv', map_zero]
    obtain ⟨z, hz⟩ := hex _ hw
    have hxz : (eqToHom (congrArg (tateProfinite (cartierDual K S.X₃))
        (show i - 1 + 1 = i by ring))).hom ((tateProfiniteδPosDisc
          (ihomShortComplex S (unitsRep K)) hS' hd₃' hd₂' hd₁' (i - 1) (by omega)).hom z) = x := by
      have hz' : (tateProfiniteδPosDisc (ihomShortComplex S (unitsRep K)) hS' hd₃' hd₂' hd₁'
          (i - 1) (by omega)).hom z = (eqToHom (congrArg (tateProfinite
            (ihomShortComplex S (unitsRep K)).X₁) (show i = i - 1 + 1 by ring))).hom x := hz
      rw [hz', ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]
    have h3 (y : tateProfinite S.X₃ (2 - i)) :
        (tateNakayamaDuality K S.X₁ hd₁ (i - 1) z).toMul (Multiplicative.ofAdd
          ((eqToHom (congrArg (tateProfinite S.X₁) (show 2 - i + 1 = 2 - (i - 1) by ring))).hom
            ((tateProfiniteδ S hS U₀ h₁ h₂ h₃ (2 - i)).hom y))) = 1 := by
      rw [← hε' z y, hxz, hx, AddMonoidHom.zero_apply, smul_zero, ofAdd_zero, map_one]
    obtain ⟨ψ, hψ⟩ := tateProfiniteLES_dual_exact_left_of_eq S hS U₀ h₁ h₂ h₃ (2 - i) (2 - (i - 1))
      (by ring) (tateNakayamaDuality K S.X₁ hd₁ (i - 1) z).toMul h3
    set v₀ := (tateNakayamaDuality K S.X₂ hd₂ (i - 1)).symm (Additive.ofMul ψ) with hv₀
    have hzv : (tateProfiniteMap _ _ (ihomPrecomp S.f (unitsRep K)) (i - 1)).hom v₀ = z := by
      apply (tateNakayamaDuality K S.X₁ hd₁ (i - 1)).injective
      refine PontryaginDual.additive_ext fun w => ?_
      rw [← tateNakayamaDuality_naturality K hd₁ hd₂ S.f (i - 1) v₀ w, hv₀,
        ContinuousAddEquiv.apply_symm_apply, toMul_ofMul, ← hψ w]
    rw [← hxz, ← hzv]
    have h0 := tateProfiniteMap_comp_δPosDisc _ hS' hd₃' hd₂' hd₁' (i - 1) (by omega)
    rw [ihomShortComplex_g] at h0
    rw [← ModuleCat.comp_apply (tateProfiniteMap _ _ (ihomPrecomp S.f (unitsRep K)) (i - 1)),
      show tateProfiniteMap _ _ (ihomPrecomp S.f (unitsRep K)) (i - 1) ≫
        tateProfiniteδPosDisc (ihomShortComplex S (unitsRep K)) hS' hd₃' hd₂' hd₁' (i - 1)
          (by omega) = 0 from h0]
    simp
  · -- surjectivity: `φ ∘ g_*` is `θ(t)`, `t` dies in `X₁'` so `t = g^* x`, and `φ - ⟨εx, -⟩`
    -- kills the image of `g_*`, so it is `ψ ∘ δ = ±⟨δ' z, -⟩`
    intro φ
    have : Finite (tateProfinite S.X₃ (2 - i)) := finite_tateProfinite_of_finite K S.X₃ hd₃ (2 - i)
    have : T2Space (tateProfinite S.X₃ (2 - i)) :=
      ClassFieldTheory.t2Space_aSideTopology S.X₃ (by omega)
    have hφc : Continuous fun y : tateProfinite S.X₃ (2 - i) =>
        qCircleHom (Multiplicative.ofAdd (φ y)) := continuous_of_discreteTopology
    have hg₀ : Continuous (tateProfiniteMap S.X₂ S.X₃ S.g (2 - i)).hom :=
      continuous_tateProfiniteMap_aSideTopology S.X₂ S.X₃ S.g (by omega)
    let χ₀ : PontryaginDual (Multiplicative (tateProfinite S.X₂ (2 - i))) :=
      { toMonoidHom := qCircleHom.comp
          (φ.comp (tateProfiniteMap S.X₂ S.X₃ S.g (2 - i)).hom.toAddMonoidHom).toMultiplicative
        continuous_toFun := (hφc.comp hg₀).comp continuous_toAdd }
    have hχ₀ (y : tateProfinite S.X₂ (2 - i)) : χ₀ (Multiplicative.ofAdd y) =
        qCircleHom (Multiplicative.ofAdd (φ ((tateProfiniteMap S.X₂ S.X₃ S.g (2 - i)).hom y))) :=
      rfl
    set t := (tateNakayamaDuality K S.X₂ hd₂ i).symm (Additive.ofMul χ₀) with ht
    have htw : (tateProfiniteMap _ _ (ihomPrecomp S.f (unitsRep K)) i).hom t = 0 := by
      apply (tateNakayamaDuality K S.X₁ hd₁ i).injective
      rw [map_zero]
      refine PontryaginDual.additive_ext fun y₁ => ?_
      rw [← tateNakayamaDuality_naturality K hd₁ hd₂ S.f i t y₁, ht,
        ContinuousAddEquiv.apply_symm_apply, toMul_ofMul, toMul_zero, PontryaginDual.one_apply,
        hχ₀, hgf, map_zero, ofAdd_zero, map_one]
    obtain ⟨x, hx'⟩ : ∃ x : tateProfinite (cartierDual K S.X₃) i,
        (tateProfiniteMap _ _ (ihomPrecomp S.g (unitsRep K)) i).hom x = t := by
      have htw' : (tateProfiniteMap _ _ (ihomShortComplex S (unitsRep K)).g i).hom t = 0 := by
        rw [ihomShortComplex_g]
        exact htw
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp
        (tateProfiniteLES_exact₂_pos_general _ hS' hd₃' hd₂' hd₁' i (by omega)) t htw'
      refine ⟨x, ?_⟩
      have : (tateProfiniteMap _ _ (ihomShortComplex S (unitsRep K)).f i).hom x = t := hx
      rwa [ihomShortComplex_f] at this
    have hφx (y₀ : tateProfinite S.X₂ (2 - i)) :
        localTatePairing K S.X₃ i ((ε : ℤ) • x) ((tateProfiniteMap S.X₂ S.X₃ S.g (2 - i)).hom y₀) =
          φ ((tateProfiniteMap S.X₂ S.X₃ S.g (2 - i)).hom y₀) := by
      have h := hε x y₀
      rw [hx', ht, ContinuousAddEquiv.apply_symm_apply, toMul_ofMul] at h
      rw [map_zsmul, AddMonoidHom.smul_apply]
      exact Multiplicative.ofAdd.injective (qCircleHom_injective h)
    let φ₂ := φ - localTatePairing K S.X₃ i ((ε : ℤ) • x)
    let χ₂ : PontryaginDual (Multiplicative (tateProfinite S.X₃ (2 - i))) :=
      { toMonoidHom := qCircleHom.comp φ₂.toMultiplicative
        continuous_toFun := continuous_of_discreteTopology }
    have hχ₂ (y : tateProfinite S.X₃ (2 - i)) :
        χ₂ (Multiplicative.ofAdd y) = qCircleHom (Multiplicative.ofAdd (φ₂ y)) := rfl
    obtain ⟨ψ, hψ⟩ := tateProfiniteLES_dual_exact_right_of_eq S hS U₀ h₁ h₂ h₃ (2 - i)
      (2 - (i - 1)) (by ring) χ₂ (fun y₀ => by
        rw [hχ₂, AddMonoidHom.sub_apply, hφx, sub_self, ofAdd_zero, map_one])
    set z := (tateNakayamaDuality K S.X₁ hd₁ (i - 1)).symm (Additive.ofMul ψ) with hz
    refine ⟨(ε : ℤ) • x + (ε' : ℤ) • (eqToHom (congrArg (tateProfinite (cartierDual K S.X₃))
      (show i - 1 + 1 = i by ring))).hom ((tateProfiniteδPosDisc (ihomShortComplex S (unitsRep K))
        hS' hd₃' hd₂' hd₁' (i - 1) (by omega)).hom z), AddMonoidHom.ext fun y => ?_⟩
    have hθz : (tateNakayamaDuality K S.X₁ hd₁ (i - 1) z).toMul = ψ := by
      rw [hz, ContinuousAddEquiv.apply_symm_apply, toMul_ofMul]
    have h := hε' z y
    rw [hθz, ← hψ y] at h
    have h' := Multiplicative.ofAdd.injective (qCircleHom_injective h)
    simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply] at h' ⊢
    rw [h']
    simp [φ₂]

/-- **Local Tate duality in degrees `i ≥ 2`**: for `A` a finite discrete `G_K`-module whose order is
nonzero in `K`, the local Tate pairing `Ĥⁱ(G_K, A') → Hom(Ĥ²⁻ⁱ(G_K, A), ℚ/ℤ)` is bijective. This is
`LocalField.bijective_localTatePairing_of_shortExact` for the free resolution
`0 → L₁ → L₀ → A → 0` (`LocalField.freeResolutionZFree`), whose Cartier dual is short exact
(`SeparableClosure.shortExact_ihomShortComplex_unitsRep`). -/
-- blueprint: thm:local-tate-duality
theorem bijective_localTatePairing_of_two_le (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A)
    [NeZero (Nat.card A : K)] {i : ℤ} (hi : 2 ≤ i) :
    Function.Bijective (localTatePairing K A i) := by
  obtain ⟨U₀, h₁, h₂, h₃⟩ := exists_isFixedBy_freeResolutionZFree K A hA
  have key : ∀ [Finite (freeResolutionZFree K A hA).X₃],
      Function.Bijective (localTatePairing K (freeResolutionZFree K A hA).X₃ i) :=
    bijective_localTatePairing_of_shortExact K (freeResolutionZFree K A hA)
      (freeResolutionZFree_shortExact K A hA) U₀ h₁ h₂ h₃
      (SeparableClosure.shortExact_ihomShortComplex_unitsRep K _
        (freeResolutionZFree_shortExact K A hA)) hi
  -- transport along `X₃ = A`
  exact Eq.ndrec (motive := fun X : Rep ℤ G_K => ∀ [Finite X],
    Function.Bijective (localTatePairing K X i)) key (freeResolutionZFree_X₃ K A hA)

/-- **Local Tate duality in degrees `i < 0`**: both groups vanish, `Ĥⁱ(G_K, A')` because the
Cartier dual is finite and discrete and `i < 0` (`LocalField.isZero_tateProfinite_of_neg_of_finite`)
and `Ĥ²⁻ⁱ(G_K, A)` because `2 - i ≥ 3` and `cd(G_K) ≤ 2`
(`LocalField.isZero_tateProfinite_of_three_le`). -/
-- blueprint: thm:local-tate-duality
theorem bijective_localTatePairing_of_neg (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A) {i : ℤ}
    (hi : i < 0) : Function.Bijective (localTatePairing K A i) := by
  have : Subsingleton (tateProfinite (cartierDual K A) i) := ModuleCat.subsingleton_of_isZero
    (isZero_tateProfinite_of_neg_of_finite K (cartierDual K A) (isDiscrete_cartierDual K A hA) hi)
  have : Subsingleton (tateProfinite A (2 - i)) := ModuleCat.subsingleton_of_isZero
    (isZero_tateProfinite_of_three_le K A hA (by omega))
  refine ⟨fun x y _ => Subsingleton.elim x y, fun φ => ⟨0, AddMonoidHom.ext fun y => ?_⟩⟩
  simp [Subsingleton.elim y 0]

/-- **Effacement: local Tate duality in degree `j = i + 1` gives the injectivity of the second
adjoint in degree `i`**, for `i ∈ {0, 1}`. Suppose that for every finite discrete `X` of order
nonzero in `K` the local Tate pairing of `X` in degree `j = i + 1` is perfect. Let
`y ∈ Ĥ²⁻ⁱ(G_K, A)` with `⟨x, y⟩ = 0` for every `x ∈ Ĥⁱ(G_K, A')`. Embed `A` in a finite discrete
`B` killing `y` (`ContinuousCohomology.exists_mono_tateProfiniteMap_eq_zero`, degree `2 - i ≥ 1`),
with cokernel `C`: then `y = δc` for some `c ∈ Ĥ¹⁻ⁱ(G_K, C)`. By the graded Leibniz rule
(`LocalField.localTatePairing_tateProfiniteδ_add`) the character `⟨-, c⟩_C` of `Ĥʲ(G_K, C')` kills
the image of `δ' : Ĥⁱ(G_K, A') → Ĥʲ(G_K, C')`, which is the kernel of `Ĥʲ(G_K, C') → Ĥʲ(G_K, B')`;
so it is the restriction of a character of `Ĥʲ(G_K, B')`, which is `⟨-, b⟩_B` by the perfectness
for `B`. By naturality (`LocalField.localTatePairing_tateProfiniteMap`) and the perfectness for `C`,
`c` is the image of `b`, so `y = δc = 0`. -/
-- blueprint: thm:local-tate-duality
theorem injective_localTatePairing_flip_of_bijective (A : Rep ℤ G_K) [Finite A]
    (hA : IsDiscrete A) [NeZero (Nat.card A : K)] (i j : ℤ) (hi : i = 0 ∨ i = 1) (hj : j = i + 1)
    (h : ∀ (X : Rep ℤ G_K) [Finite X] [NeZero (Nat.card X : K)], IsDiscrete X →
      Function.Bijective (localTatePairing K X j)) :
    Function.Injective (localTatePairing K A i).flip := by
  subst hj
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have hy' (x : tateProfinite (cartierDual K A) i) : localTatePairing K A i x y = 0 :=
    DFunLike.congr_fun hy x
  -- efface `y` by a finite module `B`, and let `T : 0 → A → B → B/A → 0`
  obtain ⟨B, ε, hε, hBfin, hBd, hBn, hεy⟩ :=
    exists_mono_tateProfiniteMap_eq_zero A hA (k := 2 - i) (by omega) y
  let T : ShortComplex (Rep ℤ G_K) :=
    ShortComplex.mk ε (Limits.cokernel.π ε) (Limits.cokernel.condition ε)
  have hT : T.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel ε)) hε inferInstance
  have hsurj : Function.Surjective (Limits.cokernel.π ε).hom :=
    (Rep.epi_iff_surjective _).1 inferInstance
  have : Finite T.X₁ := ‹Finite A›
  have : Finite T.X₂ := hBfin
  have : Finite T.X₃ := Finite.of_surjective _ hsurj
  have hd₃ : IsDiscrete T.X₃ := isDiscrete_of_surjective (Limits.cokernel.π ε) hsurj hBd
  have : NeZero (Nat.card T.X₂ : K) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne (Nat.card A : K)) hBn⟩
  have : NeZero (Nat.card T.X₃ : K) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne (Nat.card A : K)) fun c => by
      obtain ⟨b, rfl⟩ := hsurj c
      rw [← map_nsmul, hBn, map_zero]⟩
  have : Module.Finite ℤ T.X₁ := Module.Finite.of_finite
  have : Module.Finite ℤ T.X₂ := Module.Finite.of_finite
  have : Module.Finite ℤ T.X₃ := Module.Finite.of_finite
  obtain ⟨UT, hT₁, hT₂, hT₃⟩ := exists_trivializingSubgroup_int T hA hBd hd₃
  -- the Cartier dual `S : 0 → C' → B' → A' → 0`, short exact and finite
  have hS := SeparableClosure.shortExact_ihomShortComplex_unitsRep K T hT
  have : Finite (ihomShortComplex T (unitsRep K)).X₁ := finite_cartierDual K T.X₃
  have : Finite (ihomShortComplex T (unitsRep K)).X₂ := finite_cartierDual K T.X₂
  have : Finite (ihomShortComplex T (unitsRep K)).X₃ := finite_cartierDual K T.X₁
  have : Module.Finite ℤ (ihomShortComplex T (unitsRep K)).X₁ := Module.Finite.of_finite
  have : Module.Finite ℤ (ihomShortComplex T (unitsRep K)).X₂ := Module.Finite.of_finite
  have : Module.Finite ℤ (ihomShortComplex T (unitsRep K)).X₃ := Module.Finite.of_finite
  obtain ⟨US, hS₁, hS₂, hS₃⟩ := exists_trivializingSubgroup_int (ihomShortComplex T (unitsRep K))
    (isDiscrete_cartierDual K T.X₃ hd₃) (isDiscrete_cartierDual K T.X₂ hBd)
    (isDiscrete_cartierDual K T.X₁ hA)
  -- `y = δc`
  obtain ⟨c, hc⟩ := exists_tateProfiniteδ_eq_of_tateProfiniteMap_eq_zero T hT UT hT₁ hT₂ hT₃
    (2 - i - 1) ((eqToHom (congrArg (tateProfinite T.X₁) (show 2 - i = 2 - i - 1 + 1 by ring))).hom
      y) (by
      rw [tateProfiniteMap_hom_eqToHom_hom _ _ _ (show 2 - i = 2 - i - 1 + 1 by ring)]
      exact (congrArg _ hεy).trans (map_zero _))
  -- the character `⟨-, c⟩_C` kills the image of `δ'`
  have hL (x : tateProfinite (cartierDual K T.X₁) i) : localTatePairing K T.X₃ (i + 1)
      ((tateProfiniteδ (ihomShortComplex T (unitsRep K)) hS US hS₁ hS₂ hS₃ i).hom x)
      ((eqToHom (congrArg (tateProfinite T.X₃) (show 2 - i - 1 = 2 - (i + 1) by ring))).hom c) =
        0 := by
    have hδ := localTatePairing_tateProfiniteδ_add K T hT UT hT₁ hT₂ hT₃ hS US hS₁ hS₂ hS₃ i hi x c
    rwa [hc, eqToHom_hom_eqToHom_hom, eqToHom_refl, ModuleCat.id_apply,
      show localTatePairing K T.X₁ i x y = 0 from hy' x, smul_zero, add_zero] at hδ
  -- so it is the restriction of a character `ψ` of `Ĥʲ(G_K, B')`
  obtain ⟨ψ, hψ⟩ := QModZ.exists_comp_eq_of_ker_le
    (tateProfiniteMap _ _ (ihomShortComplex T (unitsRep K)).f (i + 1)).hom.toAddMonoidHom
    ((localTatePairing K T.X₃ (i + 1)).flip ((eqToHom (congrArg (tateProfinite T.X₃)
      (show 2 - i - 1 = 2 - (i + 1) by ring))).hom c)) (fun w hw => by
        rw [AddMonoidHom.mem_ker] at hw ⊢
        obtain ⟨x, rfl⟩ := exists_tateProfiniteδ_eq_of_tateProfiniteMap_eq_zero _ hS US hS₁ hS₂ hS₃
          i w hw
        exact hL x)
  -- which is `⟨-, b⟩_B`, and `c` is the image of `b`
  have := finite_tateProfinite_of_finite K T.X₂ hBd (2 - (i + 1))
  have := finite_tateProfinite_of_finite K (cartierDual K T.X₂) (isDiscrete_cartierDual K T.X₂ hBd)
    (i + 1)
  have := finite_tateProfinite_of_finite K T.X₃ hd₃ (2 - (i + 1))
  have := finite_tateProfinite_of_finite K (cartierDual K T.X₃) (isDiscrete_cartierDual K T.X₃ hd₃)
    (i + 1)
  obtain ⟨b, hb⟩ := (QModZ.bijective_flip_of_bijective _ (h T.X₂ hBd)).2 ψ
  have hcb : (eqToHom (congrArg (tateProfinite T.X₃) (show 2 - i - 1 = 2 - (i + 1) by ring))).hom
      c = (tateProfiniteMap T.X₂ T.X₃ T.g (2 - (i + 1))).hom b := by
    refine (QModZ.bijective_flip_of_bijective _ (h T.X₃ hd₃)).1 (AddMonoidHom.ext fun z => ?_)
    have h1 := DFunLike.congr_fun hψ z
    rw [← hb, ihomShortComplex_f] at h1
    rw [AddMonoidHom.flip_apply, AddMonoidHom.flip_apply,
      localTatePairing_tateProfiniteMap K T.g (i + 1) z b]
    exact h1.symm
  -- so `y = δc = 0`
  have hc' : c = (tateProfiniteMap T.X₂ T.X₃ T.g (2 - i - 1)).hom ((eqToHom (congrArg
      (tateProfinite T.X₂) (show 2 - (i + 1) = 2 - i - 1 by ring))).hom b) := by
    rw [tateProfiniteMap_hom_eqToHom_hom _ _ _ (show 2 - (i + 1) = 2 - i - 1 by ring), ← hcb,
      eqToHom_hom_eqToHom_hom, eqToHom_refl, ModuleCat.id_apply]
  have h0 : (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (2 - i - 1)).hom c = 0 := by
    rw [hc', ← ModuleCat.comp_apply, tateProfiniteMap_comp_tateProfiniteδ T hT UT hT₁ hT₂ hT₃]
    rfl
  rw [hc] at h0
  have h0' := congrArg (eqToHom (congrArg (tateProfinite T.X₁)
    (show 2 - i - 1 + 1 = 2 - i by ring))).hom h0
  rwa [eqToHom_hom_eqToHom_hom, eqToHom_refl, ModuleCat.id_apply, map_zero] at h0'

/-- **Local Tate duality: the local Tate pairing is perfect** (Neukirch–Schmidt–Wingberg VII
7.2.6), in the form of its first adjoint: for `A` a finite discrete `G_K`-module whose order is
nonzero in `K` and every `i ∈ ℤ`, the map `Ĥⁱ(G_K, A') → Hom(Ĥ²⁻ⁱ(G_K, A), ℚ/ℤ)`,
`x ↦ ⟨x, -⟩`, is bijective.

* `i < 0`: both groups vanish (`LocalField.bijective_localTatePairing_of_neg`).
* `i ≥ 2`: the five lemma on the free resolution
  (`LocalField.bijective_localTatePairing_of_two_le`).
* `i = 1`: the second adjoint is injective by effacement from degree `2`
  (`LocalField.injective_localTatePairing_flip_of_bijective`), so the first is surjective
  (`ClassFieldTheory.QModZ.surjective_of_injective_flip`). Then `#Ĥ¹(A) ≤ #Ĥ¹(A')` for every
  `A`, and applied to `A'`, `#Ĥ¹(A') ≤ #Ĥ¹(A'') = #Ĥ¹(A)` (`LocalField.isIso_cartierDualDual`); a
  surjection between finite groups of the same order is bijective.
* `i = 0`: the second adjoint is injective by effacement from degree `1`, so the first is
  surjective, and `#Ĥ⁰(A') = #Ĥ²(A'') = #Ĥ²(A)` by the degree-`2` case for `A'`. -/
-- blueprint: thm:local-tate-duality
theorem bijective_localTatePairing (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A)
    [NeZero (Nat.card A : K)] (i : ℤ) : Function.Bijective (localTatePairing K A i) := by
  -- degree `1`
  have hsurj₁ : ∀ (X : Rep ℤ G_K) [Finite X] [NeZero (Nat.card X : K)], IsDiscrete X →
      Function.Surjective (localTatePairing K X 1) := by
    intro X _ _ hX
    have := finite_tateProfinite_of_finite K X hX (2 - 1)
    exact QModZ.surjective_of_injective_flip _
      (injective_localTatePairing_flip_of_bijective K X hX 1 2 (Or.inr rfl) (by norm_num)
        fun Y _ _ hY => bijective_localTatePairing_of_two_le K Y hY le_rfl)
  have h₁ : ∀ (X : Rep ℤ G_K) [Finite X] [NeZero (Nat.card X : K)], IsDiscrete X →
      Function.Bijective (localTatePairing K X 1) := by
    intro X _ _ hX
    have hX' := isDiscrete_cartierDual K X hX
    have := finite_tateProfinite_of_finite K X hX (2 - 1)
    have := finite_tateProfinite_of_finite K (cartierDual K X) hX' 1
    have := finite_tateProfinite_of_finite K (cartierDual K X) hX' (2 - 1)
    have := finite_tateProfinite_of_finite K (cartierDual K (cartierDual K X))
      (isDiscrete_cartierDual K _ hX') 1
    refine QModZ.bijective_of_surjective_of_natCard_eq _ (hsurj₁ X hX) ?_
    have hle₁ : Nat.card (tateProfinite X (2 - 1)) ≤
        Nat.card (tateProfinite (cartierDual K X) 1) := by
      rw [← QModZ.natCard_addMonoidHom]
      exact Nat.card_le_card_of_surjective _ (hsurj₁ X hX)
    have hle₂ : Nat.card (tateProfinite (cartierDual K X) (2 - 1)) ≤
        Nat.card (tateProfinite (cartierDual K (cartierDual K X)) 1) := by
      rw [← QModZ.natCard_addMonoidHom]
      exact Nat.card_le_card_of_surjective _ (hsurj₁ (cartierDual K X) hX')
    rw [natCard_tateProfinite_cartierDual_cartierDual] at hle₂
    have e₁ : Nat.card (tateProfinite X (2 - 1)) = Nat.card (tateProfinite X 1) := by norm_num
    have e₂ : Nat.card (tateProfinite (cartierDual K X) (2 - 1)) =
        Nat.card (tateProfinite (cartierDual K X) 1) := by norm_num
    omega
  -- degree `0`
  have h₀ : Function.Bijective (localTatePairing K A 0) := by
    have hA' := isDiscrete_cartierDual K A hA
    have := finite_tateProfinite_of_finite K A hA (2 - 0)
    have := finite_tateProfinite_of_finite K (cartierDual K A) hA' 0
    have := finite_tateProfinite_of_finite K (cartierDual K A) hA' (2 - 2)
    refine QModZ.bijective_of_surjective_of_natCard_eq _ (QModZ.surjective_of_injective_flip _
      (injective_localTatePairing_flip_of_bijective K A hA 0 1 (Or.inl rfl) (by norm_num) h₁)) ?_
    have hc := Nat.card_eq_of_bijective _
      (bijective_localTatePairing_of_two_le K (cartierDual K A) hA' (le_refl 2))
    rw [QModZ.natCard_addMonoidHom, natCard_tateProfinite_cartierDual_cartierDual] at hc
    have e₁ : Nat.card (tateProfinite (cartierDual K A) (2 - 2)) =
        Nat.card (tateProfinite (cartierDual K A) 0) := by norm_num
    have e₂ : Nat.card (tateProfinite A (2 - 0)) = Nat.card (tateProfinite A 2) := by norm_num
    omega
  rcases lt_or_ge i 0 with hi | hi
  · exact bijective_localTatePairing_of_neg K A hA hi
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi2
  · exact h₀
  · exact h₁ A hA
  · exact bijective_localTatePairing_of_two_le K A hA hi2

end Bijectivity

end LocalTateDuality

/-! ### The local Tate duality isomorphism -/

/-- **Local Tate duality** (Neukirch–Schmidt–Wingberg VII 7.2.6): for `K` a nonarchimedean local
field, `A` a finite discrete `G_K`-module whose order is nonzero in `K` and `i ∈ ℤ`, a topological
isomorphism `Ĥⁱ(G_K, A') ≅ Ĥ²⁻ⁱ(G_K, A)^∨` from the Tate cohomology of the Cartier dual
`A' = Hom(A, C_K)` (`LocalField.cartierDual`) onto the Pontryagin dual of `Ĥ²⁻ⁱ(G_K, A)`. It is the
adjoint of the local Tate pairing (`LocalField.localTateDuality_apply`). Both groups are finite and
carry the discrete topology.

It is the local Tate pairing `x ↦ ⟨x, -⟩`, a bijection onto the characters
`Ĥ²⁻ⁱ(G_K, A) →+ ℚ/ℤ` (`LocalField.bijective_localTatePairing`), followed by CFT_clean's
identification of the characters of a finite discrete group into `ℚ/ℤ` with its continuous
characters into the circle group (`TateCohomology.algDualPontryaginEquiv`). It is continuous, its
source being discrete, and so is its inverse, the Pontryagin dual of a finite discrete group being
finite (`PontryaginDual.finite_of_finite`) and Hausdorff, hence discrete. -/
-- blueprint: thm:local-tate-duality
noncomputable def localTateDuality [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) [NeZero (Nat.card A : K)] (i : ℤ) :
    letI : TopologicalSpace (ContinuousCohomology.tateProfinite (cartierDual K A) i) := ⊥
    letI : TopologicalSpace (ContinuousCohomology.tateProfinite A (2 - i)) := ⊥
    ContinuousAddEquiv (ContinuousCohomology.tateProfinite (cartierDual K A) i)
      (Additive (PontryaginDual (Multiplicative (ContinuousCohomology.tateProfinite A (2 - i))))) :=
  letI : TopologicalSpace (ContinuousCohomology.tateProfinite (cartierDual K A) i) := ⊥
  letI : TopologicalSpace (ContinuousCohomology.tateProfinite A (2 - i)) := ⊥
  haveI : DiscreteTopology (ContinuousCohomology.tateProfinite (cartierDual K A) i) := ⟨rfl⟩
  haveI : DiscreteTopology (ContinuousCohomology.tateProfinite A (2 - i)) := ⟨rfl⟩
  haveI := finite_tateProfinite_of_finite K A hA (2 - i)
  haveI := PontryaginDual.finite_of_finite (X := ContinuousCohomology.tateProfinite A (2 - i))
  { toAddEquiv := (AddEquiv.ofBijective (localTatePairing K A i)
      (bijective_localTatePairing K A hA i)).trans (TateCohomology.algDualPontryaginEquiv _)
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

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
      ContinuousCohomology.qCircleHom (Multiplicative.ofAdd (localTatePairing K A i x y)) := by
  let : TopologicalSpace (ContinuousCohomology.tateProfinite (cartierDual K A) i) := ⊥
  let : TopologicalSpace (ContinuousCohomology.tateProfinite A (2 - i)) := ⊥
  have : DiscreteTopology (ContinuousCohomology.tateProfinite A (2 - i)) := ⟨rfl⟩
  have := finite_tateProfinite_of_finite K A hA (2 - i)
  have h : (TateCohomology.algDualPontryaginEquiv _).symm (localTateDuality K A hA i x) =
      localTatePairing K A i x := by
    rw [localTateDuality, AddEquiv.symm_apply_eq]
    rfl
  rw [← TateCohomology.qCircleHom_algDualPontryaginEquiv_symm_apply, h]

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
      Function.Bijective (localTatePairing K A i).flip := by
  have := finite_tateProfinite_of_finite K A hA (2 - i)
  have := finite_tateProfinite_of_finite K (cartierDual K A) (isDiscrete_cartierDual K A hA) i
  exact ⟨bijective_localTatePairing K A hA i,
    ClassFieldTheory.QModZ.bijective_flip_of_bijective _ (bijective_localTatePairing K A hA i)⟩

end LocalField
