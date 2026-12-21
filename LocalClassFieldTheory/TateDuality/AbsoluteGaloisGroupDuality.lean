/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.ContCohomologyBridge
public import LocalClassFieldTheory.TateDuality.EulerPoincareWild
public import LocalClassFieldTheory.TateDuality.GaloisGroupBridge
public import LocalClassFieldTheory.TateDuality.GroupTransport
public import LocalClassFieldTheory.TateDuality.Perfectness
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha

/-!
# Local Tate duality over the absolute Galois group, in continuous cohomology

Local Tate duality (Neukirch–Schmidt–Wingberg VII 7.2.6, `LocalField.localTateDuality`) and the
local Euler–Poincaré formula (VII 7.3.1, `LocalField.localEulerPoincare`) are proved in this
development over `Rep ℤ G_K`, `G_K = Gal(Kˢᵉᵖ/K)`, with CFT_clean's `ℤ`-graded profinite Tate
cohomology. Mathlib's Tate–Shafarevich group `ContinuousCohomology.tateShafarevich`, with which
global Poitou–Tate duality (NSW VIII §6) is stated, lives over another trio: the absolute Galois
group `Field.absoluteGaloisGroup K = Aut(K̄/K)`, topological representations `TopRep ℤ _`, and
Mathlib's `ℕ`-graded `continuousCohomology`. This file restates both theorems there, for `K`
perfect (a nonarchimedean local field of characteristic `0`):

* the **Cartier dual** of a topological `Aut(K̄/K)`-module `A` is `A' = Hom(A, K̄ˣ)`
  (`LocalField.cartierDualSha`, with `K̄ˣ` the module `Field.absoluteGaloisGroup.unitsRep K`),
  with the discrete topology;
* the **local Tate pairing** `Hⁱ_cont(K, A') × H²⁻ⁱ_cont(K, A) → ℚ/ℤ`, `0 ≤ i ≤ 2`, is the
  local Tate pairing of `G_K` (`LocalField.localTatePairing`) read through the identifications of
  continuous cohomology with profinite Tate cohomology
  (`LocalField.continuousCohomologyShaIso`, `LocalField.continuousCohomologyCartierDualShaIso`):
  `LocalField.localTatePairingSha`;
* it is **perfect** (`LocalField.localTatePairingSha_perfect`), and its adjoint is a topological
  isomorphism `Hⁱ_cont(K, A') ≅ H²⁻ⁱ_cont(K, A)^∨` onto the Pontryagin dual
  (`LocalField.localTateDualitySha`, `LocalField.localTateDualitySha_apply`);
* the **Euler–Poincaré characteristic** `#H⁰_cont · #H²_cont / #H¹_cont` of `A` is `‖#A‖_K`
  (`LocalField.localEulerPoincare_sha`);
* for a field `F`, a family `f` of nonarchimedean local fields over `F` (the completions of a
  global field `F` at its finite places) and a finite discrete `Aut(F̄/F)`-module `A`, the local
  Tate pairing of the restriction of `A` to each `Aut(f v‾/f v)` is perfect
  (`LocalField.localTatePairingSha_res_perfect`): these restrictions are the modules whose
  continuous cohomology receives the localisation maps whose kernels define
  `ContinuousCohomology.tateShafarevich f A n`.

The bridge from `Aut(K̄/K)` to `G_K` is restriction to the separable closure
(`Field.absoluteGaloisGroupEquivGalSep`); a module `A` over `Aut(K̄/K)` becomes the `G_K`-module
`Field.absoluteGaloisGroup.resGalSep K A`, and its continuous cohomology the profinite Tate
cohomology of the latter (`LocalField.continuousCohomologyShaIso`, assembled from
`ContinuousCohomology.continuousCohomologyTransportDiscreteModel`,
`ContinuousCohomology.tateProfiniteContinuousCohomologyIso` and
`LocalField.tateProfiniteContinuousCohomologyZeroIso`). The Cartier dual of `A` becomes the
Cartier dual of the `G_K`-module (`LocalField.cartierDualShaResIso`): for `K` perfect, `K̄ = Kˢᵉᵖ`.

This file is the Stage 6 scaffold of the restatements (blueprint chapter `chap:poitou-tate`): the
statements are in place, their proofs are open (the `sorry`s of this file are the
blueprint-anchored frontier of the nodes named below).

## Main definitions

* `Field.absoluteGaloisGroup.unitsRep K`: the `Aut(K̄/K)`-module `K̄ˣ`.
* `Field.absoluteGaloisGroup.resGalSep K A`: a topological `Aut(K̄/K)`-module `A`, as a
  `G_K`-module, for `K` perfect.
* `LocalField.cartierDualSha K A`: the Cartier dual `Hom(A, K̄ˣ)`.
* `LocalField.continuousCohomologyShaIso K A hA n`: `Hⁿ_cont(K, A) ≅ Ĥⁿ(G_K, A)`.
* `LocalField.cartierDualShaResIso K A`: the Cartier dual of `A`, as a `G_K`-module, is the
  Cartier dual of the `G_K`-module `A`.
* `LocalField.continuousCohomologyCartierDualShaIso K A hA n`: `Hⁿ_cont(K, A') ≅ Ĥⁿ(G_K, A')`.
* `LocalField.localTatePairingSha K A hA i hi`: the local Tate pairing in continuous cohomology.
* `LocalField.localTateDualitySha K A hA i hi`: the topological isomorphism
  `Hⁱ_cont(K, A') ≅ H²⁻ⁱ_cont(K, A)^∨`.

## Main statements

* `LocalField.localTatePairingSha_perfect`: local Tate duality in continuous cohomology.
* `LocalField.localTateDualitySha_apply`: `LocalField.localTateDualitySha` is the adjoint of the
  local Tate pairing.
* `LocalField.localEulerPoincare_sha`: the local Euler–Poincaré formula in continuous cohomology.
* `LocalField.localTatePairingSha_res_perfect`: local Tate duality at the restrictions of a module
  over a field to its local fields, the objects of `ContinuousCohomology.tateShafarevich`.

## Implementation notes

The degrees are those of `continuousCohomology`, `ℕ`: the pairing is stated for `0 ≤ i ≤ 2`,
where both `i` and `2 - i` are degrees of continuous cohomology. In the other degrees of the
`ℤ`-graded `LocalField.localTateDuality` one side is a Tate group of negative degree, which has
no counterpart in `continuousCohomology`, and both groups vanish (`cd(G_K) ≤ 2`,
`LocalField.isZero_tateProfinite_of_three_le`, and the vanishing in negative degrees). Degree `0`
is ordinary `H⁰`, the invariants, as in Neukirch–Schmidt–Wingberg's statement: for a finite
module the degree-zero Tate group is the invariants (`LocalField.tateProfiniteZeroIso`).

The topologies are those of `continuousCohomology`: `LocalField.localTateDualitySha` is a
homeomorphism for the subquotient topologies of the continuous cochains, which are discrete
(`ContinuousCohomology.discreteTopology_continuousCohomology`), and its target is the Pontryagin
dual for that topology.

A finite discrete Galois module is a topological module `A` with `[Finite A]`,
`[DiscreteTopology A]` and open stabilisers (`ContinuousCohomology.IsDiscrete (TopRep.toRep A)`).
The order hypothesis `[NeZero (Nat.card A : K)]` is the one of `LocalField.localTateDuality`; the
pairing itself is defined without it.

The perfectness of `K` is the hypothesis of `Field.absoluteGaloisGroupEquivGalSep`, through which
the modules are moved to `G_K`. Both `Field.absoluteGaloisGroupEquivGalSep` and
`Field.absoluteGaloisGroupEquivGalSepGeneral` are restriction to the separable closure, so the
bridges, and with them the statements, extend to an imperfect `K` once the latter is proved. The
definitions take their instance arguments as binders of the definition itself rather than as
section variables, as `LocalField.localTatePairing` and `LocalField.localTateDuality` do: a
definition takes only the section variables its type or body mentions, and the type of
`LocalField.localTateDualitySha` mentions none of the local-field instances. The theorems take
them as section variables.

The modules are in `Type`, as are the `G_K`-modules of `LocalField.localTateDuality`: CFT_clean's
profinite Tate cohomology `ContinuousCohomology.tateProfinite` takes modules in the universe of
their coefficients `ℤ`. So the bridges are stated for `A : TopRep.{0} ℤ _`, and so is everything
built on them; `LocalField.localTateDualitySha` and `LocalField.localEulerPoincare_sha`, whose
types do not mention the bridges, write the universe. Mathlib's
`ContinuousCohomology.tateShafarevich` takes modules in every universe.

This file formalises the Stage 6 nodes `def:contcoh-sha-bridge`, `def:cartier-dual-sha`,
`def:local-tate-pairing-sha`, `thm:local-tate-duality-sha`, `thm:local-euler-poincare-sha` and
`cor:local-duality-sha-objects` of blueprint chapter `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §2–§3, and
  Chapter VIII, §6
* J. S. Milne, *Arithmetic Duality Theorems*, Chapter I, §2

## Tags

local Tate duality, Euler–Poincaré characteristic, absolute Galois group, continuous cohomology,
Tate–Shafarevich group, Poitou–Tate duality
-/

@[expose] public section

open CategoryTheory ContinuousCohomology

namespace Field.absoluteGaloisGroup

variable (K : Type) [Field K]

/-- `K̄ˣ`, written additively, as a `ℤ`-linear representation of the absolute Galois group
`Aut(K̄/K)` (Mathlib's `Rep.ofAlgebraAutOnUnits`). -/
-- blueprint: def:cartier-dual-sha
noncomputable abbrev unitsRep : Rep ℤ (absoluteGaloisGroup K) :=
  Rep.ofAlgebraAutOnUnits K (AlgebraicClosure K)

/-- A topological representation `A` of `Aut(K̄/K)`, for `K` perfect, as a representation of
`G_K = Gal(Kˢᵉᵖ/K)`: the module `A` on which `σ ∈ G_K` acts as its preimage under restriction
`Aut(K̄/K) ≃ₜ* G_K` (`Field.absoluteGaloisGroupEquivGalSep`). -/
-- blueprint: def:contcoh-sha-bridge
noncomputable abbrev resGalSep [PerfectField K] (A : TopRep ℤ (absoluteGaloisGroup K)) :
    Rep ℤ Gal(SeparableClosure K/K) :=
  Rep.res (absoluteGaloisGroupEquivGalSep K).symm.toMulEquiv.toMonoidHom (TopRep.toRep A)

end Field.absoluteGaloisGroup

namespace LocalField

variable (K : Type) [Field K]

/-! ### Continuous cohomology over `Aut(K̄/K)` is profinite Tate cohomology over `G_K` -/

/-- **Continuous cohomology of the absolute Galois group is profinite Tate cohomology of
`G_K`**: for `K` a perfect nonarchimedean local field and `A` a finite discrete
`Aut(K̄/K)`-module, `Hⁿ_cont(Aut(K̄/K), A) ≅ Ĥⁿ(G_K, A)` in every degree `n`, `A` being moved to
`G_K` by restriction (`Field.absoluteGaloisGroup.resGalSep`). It is the transport along
restriction (`ContinuousCohomology.continuousCohomologyTransportDiscreteModel`) followed by the
comparison of continuous cohomology with profinite Tate cohomology,
`ContinuousCohomology.tateProfiniteContinuousCohomologyIso` in degrees `n ≥ 1` and
`LocalField.tateProfiniteContinuousCohomologyZeroIso` in degree `0`. -/
-- blueprint: def:contcoh-sha-bridge
noncomputable def continuousCohomologyShaIso [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [PerfectField K] (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) :
    (n : ℕ) → ((forgetTopModuleCat ℤ).obj (continuousCohomology n A) ≅
      tateProfinite (Field.absoluteGaloisGroup.resGalSep K A) n)
  | 0 => (forgetTopModuleCat ℤ).mapIso
        (continuousCohomologyTransportDiscreteModel (Field.absoluteGaloisGroupEquivGalSep K) A 0) ≪≫
      (tateProfiniteContinuousCohomologyZeroIso K (Field.absoluteGaloisGroup.resGalSep K A)
        (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSep K).symm hA)).symm
  | n + 1 => (forgetTopModuleCat ℤ).mapIso
        (continuousCohomologyTransportDiscreteModel (Field.absoluteGaloisGroupEquivGalSep K) A
          (n + 1)) ≪≫
      (tateProfiniteContinuousCohomologyIso (Field.absoluteGaloisGroup.resGalSep K A)
        (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSep K).symm hA)
        ((n + 1 : ℕ) : ℤ) (by omega)).symm

/-! ### The Cartier dual -/

/-- The **Cartier dual** `A' = Hom(A, K̄ˣ)` of a topological `Aut(K̄/K)`-module `A`, with
`(σφ)(a) = σ φ(σ⁻¹ a)` (CFT_clean's `TateCohomology.homRep` of the underlying module and of
`K̄ˣ`), as a topological module with the discrete topology. -/
-- blueprint: def:cartier-dual-sha
noncomputable abbrev cartierDualSha (A : TopRep ℤ (Field.absoluteGaloisGroup K)) :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  discreteModel (TateCohomology.homRep (TopRep.toRep A) (Field.absoluteGaloisGroup.unitsRep K))

/-- The Cartier dual of a finite module is finite: a homomorphism from `A` to `K̄ˣ` lands in the
finite group of the roots of unity of order dividing `#A`. -/
-- blueprint: def:cartier-dual-sha
instance finite_cartierDualSha (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A] :
    Finite (cartierDualSha K A) :=
  sorry

/-- The Cartier dual of a finite discrete module is discrete: the stabiliser of `φ : A → K̄ˣ`
contains the stabilisers of the finitely many `a ∈ A` and `φ(a) ∈ K̄ˣ`, which are open. -/
-- blueprint: def:cartier-dual-sha
theorem isDiscrete_cartierDualSha (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    (hA : IsDiscrete (TopRep.toRep A)) : IsDiscrete (TopRep.toRep (cartierDualSha K A)) :=
  sorry

/-- **The Cartier dual over `Aut(K̄/K)` is the Cartier dual over `G_K`**: for `K` perfect, the
Cartier dual `Hom(A, K̄ˣ)` of a topological `Aut(K̄/K)`-module `A`, moved to `G_K`, is the Cartier
dual `Hom(A, (Kˢᵉᵖ)ˣ)` of the `G_K`-module `A` (`LocalField.cartierDual`): `K̄ = Kˢᵉᵖ`, and
`φ ↦ ι⁻¹ ∘ φ` for the inclusion `ι : Kˢᵉᵖ ⊆ K̄` is an isomorphism of `G_K`-modules
(`LocalField.cartierDualShaResIso_hom_apply`). -/
-- blueprint: def:cartier-dual-sha
noncomputable def cartierDualShaResIso [PerfectField K]
    (A : TopRep ℤ (Field.absoluteGaloisGroup K)) :
    Field.absoluteGaloisGroup.resGalSep K (cartierDualSha K A) ≅
      cartierDual K (Field.absoluteGaloisGroup.resGalSep K A) :=
  sorry

/-- `LocalField.cartierDualShaResIso` is composition with the inverse of the inclusion
`ι : (Kˢᵉᵖ)ˣ ⊆ K̄ˣ`: for `φ : A → K̄ˣ` and `a ∈ A`, `ι` of the image of `φ` at `a` is `φ(a)`. -/
-- blueprint: def:cartier-dual-sha
theorem cartierDualShaResIso_hom_apply [PerfectField K]
    (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    (φ : Field.absoluteGaloisGroup.resGalSep K (cartierDualSha K A)) (a : A) :
    Units.map (algebraMap (SeparableClosure K) (AlgebraicClosure K)).toMonoidHom
        (Additive.toMul (TateCohomology.homRepApply (Field.absoluteGaloisGroup.resGalSep K A)
          (SeparableClosure.unitsRep K) ((cartierDualShaResIso K A).hom.hom φ) a)) =
      Additive.toMul (TateCohomology.homRepApply (TopRep.toRep A)
        (Field.absoluteGaloisGroup.unitsRep K) φ a) :=
  sorry

/-- **Continuous cohomology of the Cartier dual is profinite Tate cohomology of the Cartier
dual**: for `K` a perfect nonarchimedean local field and `A` a finite discrete
`Aut(K̄/K)`-module, `Hⁿ_cont(Aut(K̄/K), A') ≅ Ĥⁿ(G_K, A')`, the second `A'` the Cartier dual of
the `G_K`-module `A`: `LocalField.continuousCohomologyShaIso` for the Cartier dual of `A`,
followed by `LocalField.cartierDualShaResIso`. -/
-- blueprint: def:cartier-dual-sha
noncomputable def continuousCohomologyCartierDualShaIso [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [PerfectField K] (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] (hA : IsDiscrete (TopRep.toRep A)) (n : ℕ) :
    (forgetTopModuleCat ℤ).obj (continuousCohomology n (cartierDualSha K A)) ≅
      tateProfinite (cartierDual K (Field.absoluteGaloisGroup.resGalSep K A)) n :=
  continuousCohomologyShaIso K (cartierDualSha K A) (isDiscrete_cartierDualSha K A hA) n ≪≫
    ClassFieldTheory.tateProfiniteMapIso (cartierDualShaResIso K A) n

/-! ### The local Tate pairing and local Tate duality -/

/-- The **local Tate pairing in continuous cohomology**: for `K` a perfect nonarchimedean local
field, `A` a finite discrete `Aut(K̄/K)`-module with Cartier dual `A'` and `0 ≤ i ≤ 2`, the
pairing `Hⁱ_cont(K, A') × H²⁻ⁱ_cont(K, A) → ℚ/ℤ`, `⟨x, y⟩ = inv_K(x ∪ y)`: the local Tate pairing
of `G_K` (`LocalField.localTatePairing`) read through the identifications of continuous
cohomology with profinite Tate cohomology (`LocalField.continuousCohomologyCartierDualShaIso`,
`LocalField.continuousCohomologyShaIso`). -/
-- blueprint: def:local-tate-pairing-sha
noncomputable def localTatePairingSha [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [PerfectField K] (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2) :
    continuousCohomology i (cartierDualSha K A) →+ continuousCohomology (2 - i) A →+
      ClassFieldTheory.QModZ :=
  ((localTatePairing K (Field.absoluteGaloisGroup.resGalSep K A) i).comp
      (continuousCohomologyCartierDualShaIso K A hA i).hom.hom.toAddMonoidHom).compl₂
    ((continuousCohomologyShaIso K A hA (2 - i)).hom ≫
      eqToHom (congrArg (tateProfinite (Field.absoluteGaloisGroup.resGalSep K A))
        (by omega))).hom.toAddMonoidHom

/-- **Local Tate duality in continuous cohomology, as an isomorphism**: for `K` a perfect
nonarchimedean local field, `A` a finite discrete `Aut(K̄/K)`-module whose order is nonzero in
`K`, with Cartier dual `A'`, and `0 ≤ i ≤ 2`, a topological isomorphism
`Hⁱ_cont(K, A') ≅ H²⁻ⁱ_cont(K, A)^∨` onto the Pontryagin dual, for the topologies of continuous
cohomology. It is the adjoint of the local Tate pairing (`LocalField.localTateDualitySha_apply`).
-/
-- blueprint: thm:local-tate-duality-sha
noncomputable def localTateDualitySha [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [PerfectField K]
    (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) [Finite A] [DiscreteTopology A]
    (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : K)] (i : ℕ) (hi : i ≤ 2) :
    continuousCohomology i (cartierDualSha K A) ≃ₜ+
      Additive (PontryaginDual (Multiplicative (continuousCohomology (2 - i) A))) :=
  sorry

section LocalTateDuality

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Local Tate duality in continuous cohomology** (Neukirch–Schmidt–Wingberg VII 7.2.6): for
`K` a perfect nonarchimedean local field, `A` a finite discrete `Aut(K̄/K)`-module whose order is
nonzero in `K`, with Cartier dual `A'`, and `0 ≤ i ≤ 2`, both adjoints of the local Tate pairing
`Hⁱ_cont(K, A') × H²⁻ⁱ_cont(K, A) → ℚ/ℤ` are bijective: every homomorphism
`H²⁻ⁱ_cont(K, A) → ℚ/ℤ` is `⟨x, -⟩` for exactly one `x`, and every homomorphism
`Hⁱ_cont(K, A') → ℚ/ℤ` is `⟨-, y⟩` for exactly one `y`. -/
-- blueprint: thm:local-tate-duality-sha
theorem localTatePairingSha_perfect [PerfectField K] (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : K)]
    (i : ℕ) (hi : i ≤ 2) :
    Function.Bijective (localTatePairingSha K A hA i hi) ∧
      Function.Bijective (localTatePairingSha K A hA i hi).flip :=
  sorry

/-- **Local Tate duality in continuous cohomology is the adjoint of the local Tate pairing**:
`LocalField.localTateDualitySha` sends `x ∈ Hⁱ_cont(K, A')` to the character `y ↦ ⟨x, y⟩` of
`H²⁻ⁱ_cont(K, A)`, the local Tate pairing `LocalField.localTatePairingSha` read in the circle group
through `ℚ/ℤ ↪ Circle` (`ContinuousCohomology.qCircleHom`). -/
-- blueprint: thm:local-tate-duality-sha
theorem localTateDualitySha_apply [PerfectField K] (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : K)]
    (i : ℕ) (hi : i ≤ 2) (x : continuousCohomology i (cartierDualSha K A))
    (y : continuousCohomology (2 - i) A) :
    (localTateDualitySha K A hA i hi x).toMul (Multiplicative.ofAdd y) =
      qCircleHom (Multiplicative.ofAdd (localTatePairingSha K A hA i hi x y)) :=
  sorry

/-! ### The local Euler–Poincaré characteristic -/

/-- **Tate's local Euler–Poincaré formula in continuous cohomology** (Neukirch–Schmidt–Wingberg
VII 7.3.1): for `K` a perfect nonarchimedean local field and `A` a finite discrete
`Aut(K̄/K)`-module whose order is nonzero in `K`,
`#H⁰_cont(K, A) · #H²_cont(K, A) / #H¹_cont(K, A) = ‖#A‖_K` (`LocalField.moduleNorm`). -/
-- blueprint: thm:local-euler-poincare-sha
theorem localEulerPoincare_sha [PerfectField K] (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : K)] :
    (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) : ℚ) /
      Nat.card (continuousCohomology 1 A) = moduleNorm K A :=
  sorry

end LocalTateDuality

/-! ### Local Tate duality at the objects of the Tate–Shafarevich group -/

/-- **Local Tate duality at the localisations of a Galois module**: for a field `F`, a family
`f : V → Type` of perfect nonarchimedean local fields over `F` (the completions of a global field
`F` of characteristic `0` at its finite places) and a finite discrete `Aut(F̄/F)`-module `A` whose
order is nonzero in `F`, the local Tate pairing of the restriction of `A` to each `Aut(f v‾/f v)`
along `Field.absoluteGaloisGroup.map (algebraMap F (f v))` is perfect, in every degree
`0 ≤ i ≤ 2`. These restrictions are the modules whose continuous cohomology receives the
localisation maps `Hⁿ_cont(F, A) → Hⁿ_cont(f v, A)` whose kernels define
`ContinuousCohomology.tateShafarevich f A n`. -/
-- blueprint: cor:local-duality-sha-objects
theorem localTatePairingSha_res_perfect {F : Type} [Field F] {V : Type*} (f : V → Type)
    [∀ v, Field (f v)] [∀ v, Algebra F (f v)] [∀ v, ValuativeRel (f v)]
    [∀ v, TopologicalSpace (f v)] [∀ v, IsNonarchimedeanLocalField (f v)]
    [∀ v, PerfectField (f v)] (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite A]
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) [NeZero (Nat.card A : F)] (v : V)
    (i : ℕ) (hi : i ≤ 2) :
    Function.Bijective (localTatePairingSha (f v)
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap F (f v)) :
          Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup F) A)
        (isDiscrete_toRep_res (Field.absoluteGaloisGroup.map (algebraMap F (f v))) hA) i hi) ∧
      Function.Bijective (localTatePairingSha (f v)
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap F (f v)) :
          Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup F) A)
        (isDiscrete_toRep_res (Field.absoluteGaloisGroup.map (algebraMap F (f v))) hA) i hi).flip :=
  sorry

end LocalField
