/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Layers
public import LocalClassFieldTheory.Unramified.MaximalUnramified
public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteZeroInvLim

/-!
# The degree-zero Tate group of a finite Galois module

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and `A` a
finite discrete `G_K`-module, the degree-zero profinite Tate group `Ĥ⁰(G_K, A)` is the module of
invariants `A^{G_K}` (the ordinary `H⁰` of Neukirch–Schmidt–Wingberg's duality theorem), not a
proper quotient of it.

By definition `Ĥ⁰(G_K, A) = lim_V A^{G_K} / N_{G_K/V}(A^V)` over the open normal subgroups `V`,
along the deflation maps (`ContinuousCohomology.tateProfinite_zero_addEquiv_invLim`). For `A` finite
and discrete the norm groups `N_{G_K/V}(A^V)` vanish for `V` small: if `U` acts trivially on `A` and
`V ≤ U` has index `[U : V]` divisible by `#A` (such `V` exist, as `K` has unramified extensions of
every degree), then `N_{G_K/V} = N_{G_K/U} ∘ N_{U/V}` and `N_{U/V} = [U : V]` kills `A`. So the
inverse limit is `A^{G_K}` itself.

## Main definitions

* `LocalField.tateProfiniteZeroIso`: `Ĥ⁰(G_K, A) ≅ A^{G_K}` for `A` finite and discrete.

## Implementation notes

`A^{G_K}` is `(Rep.invariantsFunctor ℤ G_K).obj A`, the object CFT_clean also uses for the
invariants (`ContinuousCohomology.tateProfiniteZero_padic_addEquiv`). The degree-zero pin is needed
before the comparison of `ContinuousCohomology.tateProfinite` with continuous cohomology, which
covers the degrees `i ≥ 1` only.

The local-field instance arguments of `LocalField.tateProfiniteZeroIso` are binders of the
definition itself rather than section variables: a definition takes only the section variables
that its type or body mentions, and the statement is false without them (for `K` separably closed,
`G_K` is trivial and `Ĥ⁰(G_K, A) = 0`).

This file formalises the Stage 3 node `thm:tate-profinite-zero-invariants` of blueprint chapter
`chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §9, and
  Chapter VII, §2

## Tags

Tate cohomology, profinite group, invariants, universal norms, local field
-/

@[expose] public section

open CategoryTheory

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **The degree-zero Tate group of a finite module is its invariants**: for `K` a nonarchimedean
local field and `A` a finite discrete `G_K`-module, `Ĥ⁰(G_K, A) = tateProfinite A 0 ≅ A^{G_K}`.

`Ĥ⁰(G_K, A)` is the inverse limit of the quotients `A^{G_K} / N_{G_K/V}(A^V)` along deflation
(`ContinuousCohomology.tateProfinite_zero_addEquiv_invLim`), and the norm groups `N_{G_K/V}(A^V)`
vanish once `V` acts trivially on `A` with index in a trivialising `U` divisible by `#A`. -/
-- blueprint: thm:tate-profinite-zero-invariants
-- SCAFFOLD (pt-01): statement only; the construction is task `pt-30-tate-zero-invariants`.
noncomputable def tateProfiniteZeroIso [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) :
    ContinuousCohomology.tateProfinite A 0 ≅ (Rep.invariantsFunctor ℤ G_K).obj A := by
  sorry

end LocalField
