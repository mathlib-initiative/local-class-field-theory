/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Cyclotomic.RootsOfUnityRep
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The cyclotomic character on `μ_n`

For a field `K` with separable closure `Kˢᵉᵖ`, absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and `n`
nonzero in `K`, the field `Kˢᵉᵖ` contains exactly `n` distinct `n`-th roots of unity
(`SeparableClosure.hasEnoughRootsOfUnity`), so Mathlib's modular cyclotomic character
`modularCyclotomicCharacter Kˢᵉᵖ : (Kˢᵉᵖ ≃+* Kˢᵉᵖ) →* (ZMod n)ˣ` is defined; it sends `g` to the
unique `j` with `g ζ = ζ ^ j` for every `n`-th root of unity `ζ`.

This file states that the `G_K`-action on the `G_K`-module `μ_n = rootsOfUnityRep K n` (the
categorical kernel of the `n`-th power map on `C_K = (Kˢᵉᵖ)ˣ`, written additively) is
multiplication by the cyclotomic character: `g • ζ = χ(g) • ζ`. This identifies `μ_n` as the
Tate-twist coefficient module of local Tate duality, and is the hook for comparing it with the
`TopRep` model over `Field.absoluteGaloisGroup`.

## Main statements

* `SeparableClosure.cyclotomicCharacter_rootsOfUnityRep`: the action of `g : G_K` on
  `rootsOfUnityRep K n` is multiplication by `(modularCyclotomicCharacter Kˢᵉᵖ _ g).val`.

## Implementation notes

`μ_n` is an abstract categorical kernel in `Rep ℤ G_K`, so the statement is made on its elements,
written additively: multiplication by `j` is the `ℕ`-action `j • ζ` (multiplicatively `ζ ^ j`),
with `j = (χ g).val` the canonical representative in `[0, n)` of `χ(g) ∈ (ZMod n)ˣ`, as in
Mathlib's `modularCyclotomicCharacter.spec`. The cardinality hypothesis of
`modularCyclotomicCharacter` is discharged by `HasEnoughRootsOfUnity.natCard_rootsOfUnity`.

This file formalises the Stage 0 node `thm:cyclotomic-character-roots-of-unity-rep` of blueprint
chapter `chap:poitou-tate`.

## Tags

cyclotomic character, roots of unity, Galois module, Tate twist
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace SeparableClosure

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **The cyclotomic character on `μ_n`**: for `n` nonzero in `K`, the action of `g ∈ G_K` on the
`G_K`-module `μ_n = rootsOfUnityRep K n` is multiplication by the modular cyclotomic character
`χ(g) ∈ (ZMod n)ˣ` of `Kˢᵉᵖ`; additively, `g • ζ = (χ g).val • ζ` (multiplicatively
`g(ζ) = ζ ^ χ(g)`).

The proof is to transport Mathlib's characterisation `modularCyclotomicCharacter.spec`
(`g t = t ^ (χ g).val` for `t ∈ rootsOfUnity n Kˢᵉᵖ`) through the kernel inclusion
`μ_n ↪ C_K = (Kˢᵉᵖ)ˣ` (injective, `G_K`-equivariant), whose image consists of the `n`-th roots of
unity. -/
-- blueprint: thm:cyclotomic-character-roots-of-unity-rep
-- SCAFFOLD (pt-01): statement only; the proof is task `pt-20-cyclotomic-character`.
theorem cyclotomicCharacter_rootsOfUnityRep (n : ℕ) [NeZero n] [NeZero (n : K)] (g : G_K)
    (ζ : rootsOfUnityRep K n) :
    (rootsOfUnityRep K n).ρ g ζ =
      (modularCyclotomicCharacter (SeparableClosure K)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n) g : ZMod n).val •
        ζ := by
  sorry

end SeparableClosure
