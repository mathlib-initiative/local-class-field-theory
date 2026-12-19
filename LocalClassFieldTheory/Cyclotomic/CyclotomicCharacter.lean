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

This file proves that the `G_K`-action on the `G_K`-module `μ_n = rootsOfUnityRep K n` (the
categorical kernel of the `n`-th power map on `C_K = (Kˢᵉᵖ)ˣ`, written additively) is
multiplication by the cyclotomic character: `g • ζ = χ(g) • ζ`. This identifies `μ_n` as the
Tate-twist coefficient module of local Tate duality, and is the hook for comparing it with the
`TopRep` model over `Field.absoluteGaloisGroup`.

## Main statements

* `SeparableClosure.unitsRep_ρ_apply_of_nsmul_eq_zero`: on the `n`-torsion of `C_K` (the `n`-th
  roots of unity), `g : G_K` acts as multiplication by `(modularCyclotomicCharacter Kˢᵉᵖ _ g).val`.
* `SeparableClosure.cyclotomicCharacter_rootsOfUnityRep`: the action of `g : G_K` on
  `rootsOfUnityRep K n` is multiplication by `(modularCyclotomicCharacter Kˢᵉᵖ _ g).val`.

## Implementation notes

`μ_n` is an abstract categorical kernel in `Rep ℤ G_K`, so the statement is made on its elements,
written additively: multiplication by `j` is the `ℕ`-action `j • ζ` (multiplicatively `ζ ^ j`),
with `j = (χ g).val` the canonical representative in `[0, n)` of `χ(g) ∈ (ZMod n)ˣ`, as in
Mathlib's `modularCyclotomicCharacter.spec`. The cardinality hypothesis of
`modularCyclotomicCharacter` is discharged by `HasEnoughRootsOfUnity.natCard_rootsOfUnity`.

The proof has two steps. On `C_K`, Mathlib's `modularCyclotomicCharacter.spec` is read on the
carrier of `unitsRep K` after rewriting `Rep.ofAlgebraAutOnUnits` and `Rep.ofMulDistribMulAction`
by their equation lemmas, which exposes the carrier `Additive (Kˢᵉᵖ)ˣ` of `Rep.of` reducibly
(`SeparableClosure.unitsRep_ρ_apply_of_nsmul_eq_zero`). The result is then pulled back to `μ_n`
along the inclusion `SeparableClosure.rootsOfUnityRepIncl`, which is injective, `G_K`-equivariant
and additive, and whose image is killed by `n`
(`SeparableClosure.rootsOfUnityRepIncl_hom_injective`,
`SeparableClosure.nsmul_rootsOfUnityRepIncl_hom_apply`).

This file formalises the Stage 0 node `thm:cyclotomic-character-roots-of-unity-rep` of blueprint
chapter `chap:poitou-tate`.

## Tags

cyclotomic character, roots of unity, Galois module, Tate twist
-/

@[expose] public section

namespace SeparableClosure

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **The cyclotomic character on the `n`-torsion of `C_K`**: for `n` nonzero in `K`, `g ∈ G_K`
acts on an element `x` of `C_K = (Kˢᵉᵖ)ˣ` (written additively) with `n • x = 0`, that is, on an
`n`-th root of unity, as multiplication by the modular cyclotomic character `χ(g) ∈ (ZMod n)ˣ` of
`Kˢᵉᵖ`: `g • x = (χ g).val • x` (multiplicatively `g(x) = x ^ χ(g)`).

This is Mathlib's `modularCyclotomicCharacter.spec`, read on the carrier of `unitsRep K`: the
equation lemmas of `Rep.ofAlgebraAutOnUnits` and `Rep.ofMulDistribMulAction` expose it as the
carrier `Additive (Kˢᵉᵖ)ˣ` of `Rep.of`, on which `g` acts by `Units.map g`. -/
-- blueprint: thm:cyclotomic-character-roots-of-unity-rep
theorem unitsRep_ρ_apply_of_nsmul_eq_zero (n : ℕ) [NeZero n] [NeZero (n : K)] (g : G_K)
    {x : unitsRep K} (hx : n • x = 0) :
    (unitsRep K).ρ g x =
      (modularCyclotomicCharacter (SeparableClosure K)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n) g : ZMod n).val •
        x := by
  revert x
  rw [unitsRep, Rep.ofAlgebraAutOnUnits, Rep.ofMulDistribMulAction]
  intro x hx
  obtain ⟨u, rfl⟩ : ∃ u : (SeparableClosure K)ˣ, Additive.ofMul u = x :=
    ⟨Additive.toMul (α := (SeparableClosure K)ˣ) x, ofMul_toMul _⟩
  rw [← ofMul_pow, ofMul_eq_zero] at hx
  rw [Rep.of_ρ, Representation.ofMulDistribMulAction_apply_apply, toMul_ofMul, ← ofMul_pow]
  congr 1
  apply Units.ext
  rw [AlgEquiv.smul_units_def, Units.coe_map, Units.val_pow_eq_pow_val]
  exact modularCyclotomicCharacter.spec (SeparableClosure K)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n) g.toRingEquiv
    ((mem_rootsOfUnity n u).2 hx)

/-- **The cyclotomic character on `μ_n`**: for `n` nonzero in `K`, the action of `g ∈ G_K` on the
`G_K`-module `μ_n = rootsOfUnityRep K n` is multiplication by the modular cyclotomic character
`χ(g) ∈ (ZMod n)ˣ` of `Kˢᵉᵖ`; additively, `g • ζ = (χ g).val • ζ` (multiplicatively
`g(ζ) = ζ ^ χ(g)`).

The proof transports Mathlib's characterisation `modularCyclotomicCharacter.spec`
(`g t = t ^ (χ g).val` for `t ∈ rootsOfUnity n Kˢᵉᵖ`), in its form on the `n`-torsion of `C_K`
(`unitsRep_ρ_apply_of_nsmul_eq_zero`), through the inclusion `μ_n ⟶ C_K = (Kˢᵉᵖ)ˣ`: it is
injective (`SeparableClosure.rootsOfUnityRepIncl_hom_injective`), `G_K`-equivariant and additive,
and its image is killed by `n` (`SeparableClosure.nsmul_rootsOfUnityRepIncl_hom_apply`). -/
-- blueprint: thm:cyclotomic-character-roots-of-unity-rep
theorem cyclotomicCharacter_rootsOfUnityRep (n : ℕ) [NeZero n] [NeZero (n : K)] (g : G_K)
    (ζ : rootsOfUnityRep K n) :
    (rootsOfUnityRep K n).ρ g ζ =
      (modularCyclotomicCharacter (SeparableClosure K)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n) g : ZMod n).val •
        ζ := by
  refine (rootsOfUnityRepIncl_hom_injective K n).eq_iff.1 ?_
  rw [Rep.hom_comm_apply, map_nsmul]
  exact unitsRep_ρ_apply_of_nsmul_eq_zero K n g (nsmul_rootsOfUnityRepIncl_hom_apply K n ζ)

end SeparableClosure
