/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.ArtinSchreier
public import LocalClassFieldTheory.TateDuality.CartierDual
public import LocalClassFieldTheory.TateDuality.CohomologicalDimension
public import LocalClassFieldTheory.TateDuality.DegreeZero
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Local Tate duality and `p`-primary modules in characteristic `p`

For a field `K` of characteristic `p > 0`, the group `C_K = (Kˢᵉᵖ)ˣ` has no `p`-torsion: the only
`pⁿ`-th root of unity in `Kˢᵉᵖ` is `1`, as `X ^ pⁿ - 1 = (X - 1) ^ pⁿ`. Hence the Cartier dual
`A' = Hom(A, C_K)` (`LocalField.cartierDual`) of a `G_K`-module `A` killed by a power of `p` is
zero, and so are all its Tate groups `Ĥⁱ(G_K, A')`.

So local Tate duality (`LocalField.localTateDuality`, Neukirch–Schmidt–Wingberg VII 7.2.6), stated
for finite modules whose order is nonzero in `K`, has no `p`-primary part in characteristic `p`,
and its order hypothesis cannot be dropped. For `K` a nonarchimedean local field of characteristic
`p` and `A` a finite discrete `G_K`-module killed by a power of `p` with a nonzero `G_K`-invariant
(for instance `A = ℤ/p` with trivial action), `Ĥ²(G_K, A') = 0`, while
`Ĥ⁰(G_K, A) ≅ A^{G_K}` (`LocalField.tateProfiniteZeroIso`) is a nonzero finite group, whose
Pontryagin dual is not trivial: there is no isomorphism `Ĥ²(G_K, A') ≅ Ĥ⁰(G_K, A)^∨`.

## Main statements

* `SeparableClosure.eq_zero_of_pow_nsmul_eq_zero_unitsRep`: in characteristic `p`, an element of
  `C_K` killed by a power of `p` is zero.
* `LocalField.subsingleton_cartierDual_of_pow_nsmul_eq_zero`: in characteristic `p`, the Cartier
  dual of a module killed by a power of `p` is zero.
* `LocalField.isZero_tateProfinite_cartierDual_of_pow_nsmul_eq_zero`: hence its Tate groups vanish
  in every degree.
* `LocalField.isEmpty_continuousAddEquiv_tateProfinite_cartierDual_of_charP`: for `K` a
  nonarchimedean local field of characteristic `p` and `A` a finite discrete module killed by a
  power of `p` with a nonzero invariant, there is no topological isomorphism
  `Ĥ²(G_K, A') ≅ Ĥ⁰(G_K, A)^∨`.
* `LocalField.not_forall_nonempty_continuousAddEquiv_of_charP`: in characteristic `p > 0`, the
  statement of `LocalField.localTateDuality` without its order hypothesis
  `[NeZero (Nat.card A : K)]` is false.

## Implementation notes

The order hypothesis `[NeZero (Nat.card A : K)]` of local Tate duality excludes exactly the
modules whose order is divisible by the characteristic of `K`. Over a field of characteristic `0`
whose residue field has characteristic `p` it excludes nothing: the modules of `p`-power order
(the "wild" case) satisfy it, so they are within the scope of `LocalField.localTateDuality`, and
the Cartier dual of their free resolution stays short exact, `C_K` being divisible. In
characteristic `p`, the `p`-primary part of local duality is a duality of another kind, between
Galois cohomology and the flat cohomology of the Cartier dual group scheme (for `A = ℤ/p`, the
Artin–Schreier pairing `K / ℘(K) × Kˣ / Kˣᵖ → ℤ/p`); it is not a statement about the profinite
Tate cohomology of `G_K`-modules, and it is not formalised here.

The counterexample is taken in degree `2`, where both sides are explicit: the left side vanishes
by `LocalField.isZero_tateProfinite_cartierDual_of_pow_nsmul_eq_zero`, and the right side is the
Pontryagin dual of `A^{G_K}` by the degree-zero pin `LocalField.tateProfiniteZeroIso`. The
nontrivial character comes from Mathlib's characters of finite abelian groups
(`AddChar.exists_apply_ne_zero`, read in `Circle` through `AddChar.circleEquivComplex`). In degree
`1` the statement fails as well (`Ĥ¹(G_K, A') = 0`, while `H¹(G_K, ℤ/p) ≅ K / ℘(K)` is infinite),
but that needs the Artin–Schreier description of `H¹`, which degree `2` does not.

This file formalises the node `thm:local-tate-duality-char-p` of blueprint chapter
`chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §2
* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.2
* J. S. Milne, *Arithmetic Duality Theorems*, Chapter III

## Tags

local Tate duality, Cartier dual, characteristic p, roots of unity, Pontryagin dual
-/

@[expose] public section

open CategoryTheory ContinuousCohomology

namespace SeparableClosure

variable (K : Type) [Field K]

/-- **`C_K` has no `p`-torsion in characteristic `p`**: for `p` a prime with `p = 0` in `K`, an
element of `C_K = (Kˢᵉᵖ)ˣ` (written additively) killed by a power `pⁿ` is zero. The `pⁿ`-torsion of
`C_K` is the group of `pⁿ`-th roots of unity of `Kˢᵉᵖ`
(`SeparableClosure.nonempty_nsmul_eq_zero_unitsRep_equiv_rootsOfUnity`), which is trivial as
`X ^ pⁿ - 1 = (X - 1) ^ pⁿ` in characteristic `p` (`mem_rootsOfUnity_prime_pow_mul_iff`). -/
-- blueprint: thm:local-tate-duality-char-p
theorem eq_zero_of_pow_nsmul_eq_zero_unitsRep {p : ℕ} (hp : p.Prime) (hpK : (p : K) = 0) {n : ℕ}
    {x : unitsRep K} (hx : p ^ n • x = 0) : x = 0 := by
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).2 hpK
  have : CharP (SeparableClosure K) p := charP_of_injective_algebraMap' K p
  have : ExpChar (SeparableClosure K) p := ExpChar.prime hp
  obtain ⟨e⟩ := nonempty_nsmul_eq_zero_unitsRep_equiv_rootsOfUnity K (p ^ n)
  -- the `pⁿ`-th roots of unity of `Kˢᵉᵖ` are the first roots of unity, i.e. trivial
  have : Subsingleton (rootsOfUnity (p ^ n) (SeparableClosure K)) := by
    refine ⟨fun ζ η => Subtype.ext ?_⟩
    have hζ : (ζ : (SeparableClosure K)ˣ) ∈ rootsOfUnity (p ^ n * 1) (SeparableClosure K) := by
      rw [mul_one]
      exact ζ.property
    have hη : (η : (SeparableClosure K)ˣ) ∈ rootsOfUnity (p ^ n * 1) (SeparableClosure K) := by
      rw [mul_one]
      exact η.property
    rw [mem_rootsOfUnity_prime_pow_mul_iff, rootsOfUnity_one] at hζ hη
    rw [Subgroup.mem_bot.1 hζ, Subgroup.mem_bot.1 hη]
  exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨x, hx⟩) (e ⟨0, nsmul_zero _⟩)))

end SeparableClosure

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

open SeparableClosure

/-- **The Cartier dual of a `p`-primary module vanishes in characteristic `p`**: for `p` a prime
with `p = 0` in `K` and `A` a `G_K`-module killed by a power `pⁿ`, the Cartier dual
`A' = Hom(A, C_K)` (`LocalField.cartierDual`) is zero. A homomorphism `φ : A → C_K` takes values
in the `pⁿ`-torsion of `C_K`, which is trivial
(`SeparableClosure.eq_zero_of_pow_nsmul_eq_zero_unitsRep`). -/
-- blueprint: thm:local-tate-duality-char-p
theorem subsingleton_cartierDual_of_pow_nsmul_eq_zero {p : ℕ} (hp : p.Prime) (hpK : (p : K) = 0)
    (A : Rep ℤ G_K) {n : ℕ} (hA : ∀ a : A, p ^ n • a = 0) : Subsingleton (cartierDual K A) :=
  ⟨fun (φ ψ : A →ₗ[ℤ] unitsRep K) => LinearMap.ext fun a => by
    rw [eq_zero_of_pow_nsmul_eq_zero_unitsRep K hp hpK (x := φ a)
        (by rw [← map_nsmul, hA, map_zero]),
      eq_zero_of_pow_nsmul_eq_zero_unitsRep K hp hpK (x := ψ a)
        (by rw [← map_nsmul, hA, map_zero])]⟩

/-- **The Tate cohomology of the Cartier dual of a `p`-primary module vanishes in characteristic
`p`**: for `p` a prime with `p = 0` in `K`, `A` a `G_K`-module killed by a power of `p` and every
`i ∈ ℤ`, `Ĥⁱ(G_K, A') = 0`, the Cartier dual `A'` being zero
(`LocalField.subsingleton_cartierDual_of_pow_nsmul_eq_zero`). -/
-- blueprint: thm:local-tate-duality-char-p
theorem isZero_tateProfinite_cartierDual_of_pow_nsmul_eq_zero {p : ℕ} (hp : p.Prime)
    (hpK : (p : K) = 0) (A : Rep ℤ G_K) {n : ℕ} (hA : ∀ a : A, p ^ n • a = 0) (i : ℤ) :
    Limits.IsZero (tateProfinite (cartierDual K A) i) :=
  haveI := subsingleton_cartierDual_of_pow_nsmul_eq_zero K hp hpK A hA
  isZero_tateProfinite_of_subsingleton _ i

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Local Tate duality fails for `p`-primary modules in characteristic `p`.** Let `K` be a
nonarchimedean local field, `p` a prime with `p = 0` in `K`, and `A` a finite discrete `G_K`-module
killed by a power of `p` with a nonzero `G_K`-invariant `a`. There is no topological isomorphism
`Ĥ²(G_K, A') ≅ Ĥ⁰(G_K, A)^∨` from the Tate cohomology of the Cartier dual onto the Pontryagin dual
(both groups with the discrete topology, as in `LocalField.localTateDuality` at `i = 2`). The left
side is zero (`LocalField.isZero_tateProfinite_cartierDual_of_pow_nsmul_eq_zero`), while
`Ĥ⁰(G_K, A) ≅ A^{G_K}` (`LocalField.tateProfiniteZeroIso`) has a character that is nontrivial on
the class of `a`: a character of the finite group `A` that is nontrivial at `a`
(`AddChar.exists_apply_ne_zero`). -/
-- blueprint: thm:local-tate-duality-char-p
theorem isEmpty_continuousAddEquiv_tateProfinite_cartierDual_of_charP {p : ℕ} (hp : p.Prime)
    (hpK : (p : K) = 0) (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A) {n : ℕ}
    (hpA : ∀ a : A, p ^ n • a = 0) {a : A} (ha : a ≠ 0) (hfix : ∀ g : G_K, A.ρ g a = a) :
    letI : TopologicalSpace (tateProfinite (cartierDual K A) 2) := ⊥
    letI : TopologicalSpace (tateProfinite A 0) := ⊥
    IsEmpty (ContinuousAddEquiv (tateProfinite (cartierDual K A) 2)
      (Additive (PontryaginDual (Multiplicative (tateProfinite A 0))))) := by
  let : TopologicalSpace (tateProfinite (cartierDual K A) 2) := ⊥
  let : TopologicalSpace (tateProfinite A 0) := ⊥
  refine ⟨fun e => ?_⟩
  -- a character `χ` of `Ĥ⁰(G_K, A) ≅ A^{G_K} ⊆ A`, nontrivial on the class of `a`
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2 ha
  let f : tateProfinite A 0 →+ A := A.ρ.invariants.subtype.toAddMonoidHom.comp
    (tateProfiniteZeroIso K A hA).hom.hom.toAddMonoidHom
  let χ : PontryaginDual (Multiplicative (tateProfinite A 0)) :=
    { toMonoidHom := (AddChar.circleEquivComplex.symm ψ).toMonoidHom.comp f.toMultiplicative
      continuous_toFun := continuous_bot }
  have hχ : χ ≠ 1 := by
    intro h
    have hf : f ((tateProfiniteZeroIso K A hA).inv
        ⟨a, (Representation.mem_invariants _ _).2 hfix⟩) = a := by
      simp [f]
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd ((tateProfiniteZeroIso K A hA).inv
      ⟨a, (Representation.mem_invariants _ _).2 hfix⟩))
    have h2 : AddChar.circleEquivComplex.symm ψ a = 1 := by
      rw [← hf]
      exact h1
    exact hψ (congrArg (fun z : Circle => (z : ℂ)) h2)
  -- but `Ĥ²(G_K, A') = 0`, so the target of `e` is trivial
  have : Subsingleton (tateProfinite (cartierDual K A) 2) :=
    ModuleCat.isZero_iff_subsingleton.1
      (isZero_tateProfinite_cartierDual_of_pow_nsmul_eq_zero K hp hpK A hpA 2)
  exact hχ (Additive.ofMul.injective (e.symm.injective (Subsingleton.elim _ _)))

/-- **The order hypothesis of local Tate duality is necessary.** For `K` a nonarchimedean local
field of characteristic `p > 0` (`p` a prime with `p = 0` in `K`), it is not true that every finite
discrete `G_K`-module `A` has, in every degree `i`, a topological isomorphism
`Ĥⁱ(G_K, A') ≅ Ĥ²⁻ⁱ(G_K, A)^∨`: this is the statement of `LocalField.localTateDuality` without its
hypothesis `[NeZero (Nat.card A : K)]`. It fails for `A = ℤ/p` with trivial action and `i = 2`
(`LocalField.isEmpty_continuousAddEquiv_tateProfinite_cartierDual_of_charP`). -/
-- blueprint: thm:local-tate-duality-char-p
theorem not_forall_nonempty_continuousAddEquiv_of_charP {p : ℕ} (hp : p.Prime)
    (hpK : (p : K) = 0) :
    ¬ ∀ (A : Rep ℤ G_K) [Finite A], IsDiscrete A → ∀ i : ℤ,
      letI : TopologicalSpace (tateProfinite (cartierDual K A) i) := ⊥
      letI : TopologicalSpace (tateProfinite A (2 - i)) := ⊥
      Nonempty (ContinuousAddEquiv (tateProfinite (cartierDual K A) i)
        (Additive (PontryaginDual (Multiplicative (tateProfinite A (2 - i)))))) := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have htriv : ∀ (g : G_K) (b : Rep.trivial ℤ G_K (ZMod p)),
      (Rep.trivial ℤ G_K (ZMod p)).ρ g b = b := Rep.trivial_ρ_apply
  have hA := isDiscrete_of_forall_ρ_apply_eq _ htriv
  obtain ⟨e⟩ := h (Rep.trivial ℤ G_K (ZMod p)) hA 2
  rw [sub_self] at e
  refine (isEmpty_continuousAddEquiv_tateProfinite_cartierDual_of_charP K hp hpK
    (Rep.trivial ℤ G_K (ZMod p)) hA (n := 1) (fun b => ?_) (a := 1) one_ne_zero
    (fun g => htriv g 1)).false e
  rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end LocalField
