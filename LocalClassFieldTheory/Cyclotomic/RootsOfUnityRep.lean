/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Layers
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.FieldTheory.IsSepClosed

/-!
# The roots of unity `μ_n` and the Kummer sequence

For a field `K` with separable closure `Kˢᵉᵖ` and absolute Galois group
`G_K = Gal(Kˢᵉᵖ/K)`, this file introduces the `G_K`-module `μ_n` of `n`-th roots of unity and the
**Kummer short exact sequence** `0 → μ_n → C_K →ⁿ C_K → 0`, where `C_K = (Kˢᵉᵖ)ˣ`
(`SeparableClosure.unitsRep`, written additively) and the right-hand map is the `n`-th power map
(`n • 𝟙`).

`μ_n` is realised as the categorical kernel of `n • 𝟙` on `C_K` in the abelian category
`Rep ℤ G_K`. Written multiplicatively this is `{ζ : (Kˢᵉᵖ)ˣ | ζⁿ = 1}`, i.e. `rootsOfUnity n Kˢᵉᵖ`.
Realising it as a kernel makes the Kummer sequence exact *for free*
(`CategoryTheory.ShortComplex.exact_of_f_is_kernel`), and short exact once the `n`-th power map
is surjective, which it is on a separably closed field for `n` nonzero in `K`.

## Main definitions

* `SeparableClosure.nPowMap`: the `n`-th power map `C_K ⟶ C_K` (`n • 𝟙`).
* `SeparableClosure.rootsOfUnityRep`: `μ_n`, the kernel of `nPowMap`.
* `SeparableClosure.rootsOfUnityRepIncl`: the inclusion `μ_n ⟶ C_K`.
* `SeparableClosure.rootsOfUnityRepInclIsKernel`: the inclusion `μ_n ⟶ C_K` is a kernel of
  `nPowMap`.
* `SeparableClosure.kummerSequence`: the Kummer short complex `μ_n → C_K →ⁿ C_K`.

## Main statements

* `SeparableClosure.rootsOfUnityRepIncl_hom_injective`: the inclusion `μ_n ⟶ C_K` is injective
  (it is a monomorphism, `SeparableClosure.mono_rootsOfUnityRepIncl`).
* `SeparableClosure.nsmul_rootsOfUnityRepIncl_hom_apply`: the image in `C_K` of an element of `μ_n`
  is killed by `n`.
* `SeparableClosure.nsmul_rootsOfUnityRep_eq_zero`: `μ_n` is killed by `n`.
* `SeparableClosure.nonempty_nsmul_eq_zero_unitsRep_equiv_rootsOfUnity`: the `n`-torsion of `C_K`
  is in bijection with the group `rootsOfUnity n Kˢᵉᵖ` of `n`-th roots of unity of `Kˢᵉᵖ`.
* `SeparableClosure.finite_rootsOfUnityRep`: `μ_n` is finite for `n ≠ 0`.
* `SeparableClosure.isDiscrete_rootsOfUnityRep`: `μ_n` is a discrete `G_K`-module.
* `SeparableClosure.surjective_nPowMap`: for `n` nonzero in `K`, the `n`-th power map on `(Kˢᵉᵖ)ˣ`
  is surjective (separable closedness).
* `SeparableClosure.kummerSequence_exact`: the Kummer sequence is exact at `C_K`, for every `n`.
* `SeparableClosure.exists_rootsOfUnityRepIncl_hom_apply_eq`: every element of `C_K` killed by `n`
  is the image of an element of `μ_n` (for every `n`, in every characteristic).
* `SeparableClosure.kummerSequence_shortExact`: the Kummer sequence is short exact.

## Implementation notes

The module is built over `Rep ℤ Gal(SeparableClosure K/K)` (not `TopRep`/`absoluteGaloisGroup`) so
that it plugs directly into `SeparableClosure.unitsRep` and the Tate-cohomology duality stack.

`rootsOfUnityRepInclIsKernel` states the universal property of the kernel for the typed inclusion
`rootsOfUnityRepIncl`, beside the definitions. Apart from the definitions themselves, it and the
kernel condition `rootsOfUnityRepIncl_comp_nPowMap` are the only declarations that unfold
`rootsOfUnityRep` and `rootsOfUnityRepIncl` to the kernel. Everything else about the inclusion is
derived from these two: the monomorphism instance `mono_rootsOfUnityRepIncl` (hence injectivity),
the exactness of the Kummer sequence, and the description of the image of `μ_n` as the `n`-torsion
of `C_K`.

`surjective_nPowMap` and `nonempty_nsmul_eq_zero_unitsRep_equiv_rootsOfUnity` read the carrier of
`unitsRep K` as `Additive (Kˢᵉᵖ)ˣ` by rewriting with the equation lemmas of
`SeparableClosure.unitsRep`, `Rep.ofAlgebraAutOnUnits` and `Rep.ofMulDistribMulAction`: the carrier
of `Rep.of` is reducibly the type it is built on, so `Additive.ofMul` and `Additive.toMul`, with
their type argument named, then apply without a `change`. `finite_rootsOfUnityRep` and
`SeparableClosure.natCard_nsmul_eq_zero_unitsRep` (`TateDuality/CohomologicalDimension.lean`) go
through that bijection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace SeparableClosure

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- The `n`-th power map on `C_K = (Kˢᵉᵖ)ˣ`, written additively as `n • 𝟙`. Multiplicatively it is
`ζ ↦ ζⁿ`. -/
noncomputable abbrev nPowMap (n : ℕ) : unitsRep K ⟶ unitsRep K := n • 𝟙 (unitsRep K)

@[simp]
theorem nPowMap_hom_apply (n : ℕ) (a : (unitsRep K).V) :
    (nPowMap K n).hom a = n • a := by
  rw [nPowMap, Rep.nsmul_hom]
  rfl

/-- `μ_n`, the `G_K`-module of `n`-th roots of unity in `Kˢᵉᵖ`, realised as the categorical kernel
of the `n`-th power map on `C_K = (Kˢᵉᵖ)ˣ`. -/
noncomputable def rootsOfUnityRep (n : ℕ) : Rep ℤ G_K := kernel (nPowMap K n)

/-- The inclusion `μ_n ⟶ C_K` of the `n`-th roots of unity into `C_K = (Kˢᵉᵖ)ˣ`: the kernel
inclusion of `nPowMap`, with source `rootsOfUnityRep K n`. It is the first map of the Kummer
sequence `kummerSequence`. -/
noncomputable def rootsOfUnityRepIncl (n : ℕ) : rootsOfUnityRep K n ⟶ unitsRep K :=
  kernel.ι (nPowMap K n)

/-- The `n`-th power map kills the `n`-th roots of unity: `rootsOfUnityRepIncl K n` followed by
`nPowMap K n` is zero (the kernel condition of the inclusion). -/
theorem rootsOfUnityRepIncl_comp_nPowMap (n : ℕ) : rootsOfUnityRepIncl K n ≫ nPowMap K n = 0 :=
  kernel.condition (nPowMap K n)

/-- **`μ_n` is the kernel of the `n`-th power map**: the inclusion `rootsOfUnityRepIncl K n` of
`μ_n` into `C_K = (Kˢᵉᵖ)ˣ` is a kernel of `nPowMap K n`. This is the universal property of the
categorical kernel `rootsOfUnityRep K n`, stated for the typed inclusion; the monomorphism instance
`mono_rootsOfUnityRepIncl` and the exactness of the Kummer sequence (`kummerSequence_exact`) are
derived from it. -/
noncomputable def rootsOfUnityRepInclIsKernel (n : ℕ) :
    IsLimit (KernelFork.ofι (rootsOfUnityRepIncl K n) (rootsOfUnityRepIncl_comp_nPowMap K n)) :=
  kernelIsKernel (nPowMap K n)

/-- The inclusion `μ_n ⟶ C_K` is a monomorphism, being a kernel inclusion
(`rootsOfUnityRepInclIsKernel`). -/
instance mono_rootsOfUnityRepIncl (n : ℕ) : Mono (rootsOfUnityRepIncl K n) := by
  have h := mono_of_isLimit_fork (rootsOfUnityRepInclIsKernel K n)
  rwa [KernelFork.ι_ofι] at h

/-- The inclusion `μ_n ⟶ C_K` is injective on elements. -/
theorem rootsOfUnityRepIncl_hom_injective (n : ℕ) :
    Function.Injective (rootsOfUnityRepIncl K n).hom :=
  (Rep.mono_iff_injective _).1 inferInstance

/-- The image in `C_K` of an element of `μ_n` is killed by `n`: multiplicatively, it is an `n`-th
root of unity. -/
theorem nsmul_rootsOfUnityRepIncl_hom_apply (n : ℕ) (ζ : rootsOfUnityRep K n) :
    n • (rootsOfUnityRepIncl K n).hom ζ = 0 := by
  rw [← nPowMap_hom_apply, ← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    rootsOfUnityRepIncl_comp_nPowMap, Rep.zero_hom, Representation.IntertwiningMap.coe_zero,
    Pi.zero_apply]

/-- `μ_n` is killed by `n`. -/
theorem nsmul_rootsOfUnityRep_eq_zero (n : ℕ) (ζ : rootsOfUnityRep K n) : n • ζ = 0 :=
  rootsOfUnityRepIncl_hom_injective K n (by
    rw [map_nsmul, nsmul_rootsOfUnityRepIncl_hom_apply, map_zero])

/-- The `n`-torsion of `C_K = (Kˢᵉᵖ)ˣ` (written additively) is in bijection with the group
`rootsOfUnity n Kˢᵉᵖ` of `n`-th roots of unity of the field `Kˢᵉᵖ`, for every `n`. On the carrier
`Additive (Kˢᵉᵖ)ˣ` of `unitsRep K`, exposed by the equation lemmas, the bijection is
`Additive.toMul`. -/
theorem nonempty_nsmul_eq_zero_unitsRep_equiv_rootsOfUnity (n : ℕ) :
    Nonempty ({x : unitsRep K // n • x = 0} ≃ rootsOfUnity n (SeparableClosure K)) := by
  rw [unitsRep, Rep.ofAlgebraAutOnUnits, Rep.ofMulDistribMulAction]
  exact ⟨(Additive.toMul (α := (SeparableClosure K)ˣ)).subtypeEquiv fun x => by
    rw [mem_rootsOfUnity, ← toMul_nsmul, toMul_eq_one]⟩

/-- `μ_n` is finite for `n ≠ 0`: it embeds in the `n`-torsion of `C_K`, which is in bijection with
the finite group `rootsOfUnity n Kˢᵉᵖ` of `n`-th roots of unity of the field `Kˢᵉᵖ`
(`SeparableClosure.nonempty_nsmul_eq_zero_unitsRep_equiv_rootsOfUnity`). -/
theorem finite_rootsOfUnityRep (n : ℕ) [NeZero n] : Finite (rootsOfUnityRep K n) := by
  obtain ⟨e⟩ := nonempty_nsmul_eq_zero_unitsRep_equiv_rootsOfUnity K n
  have := Finite.of_equiv _ e.symm
  exact Finite.of_injective _ (Subtype.coind_injective (p := fun x : unitsRep K => n • x = 0)
    (nsmul_rootsOfUnityRepIncl_hom_apply K n) (rootsOfUnityRepIncl_hom_injective K n))

/-- `μ_n` is a discrete `G_K`-module: the stabiliser of an `n`-th root of unity is open, being the
stabiliser of its image in the discrete module `C_K` (the inclusion `μ_n ⟶ C_K` is injective and
`G_K`-equivariant). -/
theorem isDiscrete_rootsOfUnityRep (n : ℕ) :
    ContinuousCohomology.IsDiscrete (rootsOfUnityRep K n) := by
  intro a
  have key : {g : G_K | (rootsOfUnityRep K n).ρ g a = a}
      = {g : G_K | (unitsRep K).ρ g ((rootsOfUnityRepIncl K n).hom a)
          = (rootsOfUnityRepIncl K n).hom a} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    rw [← Rep.hom_comm_apply]
    exact (rootsOfUnityRepIncl_hom_injective K n).eq_iff.symm
  rw [key]
  exact isDiscrete_unitsRep K ((rootsOfUnityRepIncl K n).hom a)

/-- The `n`-th power map on `(Kˢᵉᵖ)ˣ` is surjective when `n` is nonzero in `K` (so `n` is prime to
the characteristic): every element of `Kˢᵉᵖ` has an `n`-th root by separable closedness. -/
theorem surjective_nPowMap (n : ℕ) [NeZero (n : K)] :
    Function.Surjective (nPowMap K n).hom := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (NeZero.ne ((0 : ℕ) : K)) (by simp)
  have : NeZero ((n : ℕ) : SeparableClosure K) := by
    refine ⟨fun h => NeZero.ne ((n : ℕ) : K) ?_⟩
    refine (algebraMap K (SeparableClosure K)).injective.eq_iff.1 ?_
    rw [map_natCast, map_zero]; exact h
  intro b
  simp only [nPowMap_hom_apply]
  -- the carrier of `unitsRep K` is `Additive (Kˢᵉᵖ)ˣ` after the equation lemmas
  revert b
  rw [unitsRep, Rep.ofAlgebraAutOnUnits, Rep.ofMulDistribMulAction]
  intro b
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq
    (Additive.toMul (α := (SeparableClosure K)ˣ) b : SeparableClosure K) n
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hz
    exact (Additive.toMul (α := (SeparableClosure K)ˣ) b).ne_zero hz.symm
  have hval : (Units.mk0 z hz0) ^ n = Additive.toMul (α := (SeparableClosure K)ˣ) b := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz]
  refine ⟨Additive.ofMul (α := (SeparableClosure K)ˣ) (Units.mk0 z hz0), ?_⟩
  rw [← ofMul_pow, hval, ofMul_toMul]

/-- The **Kummer short complex** `μ_n → C_K →ⁿ C_K`: the inclusion `rootsOfUnityRepIncl` followed
by the `n`-th power map `nPowMap`.

It is built from the named parts, as an `abbrev`, so that its objects and maps are reducibly
`rootsOfUnityRep K n`, `unitsRep K`, `rootsOfUnityRepIncl K n` and `nPowMap K n`: a general lemma
about short complexes, instantiated at `kummerSequence K n`, then applies to statements about
these without unfolding any of them. -/
noncomputable abbrev kummerSequence (n : ℕ) : ShortComplex (Rep ℤ G_K) :=
  ShortComplex.mk (rootsOfUnityRepIncl K n) (nPowMap K n) (rootsOfUnityRepIncl_comp_nPowMap K n)

/-- The **Kummer sequence** `μ_n → C_K →ⁿ C_K` is exact at `C_K`, for every `n`: the kernel of the
`n`-th power map is `μ_n` (`rootsOfUnityRepInclIsKernel`). Short exactness needs `n` nonzero in
`K` (`kummerSequence_shortExact`). -/
theorem kummerSequence_exact (n : ℕ) : (kummerSequence K n).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (rootsOfUnityRepInclIsKernel K n)

/-- **The `n`-torsion of `C_K` is `μ_n`**: every element `x` of `C_K = (Kˢᵉᵖ)ˣ` (written
additively) with `n • x = 0` is the image of an element of `μ_n` under the inclusion
`rootsOfUnityRepIncl K n`. Multiplicatively: a unit of `Kˢᵉᵖ` whose `n`-th power is `1` is an
`n`-th root of unity. This is the exactness of the Kummer sequence at `C_K`
(`kummerSequence_exact`), read on elements; it holds for every `n`, in every characteristic. -/
theorem exists_rootsOfUnityRepIncl_hom_apply_eq (n : ℕ) {x : unitsRep K} (hx : n • x = 0) :
    ∃ ζ : rootsOfUnityRep K n, (rootsOfUnityRepIncl K n).hom ζ = x :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((kummerSequence_exact K n).map (forget₂ (Rep ℤ G_K) (ModuleCat ℤ))) x <| by
      simpa only [ShortComplex.map_X₂, ShortComplex.map_X₃, ShortComplex.map_g,
        Rep.forget₂_moduleCat_obj, Rep.forget₂_moduleCat_map, ConcreteCategory.hom_ofHom,
        Representation.IntertwiningMap.coe_toLinearMap, nPowMap_hom_apply] using hx

/-- The **Kummer sequence** `0 → μ_n → C_K →ⁿ C_K → 0` is short exact. Exactness and the injectivity
of `μ_n → C_K` are formal, as `μ_n` is the kernel of `nPowMap` (`kummerSequence_exact`,
`mono_rootsOfUnityRepIncl`); surjectivity of the `n`-th power map is separable closedness
(`surjective_nPowMap`). -/
theorem kummerSequence_shortExact (n : ℕ) [NeZero (n : K)] :
    (kummerSequence K n).ShortExact :=
  ShortComplex.ShortExact.mk' (kummerSequence_exact K n) inferInstance
    ((Rep.epi_iff_surjective _).2 (surjective_nPowMap K n))

end SeparableClosure
