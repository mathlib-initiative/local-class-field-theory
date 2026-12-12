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
Realising it as a kernel makes the Kummer sequence short exact *for free*
(`CategoryTheory.ShortComplex.kernelSequence_exact` plus surjectivity of the `n`-th power map on a
separably closed field).

## Main definitions

* `SeparableClosure.nPowMap`: the `n`-th power map `C_K ⟶ C_K` (`n • 𝟙`).
* `SeparableClosure.rootsOfUnityRep`: `μ_n`, the kernel of `nPowMap`.
* `SeparableClosure.rootsOfUnityRepIncl`: the inclusion `μ_n ⟶ C_K`.
* `SeparableClosure.kummerSequence`: the Kummer short complex `μ_n → C_K →ⁿ C_K`.

## Main statements

* `SeparableClosure.rootsOfUnityRepIncl_hom_injective`: the inclusion `μ_n ⟶ C_K` is injective
  (it is a monomorphism, `SeparableClosure.mono_rootsOfUnityRepIncl`).
* `SeparableClosure.nsmul_rootsOfUnityRepIncl_hom_apply`: the image in `C_K` of an element of `μ_n`
  is killed by `n`.
* `SeparableClosure.isDiscrete_rootsOfUnityRep`: `μ_n` is a discrete `G_K`-module.
* `SeparableClosure.surjective_nPowMap`: for `n` nonzero in `K`, the `n`-th power map on `(Kˢᵉᵖ)ˣ`
  is surjective (separable closedness).
* `SeparableClosure.kummerSequence_shortExact`: the Kummer sequence is short exact.

## Implementation notes

The module is built over `Rep ℤ Gal(SeparableClosure K/K)` (not `TopRep`/`absoluteGaloisGroup`) so
that it plugs directly into `SeparableClosure.unitsRep` and the Tate-cohomology duality stack.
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

/-- The inclusion `μ_n ⟶ C_K` is a monomorphism, being a kernel inclusion. -/
instance mono_rootsOfUnityRepIncl (n : ℕ) : Mono (rootsOfUnityRepIncl K n) :=
  inferInstanceAs (Mono (kernel.ι (nPowMap K n)))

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
    apply (algebraMap K (SeparableClosure K)).injective
    rw [map_natCast, map_zero]; exact h
  -- the underlying map is `x ↦ n • x` on `Additive (Kˢᵉᵖ)ˣ`; work there to avoid carrier friction
  change Function.Surjective (fun x : Additive (SeparableClosure K)ˣ => n • x)
  intro b
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq
    ((Additive.toMul b : (SeparableClosure K)ˣ) : SeparableClosure K) n
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hz
    exact (Additive.toMul b : (SeparableClosure K)ˣ).ne_zero hz.symm
  have hval : (Units.mk0 z hz0) ^ n = (Additive.toMul b : (SeparableClosure K)ˣ) := by
    apply Units.ext
    simpa using hz
  refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
  change n • (Additive.ofMul (Units.mk0 z hz0) : Additive (SeparableClosure K)ˣ) = b
  rw [← ofMul_pow, hval, ofMul_toMul]

/-- The **Kummer short complex** `μ_n → C_K →ⁿ C_K`: the inclusion `rootsOfUnityRepIncl` followed
by the `n`-th power map `nPowMap`.

It is built from the named parts, as an `abbrev`, so that its objects and maps are reducibly
`rootsOfUnityRep K n`, `unitsRep K`, `rootsOfUnityRepIncl K n` and `nPowMap K n`: a general lemma
about short complexes, instantiated at `kummerSequence K n`, then applies to statements about
these without unfolding any of them. -/
noncomputable abbrev kummerSequence (n : ℕ) : ShortComplex (Rep ℤ G_K) :=
  ShortComplex.mk (rootsOfUnityRepIncl K n) (nPowMap K n) (rootsOfUnityRepIncl_comp_nPowMap K n)

/-- The **Kummer sequence** `0 → μ_n → C_K →ⁿ C_K → 0` is short exact. Exactness and the injectivity
of `μ_n → C_K` are formal (kernel of `nPowMap`); surjectivity of the `n`-th power map is separable
closedness (`surjective_nPowMap`). -/
theorem kummerSequence_shortExact (n : ℕ) [NeZero (n : K)] :
    (kummerSequence K n).ShortExact := by
  have hepi : Epi (nPowMap K n) := (Rep.epi_iff_surjective _).2 (surjective_nPowMap K n)
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (nPowMap K n))
    (inferInstanceAs (Mono (kernel.ι (nPowMap K n)))) hepi

end SeparableClosure
