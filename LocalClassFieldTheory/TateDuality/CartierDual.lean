/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Cyclotomic.RootsOfUnityRep
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRep

/-!
# The Cartier dual of a finite Galois module

For a field `K` with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and a `G_K`-module `A`, the
**Cartier dual** of `A` is the `G_K`-module `A' = Hom(A, C_K)` of homomorphisms into
`C_K = (Kˢᵉᵖ)ˣ` (written additively), with `G_K` acting by `(g • φ)(a) = g • φ(g⁻¹ • a)`. It is
CFT_clean's internal-hom coefficient module `TateCohomology.homRep A C` at `C = C_K`, the
dualising object of local Tate duality.

The naive dual `Hom(A, ℤ)` loses all information when `A` is torsion. The Cartier dual does not:
every homomorphism from a finite `A` to `C_K` takes values in the `#A`-torsion of `C_K`, which is
the group `μ_{#A}` of `#A`-th roots of unity. Hence the inclusion `μ_{#A} ↪ C_K` induces an
isomorphism `Hom(A, μ_{#A}) ≅ Hom(A, C_K) = A'`: nothing is lost by dualising into `C_K`.

## Main definitions

* `LocalField.cartierDual`: the Cartier dual `A' = Hom(A, C_K)` of a `G_K`-module `A`.

## Main statements

* `LocalField.cartierDual_eq_hom_rootsOfUnity`: for `A` finite, postcomposition with the
  inclusion `μ_{#A} ↪ C_K` is an isomorphism `Hom(A, μ_{#A}) ≅ cartierDual K A`.

## Implementation notes

`LocalField.cartierDual` is a reducible alias of `TateCohomology.homRep A (unitsRep K)`
(`= (Rep.ihom A).obj (unitsRep K)`), so CFT_clean's duality pairings
(`TateCohomology.dualityPairing` and its variants), stated over `homRep A C`, apply to it
verbatim. The roots of unity `μ_m = rootsOfUnityRep K m` are the categorical kernel of the
`m`-th power map on `C_K`, so the comparison map is `(Rep.ihom A).map` of the kernel inclusion.
No hypothesis on `K` is needed: for any field, the `m`-torsion of `(Kˢᵉᵖ)ˣ` is `μ_m(Kˢᵉᵖ)`
(trivial `μ_p` in characteristic `p` included).

The statement uses the typed inclusion `SeparableClosure.rootsOfUnityRepIncl`, whose source is
`rootsOfUnityRep K m`, rather than the raw kernel inclusion `kernel.ι (nPowMap K m)`, whose
source is `kernel (nPowMap K m)`. Ascribing the raw inclusion the source `rootsOfUnityRep K m`
would make the statement typecheck only by unfolding the plain definition `rootsOfUnityRep`.
The proof goes through the kernel API stated beside these definitions
(`SeparableClosure.rootsOfUnityRepInclIsKernel`,
`SeparableClosure.exists_rootsOfUnityRepIncl_hom_apply_eq`), so it does not unfold
`rootsOfUnityRep` or `rootsOfUnityRepIncl` either.

The proof does not use that `A` is finite: for `A` infinite, `Nat.card A = 0` and
`μ_0 = C_K`, so the statement holds trivially. The hypothesis `[Finite A]` states the case the
blueprint node is about.

This file formalises the Stage 2 node `def:cartier-dual` of blueprint chapter `chap:poitou-tate`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §2

## Tags

Cartier dual, local Tate duality, roots of unity, Galois module
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SeparableClosure

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- The **Cartier dual** `A' = Hom(A, C_K)` of a `G_K`-module `A`: the internal hom
`TateCohomology.homRep A (unitsRep K)` into `C_K = (Kˢᵉᵖ)ˣ` (written additively), with `G_K`
acting by `(g • φ)(a) = g • φ(g⁻¹ • a)`. For `A` finite it agrees with `Hom(A, μ_{#A})`
(`LocalField.cartierDual_eq_hom_rootsOfUnity`); it is the dualising object of local Tate
duality. -/
-- blueprint: def:cartier-dual
noncomputable abbrev cartierDual (A : Rep ℤ G_K) : Rep ℤ G_K :=
  TateCohomology.homRep A (unitsRep K)

/-- **The Cartier dual of a finite module loses no torsion**: for a finite `G_K`-module `A`,
postcomposition with the inclusion `μ_{#A} ↪ C_K` of the `#A`-th roots of unity is an isomorphism
`Hom(A, μ_{#A}) ≅ Hom(A, C_K) = cartierDual K A`. The inclusion is
`rootsOfUnityRepIncl K (Nat.card A) : rootsOfUnityRep K (Nat.card A) ⟶ unitsRep K`, the kernel
inclusion of the `#A`-th power map.

The map is injective because the inclusion is, being a kernel inclusion
(`SeparableClosure.rootsOfUnityRepInclIsKernel`). It is surjective because `#A • a = 0` for every
`a ∈ A` (Lagrange), so every homomorphism `φ : A → C_K` satisfies `#A • φ(a) = φ(#A • a) = 0`,
i.e. takes values in the `#A`-torsion of `C_K`, which is the image of `μ_{#A}`
(`SeparableClosure.exists_rootsOfUnityRepIncl_hom_apply_eq`). -/
-- blueprint: def:cartier-dual
theorem cartierDual_eq_hom_rootsOfUnity (A : Rep ℤ G_K) [Finite A] :
    IsIso (Y := cartierDual K A) ((Rep.ihom A).map (rootsOfUnityRepIncl K (Nat.card A))) := by
  -- the inclusion `μ_{#A} ⟶ C_K` is injective, being a kernel inclusion
  have hmono := mono_of_isLimit_fork (rootsOfUnityRepInclIsKernel K (Nat.card A))
  rw [KernelFork.ι_ofι] at hmono
  have hinj : Function.Injective (rootsOfUnityRepIncl K (Nat.card A)).hom :=
    (Rep.mono_iff_injective _).1 hmono
  -- so postcomposition with it is injective
  have : Mono ((Rep.ihom A).map (rootsOfUnityRepIncl K (Nat.card A))) :=
    (Rep.mono_iff_injective _).2 fun φ ψ h =>
      LinearMap.ext fun a => hinj (LinearMap.congr_fun h a)
  -- every `φ : A → C_K` takes values in the `#A`-torsion of `C_K`, the image of `μ_{#A}`, and
  -- factors through `μ_{#A}` as the inverse of `μ_{#A} ≃ range` after the corestriction of `φ`
  have : Epi ((Rep.ihom A).map (rootsOfUnityRepIncl K (Nat.card A))) := by
    refine (Rep.epi_iff_surjective _).2 fun (φ : A →ₗ[ℤ] unitsRep K) => ?_
    let i := (rootsOfUnityRepIncl K (Nat.card A)).hom.toLinearMap
    have hmem (a : A) : φ a ∈ LinearMap.range i :=
      LinearMap.mem_range.2 <| exists_rootsOfUnityRepIncl_hom_apply_eq K (Nat.card A) <| by
        rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
    refine ⟨(LinearEquiv.ofInjective i hinj).symm.toLinearMap ∘ₗ φ.codRestrict _ hmem,
      LinearMap.ext fun a => ?_⟩
    exact LinearEquiv.ofInjective_symm_apply (f := i) (h := hinj) ⟨φ a, hmem a⟩
  exact isIso_of_mono_of_epi _

end LocalField
