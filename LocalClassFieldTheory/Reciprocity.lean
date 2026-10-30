/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.FormationModule

/-!
# Local reciprocity and Tate–Nakayama duality

Blueprint chapter `chap:deliverables`.

Feeding the local formation module `LocalField.formationModule K` to CFT_clean's abstract
machinery gives:

* the local reciprocity map `rec_K : Kˣ → G_Kᵃᵇ` (`ClassFieldTheory.recMul`), with dense image
  and kernel the universal norms;
* the finite norm residue isomorphism `Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`, sending a uniformiser to
  Frobenius for `L / K` unramified;
* the invariant map `Br(K) ≃+ ℚ/ℤ`;
* local Tate–Nakayama duality (`ClassFieldTheory.nakayamaTateProfinite`).
-/

@[expose] public section

open CategoryTheory ValuativeRel Module ClassFieldTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The **local reciprocity map** `rec_K : Kˣ → G_Kᵃᵇ`: CFT_clean's `recMul` for the local
formation module, precomposed with `Kˣ ≅ C_K^{G_K}` (`SeparableClosure.unitsRepInvariantsEquiv`). -/
-- blueprint: def:local-reciprocity
noncomputable def localReciprocityMap :
    Kˣ →* ContinuousCohomology.profiniteAbelianization Gal(SeparableClosure K/K) where
  toFun x := recMul (formationModule K)
    ((SeparableClosure.unitsRepInvariantsEquiv K).symm (Additive.ofMul x))
  map_one' := by simp [recMul]
  map_mul' x y := by simp [recMul]

/-- `rec_K(Kˣ)` is dense in `G_Kᵃᵇ`. -/
-- blueprint: thm:local-reciprocity-dense
theorem denseRange_localReciprocityMap : DenseRange (localReciprocityMap K) :=
  sorry

/-- The **universal norms** `N(K) = ⋂_L N_{L/K}(Lˣ) ≤ Kˣ`, over the finite Galois extensions
`L / K` inside `Kˢᵉᵖ`. -/
-- blueprint: def:universal-norm-subgroup
noncomputable def universalNormSubgroup : Subgroup Kˣ :=
  ⨅ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L)
    (_ : IsGalois K L), (Units.map (Algebra.norm K : L →* K)).range

/-- **Kernel of local reciprocity**: `rec_K(x) = 1` iff `x` is a universal norm. -/
-- blueprint: thm:local-reciprocity-ker
theorem localReciprocityMap_eq_one_iff (x : Kˣ) :
    localReciprocityMap K x = 1 ↔ x ∈ universalNormSubgroup K :=
  sorry

/-- **Finite local reciprocity** (the norm residue isomorphism): for `L / K` finite Galois,
`Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`. -/
-- blueprint: thm:finite-local-reciprocity
noncomputable def normResidueMulEquiv (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] :
    Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range ≃* Abelianization Gal(L/K) :=
  sorry

/-- **Unramified normalisation**: for `L / K` unramified and `x ∈ Kˣ`, the norm residue
isomorphism sends the class of `x` to `Frob_{L/K} ^ v_K(x)`; in particular a uniformiser maps to
Frobenius. (Sign convention: blueprint `rem:sign-convention`.) -/
-- blueprint: thm:local-reciprocity-unramified
theorem normResidueMulEquiv_unramified (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    [IsGalois K L] (h : IsUnramified K L) (x : Kˣ) :
    normResidueMulEquiv K L (QuotientGroup.mk x) =
      Abelianization.of (frobenius K L ^ addVal K (Additive.ofMul x)) :=
  sorry

/-- The **local invariant map on the Brauer group**: an additive isomorphism
`inv_K : Br(K) = Ĥ²(G_K, (Kˢᵉᵖ)ˣ) ≃+ ℚ/ℤ`, restricting to `inv_{L/K}` on the image of each layer
`H²(Gal(L/K), Lˣ)`. -/
-- blueprint: thm:brauer-iso
noncomputable def brauerAddEquiv :
    ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 ≃+ QModZ :=
  sorry

/-- **Local Tate–Nakayama duality**: for a finitely generated `ℤ`-free discrete `G_K`-module `A`
and `i ∈ ℤ`, the topological isomorphism
`Ĥⁱ(G_K, Hom(A, (Kˢᵉᵖ)ˣ)) ≃ Ĥ²⁻ⁱ(G_K, A)^∨`: CFT_clean's `nakayamaTateProfinite` for the local
formation module. -/
-- blueprint: def:tate-nakayama-duality
noncomputable def tateNakayamaDuality (A : Rep ℤ Gal(SeparableClosure K/K)) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : ContinuousCohomology.IsDiscrete A) (i : ℤ) :=
  nakayamaTateProfinite A hA (formationModule K) i

/-- The universal norms of a local field are trivial. -/
-- blueprint: thm:universal-norms-trivial
theorem universalNormSubgroup_eq_bot : universalNormSubgroup K = ⊥ :=
  sorry

/-- The local reciprocity map is injective. -/
-- blueprint: thm:universal-norms-trivial
theorem localReciprocityMap_injective : Function.Injective (localReciprocityMap K) :=
  sorry

end LocalField
