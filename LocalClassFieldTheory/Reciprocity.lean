/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.FormationModule
public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Reciprocity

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

open CategoryTheory CategoryTheory.Limits ValuativeRel Module ClassFieldTheory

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
`Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ`. It is induced by CFT_clean's reciprocity homomorphism
`ClassFieldTheory.finiteRec` of the class module `Lˣ` (`LocalField.isClassModule_units`) at a
cocycle representing the fundamental class `u_{L/K}` (`LocalField.fundamentalClass`),
precomposed with `Kˣ → (Lˣ)^{Gal(L/K)} = H⁰(Gal(L/K), Lˣ)`. That this map kills the norms and
induces a bijection is the content of the node. -/
-- blueprint: thm:finite-local-reciprocity
noncomputable def normResidueMulEquiv (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] :
    Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range ≃* Abelianization Gal(L/K) :=
  letI : DecidableEq Gal(L/K) := Classical.decEq _
  -- a cocycle `c` representing `u_{L/K}`
  have hc := (ModuleCat.epi_iff_surjective
    (groupCohomology.H2π (Rep.ofAlgebraAutOnUnits K L))).1 inferInstance (fundamentalClass K L)
  have hγ : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits K L)
      (TateCohomology.tateClassOfCocycle (Rep.ofAlgebraAutOnUnits K L) hc.choose) := by
    have h := isFundamentalClass_fundamentalClass K L
    rw [← hc.choose_spec] at h
    exact h
  -- `Kˣ → (Lˣ)^{Gal(L/K)}`, `x ↦ x`
  let ι : Additive Kˣ →+ (Rep.ofAlgebraAutOnUnits K L).ρ.invariants :=
    { toFun := fun x => ⟨Additive.ofMul (Units.map (algebraMap K L : K →* L) x.toMul),
        fun σ => Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
      map_zero' := Subtype.ext <| Additive.toMul.injective <| Units.ext (map_one _)
      map_add' := fun _ _ =>
        Subtype.ext <| Additive.toMul.injective <| Units.ext (map_mul _ _ _) }
  -- `Kˣ → (Lˣ)^{Gal(L/K)} ≅ H⁰(Gal(L/K), Lˣ) → Gal(L/K)ᵃᵇ`
  let rec_L : Additive Kˣ →+ Additive (Abelianization Gal(L/K)) :=
    ((finiteRec (Rep.ofAlgebraAutOnUnits K L) hc.choose (isClassModule_units K L)
      hγ).hom.toAddMonoidHom.comp
        (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom.toAddMonoidHom).comp ι
  MulEquiv.ofBijective
    (QuotientGroup.lift _ (MonoidHom.toAdditive.symm rec_L) sorry)
    sorry

/-- **Unramified normalisation**: for `L / K` unramified and `x ∈ Kˣ`, the norm residue
isomorphism sends the class of `x` to `Frob_{L/K} ^ v_K(x)`; in particular a uniformiser maps to
Frobenius. (Sign convention: blueprint `rem:sign-convention`; checked against
`ClassFieldTheory.finrec_nakayama_map_spec`, the sign is `+`.) -/
-- blueprint: thm:local-reciprocity-unramified
theorem normResidueMulEquiv_unramified (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    [IsGalois K L] (h : IsUnramified K L) (x : Kˣ) :
    normResidueMulEquiv K L (QuotientGroup.mk x) =
      Abelianization.of (frobenius K L ^ addVal K (Additive.ofMul x)) :=
  sorry

/-- The **local invariant map on the Brauer group**: an additive isomorphism
`inv_K : Br(K) = Ĥ²(G_K, (Kˢᵉᵖ)ˣ) ≃+ ℚ/ℤ`, restricting to `inv_{L/K}` on the image of each layer
`H²(Gal(L/K), Lˣ)` (`LocalField.brauerAddEquiv_apply_layer`; together with
`LocalField.brauer_split_unramified` this determines it). -/
-- blueprint: thm:brauer-iso
noncomputable def brauerAddEquiv :
    ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 ≃+ QModZ :=
  sorry

/-- `inv_K` restricts to `inv_{L/K}` on each layer: for an open normal `U ⊴ G_K` with fixed field
`L = F_U` and `x ∈ H²(G_K/U, C_K^U)`, the image of `x` in `Br(K)` (the colimit coprojection of
CFT_clean's finite layer system) has invariant `inv_{F_U/K}(x)`, with `x` read in
`H²(Gal(F_U/K), F_Uˣ)` through the layer bridge `SeparableClosure.quotientCohH2UnitsIso`. -/
-- blueprint: thm:brauer-iso
theorem brauerAddEquiv_apply_layer (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
    (x : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2) :
    haveI : FiniteDimensional K
        (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
      SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
    haveI := SeparableClosure.isGalois_fixedField K U
    brauerAddEquiv K
        ((colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2)
            (Opposite.op U) ≫
          eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom x) =
      (inv K (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        ((SeparableClosure.quotientCohH2UnitsIso K U).hom.hom x) : QModZ) :=
  sorry

/-- **Local Tate–Nakayama duality**: for a finitely generated `ℤ`-free discrete `G_K`-module `A`
and `i ∈ ℤ`, the topological isomorphism
`Ĥⁱ(G_K, Hom(A, (Kˢᵉᵖ)ˣ)) ≃ Ĥ²⁻ⁱ(G_K, A)^∨`: CFT_clean's `nakayamaTateProfinite` for the local
formation module. -/
-- blueprint: def:tate-nakayama-duality
noncomputable def tateNakayamaDuality (A : Rep ℤ Gal(SeparableClosure K/K)) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : ContinuousCohomology.IsDiscrete A) (i : ℤ) :
    letI := homTateTopologyAll A hA (formationModule K) i
    letI := aSideTopology A (2 - i)
    ContinuousAddEquiv
      (ContinuousCohomology.tateProfinite ((Rep.ihom A).obj (SeparableClosure.unitsRep K)) i)
      (Additive (PontryaginDual (Multiplicative
        (ContinuousCohomology.tateProfinite A (2 - i))))) :=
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
