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

end LocalField

namespace groupCohomology

variable (K : Type) [Field K]

/-- For `L / K` finite Galois and `y ∈ Lˣ`, the norm `∑_σ σ • y` of the `Gal(L/K)`-module `Lˣ`
(`Rep.ofAlgebraAutOnUnits K L`) is `N_{L/K}(y)`, for any `Fintype` structure on `Gal(L/K)`. -/
theorem ofAlgebraAutOnUnits_norm_apply (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [Fintype Gal(L/K)] (y : Lˣ) :
    ((Additive.toMul ((Rep.ofAlgebraAutOnUnits K L).ρ.norm (Additive.ofMul y)) : Lˣ) : L) =
      algebraMap K L (Algebra.norm K (y : L)) := by
  cases Subsingleton.elim ‹Fintype Gal(L/K)› (AlgEquiv.fintype K L)
  exact groupCohomology.norm_ofAlgebraAutOnUnits_eq y

end groupCohomology

namespace ClassFieldTheory

variable (K : Type) [Field K]

/-- The kernel of CFT_clean's `finiteRec` for the class module `Lˣ`, read on
`Kˣ ⊆ (Lˣ)^{Gal(L/K)}`: for `v ∈ (Lˣ)^{Gal(L/K)}` the image of `x ∈ Kˣ`, `rec(v) = 0` iff
`x ∈ N_{L/K}(Lˣ)`. -/
theorem finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [DecidableEq Gal(L/K)]
    (c : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K L))
    (hC : TateCohomology.IsClassModule (Rep.ofAlgebraAutOnUnits K L))
    (hγ : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits K L)
      (TateCohomology.tateClassOfCocycle (Rep.ofAlgebraAutOnUnits K L) c))
    (x : Kˣ) (v : (Rep.ofAlgebraAutOnUnits K L).ρ.invariants)
    (hv : v.1 = (Additive.ofMul (Units.map (algebraMap K L : K →* L) x) : Additive Lˣ)) :
    (finiteRec _ c hC hγ).hom ((groupCohomology.H0Iso _).inv.hom v) = 0 ↔
      x ∈ (Units.map (Algebra.norm K : L →* K)).range := by
  have hinj : Function.Injective (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hnorm (y : (Rep.coinvariantsFunctor ℤ Gal(L/K)).obj (Rep.ofAlgebraAutOnUnits K L)) :
      (TateCohomology.tateH0Norm (Rep.ofAlgebraAutOnUnits K L)).hom
        ((groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom y) =
      (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom
        ((TateCohomology.normCoinvariantsToInvariants (Rep.ofAlgebraAutOnUnits K L)).hom y) := by
    have hcomp : (groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv ≫
        TateCohomology.tateH0Norm (Rep.ofAlgebraAutOnUnits K L) =
        TateCohomology.normCoinvariantsToInvariants (Rep.ofAlgebraAutOnUnits K L) ≫
          (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv := by
      rw [TateCohomology.tateH0Norm_eq_H0Iso_comp, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    exact congrArg (fun m => m.hom y) hcomp
  rw [← LinearMap.mem_ker, finiteRec_ker, normSubmodule, LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
      ((Rep.coinvariantsMk ℤ _).app (Rep.ofAlgebraAutOnUnits K L))).1 inferInstance
        ((groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).hom.hom z)
    have hz' : z = (groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom
        (((Rep.coinvariantsMk ℤ _).app (Rep.ofAlgebraAutOnUnits K L)).hom y) := by
      rw [hy, ModuleCat.inv_hom_apply]
    rw [hz', hnorm] at hz
    have hval := congrArg Subtype.val (hinj hz)
    rw [TateCohomology.normCoinvariantsToInvariants_coinvariantsMk] at hval
    refine ⟨Additive.toMul y, Units.ext <| (algebraMap K L).injective ?_⟩
    have hx : algebraMap K L x = ((Additive.toMul (v.1 : Additive Lˣ) : Lˣ) : L) := by
      rw [hv]; rfl
    rw [hx, ← hval]
    let : Fintype Gal(L/K) := Fintype.ofFinite _
    exact (groupCohomology.ofAlgebraAutOnUnits_norm_apply K L (Additive.toMul y)).symm
  · rintro ⟨y, rfl⟩
    refine ⟨(groupHomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom
      (((Rep.coinvariantsMk ℤ _).app (Rep.ofAlgebraAutOnUnits K L)).hom (Additive.ofMul y)), ?_⟩
    rw [hnorm]
    congr 1
    apply Subtype.ext
    refine (TateCohomology.normCoinvariantsToInvariants_coinvariantsMk
      (Rep.ofAlgebraAutOnUnits K L)
      ((Additive.ofMul y : Additive Lˣ) : (Rep.ofAlgebraAutOnUnits K L).V)).trans ?_
    apply Additive.toMul.injective
    apply Units.ext
    let : Fintype Gal(L/K) := Fintype.ofFinite _
    refine (groupCohomology.ofAlgebraAutOnUnits_norm_apply K L y).trans ?_
    rw [hv]
    rfl

end ClassFieldTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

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
  -- the kernel of `rec_L` is exactly the norm group
  have hker (x : Kˣ) : MonoidHom.toAdditive.symm rec_L x = 1 ↔
      x ∈ (Units.map (Algebra.norm K : L →* K)).range :=
    toMul_eq_one.trans (finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff K hc.choose
      (isClassModule_units K L) hγ x (ι (Additive.ofMul x)) rfl)
  MulEquiv.ofBijective
    (QuotientGroup.lift _ (MonoidHom.toAdditive.symm rec_L) fun x hx => (hker x).2 hx)
    ⟨(injective_iff_map_eq_one _).2 fun q => QuotientGroup.induction_on q fun x hx =>
        (QuotientGroup.eq_one_iff x).2 ((hker x).1 hx),
      fun a => by
        obtain ⟨h, hh⟩ := finiteRec_surjective (Rep.ofAlgebraAutOnUnits K L) hc.choose
          (isClassModule_units K L) hγ (Additive.ofMul a)
        generalize hw : (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).hom.hom h = w
        obtain ⟨k, hk⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
          ((Additive.toMul (w.1 : Additive Lˣ) : Lˣ) : L)).2 fun σ =>
            congrArg (fun u : Additive Lˣ => ((Additive.toMul u : Lˣ) : L)) (w.2 σ)
        have hk0 : k ≠ 0 := by
          rintro rfl
          rw [map_zero] at hk
          exact (Additive.toMul (w.1 : Additive Lˣ)).ne_zero hk.symm
        refine ⟨QuotientGroup.mk (Units.mk0 k hk0), ?_⟩
        have hι : ι (Additive.ofMul (Units.mk0 k hk0)) = w :=
          Subtype.ext <| Additive.toMul.injective <| Units.ext hk
        have hrec : (finiteRec _ _ (isClassModule_units K L) hγ).hom
            ((groupCohomology.H0Iso _).inv.hom (ι (Additive.ofMul (Units.mk0 k hk0)))) =
              Additive.ofMul a := by
          rw [hι, ← hw, ModuleCat.inv_hom_apply]
          exact hh
        exact congrArg Additive.toMul hrec⟩

end LocalField

/-- The `G`-map `ℤ → C`, `m ↦ m • a`, attached to an invariant `a ∈ Cᴳ` (`ℤ` with trivial
action). -/
noncomputable def Rep.intHomOfInvariant {G : Type} [Group G] (C : Rep.{0} ℤ G)
    (a : C.ρ.invariants) : Rep.trivial ℤ G ℤ ⟶ C :=
  Rep.ofHom
    { toLinearMap := LinearMap.toSpanSingleton ℤ C a.1
      isIntertwining' := fun g => by
        ext
        simp [a.2 g] }

/-- Characters `H¹(G, ℚ/ℤ) = Hom(Gᵃᵇ, ℚ/ℤ)` separate the points of `Gᵃᵇ`. -/
theorem TateCohomology.eq_of_hOneQModZIsoHom_apply_eq {G : Type} [Group G]
    {σ₀ σ₁ : Additive (Abelianization G)}
    (h : ∀ χ : groupCohomology (TateCohomology.QZMod (G := G)) 1,
      (hOneQModZIsoHom G).hom.hom χ σ₀ = (hOneQModZIsoHom G).hom.hom χ σ₁) : σ₀ = σ₁ := by
  rw [← sub_eq_zero]
  refine CharacterModule.eq_zero_of_character_apply fun c' => ?_
  let ψ : Additive (Abelianization G) →ₗ[ℤ] ℚ ⧸ Submodule.span ℤ {(1 : ℚ)} :=
    qModAddCircleEquiv.symm.toLinearMap ∘ₗ c'.toIntLinearMap
  have hψ := h ((hOneQModZIsoHom G).inv.hom ψ)
  rw [Iso.inv_hom_id_apply] at hψ
  have : c' σ₀ = c' σ₁ := by
    have := congrArg qModAddCircleEquiv hψ
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at this
    exact this
  rw [map_sub, this, sub_self]

namespace ClassFieldTheory

open MonoidalCategory TateCohomology groupCohomology

/-- **The reciprocity map against characters.** Let `C` be a class module for the finite group
`G` with fundamental class `[c]`, and let `I : H²(G, C) → ℚ/ℤ` be additive with
`I([c]) = 1/#G`. For `a ∈ Cᴳ` and a character `χ ∈ H¹(G, ℚ/ℤ)`,
`χ(rec_G(a)) = I(f_a* (δχ))`, where `f_a : ℤ → C` is `m ↦ m • a` and `δ : H¹(G, ℚ/ℤ) ≅ H²(G, ℤ)`.
This unwinds CFT_clean's characterising identity `finrec_nakayama_map_spec`
(`χ(σ) = inv(ρ(σ) ∪ δχ)`): `ρ(rec_G(a))` is the class of `a = f_a*(1)` in `Ĥ⁰(G, C)`, and
`f_a*(1) ∪ δχ = f_a*(1 ∪ δχ) = f_a*(δχ)` by functoriality and unitality of the cup product. -/
theorem hOneQModZIsoHom_finiteRec_H0Iso_inv {G : Type} [Group G] [Finite G]
    [DecidableEq G] (C : Rep.{0} ℤ G) (c : cocycles₂ C) (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (I : groupCohomology C 2 →+ ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
    (hI : I ((groupCohomology.H2π C).hom c) = Submodule.Quotient.mk ((1 : ℚ) / Nat.card G))
    (a : C.ρ.invariants) (χ : groupCohomology (QZMod (G := G)) 1) :
    (hOneQModZIsoHom G).hom.hom χ
        ((finiteRec C c hC hγ).hom ((groupCohomology.H0Iso C).inv.hom a)) =
      I ((groupCohomology.map (MonoidHom.id G) (Rep.intHomOfInvariant C a) 2).hom
        ((hTwoZIsoHOneQModZ G).inv.hom χ)) := by
  let : Fintype G := Fintype.ofFinite G
  set f := Rep.intHomOfInvariant C a
  -- `ρ(rec(a))` is the class of `a` in `Ĥ⁰(G, C)`
  have h1 : (rho C c hC hγ).hom.hom
      ((finiteRec C c hC hγ).hom ((groupCohomology.H0Iso C).inv.hom a)) =
      (tateH0ToTateZero C).hom ((groupCohomology.H0Iso C).inv.hom a) := by
    simp only [finiteRec, recProjection, reciprocityIso, rhoNormQuot, tateH0ToTateZero,
      Iso.symm_hom, Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact Iso.inv_hom_id_apply _ _
  -- the class of `a` is the image of `1 ∈ Ĥ⁰(G, ℤ)` under `f : ℤ → C`
  have h2 : (tateH0ToTateZero C).hom ((groupCohomology.H0Iso C).inv.hom a) =
      ((tateCohomologyFunctor 0).map f).hom groupCohomology.tateFundamentalClass := by
    let one1 : (𝟙_ (Rep ℤ G)).ρ.invariants :=
      ⟨(1 : ℤ), by rw [Representation.mem_invariants]; intro g; simp⟩
    have hnat : (tateH0ToTateZero C).hom
        ((groupCohomology.map (MonoidHom.id G) f 0).hom
          ((groupCohomology.H0Iso (𝟙_ (Rep ℤ G))).inv.hom one1)) =
        ((tateCohomologyFunctor 0).map f).hom
          ((tateH0ToTateZero (𝟙_ (Rep ℤ G))).hom
            ((groupCohomology.H0Iso (𝟙_ (Rep ℤ G))).inv.hom one1)) :=
      congrArg (fun φ => φ.hom ((groupCohomology.H0Iso (𝟙_ (Rep ℤ G))).inv.hom one1))
        (tateH0ToTateZero_naturality f)
    have h0 : (groupCohomology.map (MonoidHom.id G) f 0).hom
        ((groupCohomology.H0Iso (𝟙_ (Rep ℤ G))).inv.hom one1) =
        (groupCohomology.H0Iso C).inv.hom a := by
      apply (ModuleCat.mono_iff_injective (groupCohomology.H0Iso C).hom).1 inferInstance
      rw [← ModuleCat.comp_apply, groupCohomology.map_id_comp_H0Iso_hom, ModuleCat.comp_apply,
        Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
      apply Subtype.ext
      simp only [Rep.invariantsFunctor, f, Rep.intHomOfInvariant, one1]
      exact @one_smul _ _ _ C.hV2.toMulAction _
    rw [← h0]
    exact hnat
  -- `f_*(1) ∪ β = f_*(β)`: functoriality of the cup product and `1 ∪ β = β`
  have h3 : ∀ β : tateCohomology (Zrep (G := G)) 2, (nakayamaCup C).hom
        (((tateCohomologyFunctor 0).map f).hom tateFundamentalClass ⊗ₜ[ℤ] β) =
      ((tateCohomologyFunctor 2).map f).hom β := by
    intro β
    have hsq : MonoidalCategory.tensorHom f (𝟙 (Zrep (G := G))) ≫ trivPairing C =
        trivPairing (Zrep (G := G)) ≫ f := by
      rw [trivPairing, trivPairing, MonoidalCategory.tensorHom_id]
      exact MonoidalCategory.rightUnitor_naturality f
    have hfun := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G)).functorial
      f (𝟙 (Zrep (G := G))) f (trivPairing (Zrep (G := G))) (trivPairing C) hsq 0 2
    rw [CategoryTheory.Functor.map_id] at hfun
    have key := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfun)
      (tateFundamentalClass ⊗ₜ[ℤ] β)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
      ModuleCat.hom_id] at key
    have hunit := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (groupCohomology.tateCup_left_unitor (k := ℤ) (G := G) (𝟙_ (Rep ℤ G)) 2)) β
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_coe,
      id_eq, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply] at hunit
    have hone : (oneHom (k := ℤ) (G := G)).hom 1 = tateFundamentalClass := by
      rw [oneHom_apply]
      exact @one_smul _ _ _ (tateCohomology (𝟙_ (Rep ℤ G)) 0).isModule.toMulAction _
    have he : ∀ (X : Rep ℤ G) (h : tateCohomology X (0 + 2) = tateCohomology X 2) x,
        (eqToHom h).hom x = x := fun _ _ _ => rfl
    rw [unitors_equal, he, hone] at hunit
    simp only [nakayamaCup, ModuleCat.hom_comp, LinearMap.comp_apply, he]
    refine key.trans ?_
    exact congrArg (fun y => ((tateCohomologyFunctor 2).map f).hom y) hunit
  -- `inv` of `Ĥ²(G, C)` against `I`: both send the fundamental class to `1 / #G`
  have h5 : ∀ y, zmodQZ (G := G) (invTop C c hC hγ y) =
      I ((tateCohomologyIsoGroupCohomology C 2).hom.hom y) := by
    intro y
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((isFundamentalClass_iff C _).1 hγ ▸ AddSubgroup.mem_top y)
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, invTop_tateClass, tateClassOfCocycle,
      Iso.inv_hom_id_apply, hI]
    congr 1
    simpa using zmodQZ_intCast (G := G) 1
  have hs := congrArg (zmodQZ (G := G)) (finrec_nakayama_map_spec C c hC hγ
    ((finiteRec C c hC hγ).hom ((groupCohomology.H0Iso C).inv.hom a)) χ)
  rw [charEval, zmodQZ_zmodQZTorsionEquiv_symm, h1, h2, h3, h5] at hs
  refine hs.trans (congrArg I ?_)
  have h6 : (tateCohomologyIsoGroupCohomology C 2).hom.hom
      (((tateCohomologyFunctor 2).map f).hom ((deltaIso (G := G)).hom.hom χ)) =
      (groupCohomology.map (MonoidHom.id G) f 2).hom
        ((tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2).hom.hom
          ((deltaIso (G := G)).hom.hom χ)) :=
    congrArg (fun φ => φ.hom ((deltaIso (G := G)).hom.hom χ))
      (tateCohomologyFunctor_map_comp_isoGroupCohomology (k := ℤ) f 2)
  rw [h6]
  congr 1
  simp only [deltaIso, Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact Iso.inv_hom_id_apply (tateCohomologyIsoGroupCohomology (Zrep (G := G)) 2) _

end ClassFieldTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Unramified normalisation**: for `L / K` unramified and `x ∈ Kˣ`, the norm residue
isomorphism sends the class of `x` to `Frob_{L/K} ^ v_K(x)`; in particular a uniformiser maps to
Frobenius. (Sign convention: blueprint `rem:sign-convention`; checked against
`ClassFieldTheory.finrec_nakayama_map_spec`, the sign is `+`.) -/
-- blueprint: thm:local-reciprocity-unramified
theorem normResidueMulEquiv_unramified (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    [IsGalois K L] (h : IsUnramified K L) (x : Kˣ) :
    normResidueMulEquiv K L (QuotientGroup.mk x) =
      Abelianization.of (frobenius K L ^ addVal K (Additive.ofMul x)) := by
  let : DecidableEq Gal(L/K) := Classical.decEq _
  -- `ℚ ⧸ span ℤ {1} ≃+ ℚ/ℤ`
  let E := QuotientAddGroup.quotientAddEquivOfEq
    (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))
  -- `x` as an element of `(Lˣ)^{Gal(L/K)}`
  let a : (Rep.ofAlgebraAutOnUnits K L).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap K L : K →* L) x),
      fun σ => Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  have key : ∀ (c : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K L))
      (hc : (groupCohomology.H2π _).hom c = fundamentalClass K L)
      (hγ : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits K L)
        (TateCohomology.tateClassOfCocycle (Rep.ofAlgebraAutOnUnits K L) c)),
      (finiteRec (Rep.ofAlgebraAutOnUnits K L) c (isClassModule_units K L) hγ).hom
          ((groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom a) =
        Additive.ofMul (Abelianization.of (frobenius K L ^ addVal K (Additive.ofMul x))) := by
    intro c hc hγ
    -- `I = inv_{L/K}`, read in `ℚ ⧸ span ℤ {1}`
    let I : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2 →+ ℚ ⧸ Submodule.span ℤ {(1 : ℚ)} :=
      E.symm.toAddMonoidHom.comp ((cyclicTarget (finrank K L)).subtype.comp
        (inv K L).toAddMonoidHom)
    have hIapp : ∀ z, I z = E.symm (inv K L z : QModZ) := fun _ => rfl
    have hI : I ((groupCohomology.H2π _).hom c) =
        Submodule.Quotient.mk ((1 : ℚ) / Nat.card Gal(L/K)) := by
      rw [hIapp, hc, fundamentalClass, AddEquiv.apply_symm_apply, IsGalois.card_aut_eq_finrank]
      rfl
    refine TateCohomology.eq_of_hOneQModZIsoHom_apply_eq fun χ => ?_
    rw [hOneQModZIsoHom_finiteRec_H0Iso_inv _ c _ hγ I hI a χ]
    set y := (TateCohomology.hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ
    set n := addVal K (Additive.ofMul x)
    -- `v_L ∘ (m ↦ x^m) = v_K(x) • id` on `ℤ`, as `e(L/K) = 1`
    have hv : Rep.intHomOfInvariant _ a ≫ (unitsShortComplex K L).g =
        n • 𝟙 (Rep.trivial ℤ Gal(L/K) ℤ) := by
      ext
      have hx : addVal L ((1 : ℤ) • Additive.ofMul (Units.map (algebraMap K L : K →* L) x)) =
          n • (1 : ℤ) := by
        rw [one_smul, addVal_algebraMap, (isUnramified_iff_ramificationIdx_eq_one K L).mp h,
          smul_eq_mul, mul_one]
        simp only [Nat.cast_one, one_mul, n]
      exact hx
    have hz : ((groupCohomology.functor ℤ Gal(L/K) 2).map (unitsShortComplex K L).g).hom
        ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom y) =
          n • y := by
      have := congrArg (fun φ => φ.hom y)
        ((groupCohomology.functor ℤ Gal(L/K) 2).map_comp (Rep.intHomOfInvariant _ a)
          (unitsShortComplex K L).g)
      refine this.symm.trans ?_
      simp only [hv]
      exact groupCohomology.map_id_zsmul_apply _ 2 y
    have hH2 : ∀ g, groupCohomology.H2TrivialIntAddEquiv Gal(L/K) y g =
        E ((groupCohomology.H1IsoOfIsTrivial TateCohomology.QZMod).hom.hom χ g) := by
      intro g
      simp only [groupCohomology.H2TrivialIntAddEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk,
        Iso.toLinearMap_toLinearEquiv, Iso.trans_hom, ModuleCat.hom_comp, AddHom.toFun_eq_coe,
        LinearMap.coe_toAddHom, LinearMap.coe_comp, LinearEquiv.invFun_eq_symm, Equiv.coe_fn_mk,
        Function.comp_apply, Iso.inv_hom_id_apply, y]
      rfl
    have hL : ∀ g, (TateCohomology.hOneQModZIsoHom Gal(L/K)).hom.hom χ
        (Additive.ofMul (Abelianization.of g)) =
        (groupCohomology.H1IsoOfIsTrivial TateCohomology.QZMod).hom.hom χ (Additive.ofMul g) := by
      intro g
      have hAb : ∀ ψ : Additive Gal(L/K) →+ ℚ ⧸ Submodule.span ℤ {(1 : ℚ)},
          TateCohomology.homAbelianizationAddEquiv Gal(L/K) _ ψ
            (Additive.ofMul (Abelianization.of g)) = ψ (Additive.ofMul g) := by
        intro ψ
        conv_rhs =>
          rw [← (TateCohomology.homAbelianizationAddEquiv Gal(L/K) _).symm_apply_apply ψ]
        rfl
      exact hAb _
    have hinv : (inv K L ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
        y) : QModZ) = n • groupCohomology.H2TrivialIntAddEquiv Gal(L/K) y
          (Additive.ofMul (frobenius K L)) := by
      rw [inv_eq_invUnramified K L h, coe_invUnramified_apply]
      refine (congrArg (fun w => groupCohomology.H2TrivialIntAddEquiv Gal(L/K) w
        (Additive.ofMul (frobenius K L))) hz).trans ?_
      rw [map_zsmul, AddMonoidHom.smul_apply]
    rw [hIapp, hinv, hH2, map_zsmul E.symm, hL, ofMul_zpow, map_zsmul]
    exact congrArg (n • ·) (E.symm_apply_apply _)
  rw [normResidueMulEquiv]
  refine key _ ?_ _
  exact Exists.choose_spec (p := fun c => (groupCohomology.H2π _).hom c = fundamentalClass K L) _

/-- The invariant map on the layer `H²(G_K/U, C_K^U)` of the colimit system defining `Br(K)`:
`x ↦ inv_{F_U/K}(x)`, with `x` read in `H²(Gal(F_U/K), F_Uˣ)` through the layer bridge
`SeparableClosure.quotientCohH2UnitsIso`. -/
-- blueprint: thm:brauer-iso
noncomputable def brauerLayerInv (U : OpenNormalSubgroup Gal(SeparableClosure K/K)) :
    groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2 →ₗ[ℤ] QModZ :=
  haveI : FiniteDimensional K
      (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
  haveI := SeparableClosure.isGalois_fixedField K U
  letI f : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2 →+ QModZ :=
    (AddSubgroup.subtype _).comp ((inv K (IntermediateField.fixedField
      (U : Subgroup Gal(SeparableClosure K/K)))).toAddMonoidHom.comp
        (SeparableClosure.quotientCohH2UnitsIso K U).hom.hom.toAddMonoidHom)
  { f with
    map_smul' := fun n x => (congrArg f (int_smul_eq_zsmul _ n x)).trans (map_zsmul f n x) }

/-- Unfolding `LocalField.brauerLayerInv`. -/
-- blueprint: thm:brauer-iso
theorem brauerLayerInv_apply (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
    (x : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2) :
    haveI : FiniteDimensional K
        (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
      SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
    haveI := SeparableClosure.isGalois_fixedField K U
    brauerLayerInv K U x =
      (inv K (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        ((SeparableClosure.quotientCohH2UnitsIso K U).hom.hom x) : QModZ) :=
  rfl

/-- The layer invariant maps are compatible with the inflations of the colimit system
(`LocalField.inv_inf` transported along the layer bridge). -/
-- blueprint: thm:brauer-iso
theorem brauerLayerInv_inflationMap {U V : OpenNormalSubgroup Gal(SeparableClosure K/K)}
    (h : (V : Subgroup Gal(SeparableClosure K/K)) ≤ U)
    (x : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2) :
    brauerLayerInv K V ((ContinuousCohomology.inflationMap h 2).hom x) = brauerLayerInv K U x := by
  have : FiniteDimensional K
      (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
  have : FiniteDimensional K
      (IntermediateField.fixedField (V : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K V.toOpenSubgroup
  have := SeparableClosure.isGalois_fixedField K U
  have := SeparableClosure.isGalois_fixedField K V
  let := SeparableClosure.fixedFieldAlgebra K h
  have : IsScalarTower K (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))
      (IntermediateField.fixedField (V : Subgroup Gal(SeparableClosure K/K))) :=
    .of_algebraMap_eq fun _ => rfl
  rw [brauerLayerInv_apply, brauerLayerInv_apply,
    SeparableClosure.quotientCohH2UnitsIso_inflationMap]
  exact inv_inf K _ _ _

/-- The layer invariant maps as a cocone on CFT_clean's finite layer system, with vertex
`ℚ/ℤ`. -/
-- blueprint: thm:brauer-iso
noncomputable def brauerInvCocone :
    Cocone (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2) where
  pt := ModuleCat.of ℤ QModZ
  ι :=
    { app U := ModuleCat.ofHom (brauerLayerInv K U.unop)
      naturality U V f := by
        ext x
        exact brauerLayerInv_inflationMap K _ x }

/-- The invariant map `Br(K) → ℚ/ℤ`: the colimit of the layer invariant maps. -/
-- blueprint: thm:brauer-iso
noncomputable def brauerInv :
    ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 ⟶ (brauerInvCocone K).pt :=
  eqToHom (show ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 =
      colimit (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2) from
    ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)) ≫
    colimit.desc _ (brauerInvCocone K)

/-- On the image of the layer `U`, `LocalField.brauerInv` is the layer invariant map. -/
-- blueprint: thm:brauer-iso
theorem brauerInv_apply_layer (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
    (x : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
      (U : Subgroup Gal(SeparableClosure K/K))) 2) :
    (brauerInv K).hom
        ((colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2)
            (Opposite.op U) ≫
          eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom x) =
      ((brauerInvCocone K).ι.app (Opposite.op U)).hom x := by
  have h : ∀ z, (eqToHom (show ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 =
      colimit (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2) from
        ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide))).hom
      ((eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom z) = z :=
    fun z => by
      rw [← ModuleCat.comp_apply, eqToHom_trans]
      rfl
  exact (congrArg (colimit.desc _ (brauerInvCocone K)).hom (h _)).trans
    (colimit.ι_desc_apply (brauerInvCocone K) (Opposite.op U) x)

/-- `Br(K) → ℚ/ℤ` is injective: each class comes from a layer, on which `inv` is injective. -/
-- blueprint: thm:brauer-iso
theorem brauerInv_injective : Function.Injective (brauerInv K).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hD := ContinuousCohomology.tateProfinite_of_pos (SeparableClosure.unitsRep K) 2 (by decide)
  obtain ⟨U, y, hy⟩ := Concrete.colimit_exists_rep
    (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2) ((eqToHom hD).hom x)
  induction U using Opposite.rec with | op U => ?_
  have hx' : x = ((colimit.ι (ContinuousCohomology.finiteLayerSystem
      (SeparableClosure.unitsRep K) 2) (Opposite.op U) ≫ eqToHom hD.symm).hom y) := by
    rw [ModuleCat.comp_apply, hy, ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl,
      ModuleCat.id_apply]
  rw [hx', brauerInv_apply_layer] at hx
  have : FiniteDimensional K
      (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
  have := SeparableClosure.isGalois_fixedField K U
  replace hx := ZeroMemClass.coe_eq_zero.1 ((brauerLayerInv_apply K U y).symm.trans hx)
  rw [map_eq_zero_iff _ (AddEquiv.injective _)] at hx
  have hy0 : y = 0 := by
    apply (ModuleCat.mono_iff_injective (SeparableClosure.quotientCohH2UnitsIso K U).hom).1
      inferInstance
    rw [hx, map_zero]
  rw [hx', hy0, map_zero]

/-- `Br(K) → ℚ/ℤ` is surjective: `r mod ℤ` is an invariant of the layer of `Kₙ`, `n = den r`. -/
-- blueprint: thm:brauer-iso
theorem brauerInv_surjective : Function.Surjective (brauerInv K).hom := by
  intro q
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective (show QModZ from q)
  -- `r mod ℤ` lies in `(1/n)ℤ/ℤ`, `n = den r`, the invariants of the layer `Kₙ`
  obtain ⟨V, hV⟩ := SeparableClosure.exists_openNormalSubgroup_coe_eq K
    (unramifiedOfDegree K (SeparableClosure K) r.den)
  have hFV : IntermediateField.fixedField (V : Subgroup Gal(SeparableClosure K/K)) =
      unramifiedOfDegree K (SeparableClosure K) r.den := by
    rw [hV]
    exact InfiniteGalois.fixedField_fixingSubgroup _
  have : FiniteDimensional K
      (IntermediateField.fixedField (V : Subgroup Gal(SeparableClosure K/K))) :=
    SeparableClosure.finiteDimensional_fixedField K V.toOpenSubgroup
  have := SeparableClosure.isGalois_fixedField K V
  have hq : (QuotientAddGroup.mk r : QModZ) ∈
      cyclicTarget (finrank K (IntermediateField.fixedField
        (V : Subgroup Gal(SeparableClosure K/K)))) := by
    rw [hFV, finrank_unramifiedOfDegree K _ r.den_nz]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨r.num, ?_⟩
    rw [cyclicGen, qmod, qmodHom, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_zsmul,
      zsmul_eq_mul, mul_one_div, Rat.num_div_den]
  refine ⟨(colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2)
      (Opposite.op V) ≫
        eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom
      ((SeparableClosure.quotientCohH2UnitsIso K V).inv.hom
        ((inv K (IntermediateField.fixedField (V : Subgroup Gal(SeparableClosure K/K)))).symm
          ⟨_, hq⟩)), ?_⟩
  refine (brauerInv_apply_layer K V _).trans ((brauerLayerInv_apply K V _).trans ?_)
  rw [Iso.inv_hom_id_apply, AddEquiv.apply_symm_apply]

/-- The **local invariant map on the Brauer group**: an additive isomorphism
`inv_K : Br(K) = Ĥ²(G_K, (Kˢᵉᵖ)ˣ) ≃+ ℚ/ℤ`, restricting to `inv_{L/K}` on the image of each layer
`H²(Gal(L/K), Lˣ)` (`LocalField.brauerAddEquiv_apply_layer`; together with
`LocalField.brauer_split_unramified` this determines it). -/
-- blueprint: thm:brauer-iso
noncomputable def brauerAddEquiv :
    ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 ≃+ QModZ :=
  AddEquiv.ofBijective (brauerInv K).hom.toAddMonoidHom
    ⟨brauerInv_injective K, brauerInv_surjective K⟩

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
  brauerInv_apply_layer K U x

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
