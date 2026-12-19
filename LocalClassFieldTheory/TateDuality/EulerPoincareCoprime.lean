/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.CoinducedTranslations
public import LocalClassFieldTheory.UnitsCohomology.PowerQuotient
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# The local Euler–Poincaré characteristic in the coprime case

For `K` a nonarchimedean local field with residue characteristic `p` (nonzero in `K`) and
`U ⊴ G_K` open of index prime to `p` and fixing the `p`-th roots of unity, every finite
`G_K`-module `A` killed by `p` and fixed by `U` satisfies `χ(G_K, A) = ‖#A‖_K`.

## Main statements

* `LocalField.isZero_forgottenContCohomology_one_coindQuot_unitsRep`:
  `H¹(G_K, Coind_U^{G_K} C_K) = 0` (Shapiro's lemma and Hilbert 90).
* `LocalField.natCardRange_coindQuotUnits_quotient`: the Galois structure of `Lˣ / Lˣᵖ`, up to
  idempotents, transported to `H⁰(G_K, Coind_U^{G_K} C_K)`.
* `LocalField.tateEulerChar_rangeSubrep_coindQuotTranslateAlg_eq_moduleNorm`: for
  `e ∈ ℤ[G_K ⧸ U]` with `e² ≡ e mod p`, the image `S` of `e` acting on `V = Coind_U^{G_K} μ_p`
  satisfies `χ(G_K, S) = ‖#S‖_K`.
* `LocalField.exists_le_forall_pow_eq_one_fixed`: an open normal subgroup of index prime to `p`
  contains one of index prime to `p` fixing `μ_p`.
* `LocalField.localEulerPoincare_of_coprime_of_fixing`: the coprime case of the formula, for `U`
  fixing `μ_p`.

## Implementation notes

Let `L` be the fixed field of `U`, `G = G_K ⧸ U ≅ Gal(L/K)`. The cohomology of `V` is computed by
the coinduced Kummer sequence `0 → V → W → W → 0`, `W = Coind_U^{G_K} C_K`: `H⁰(W) = Lˣ`,
`H⁰(V) = Lˣ[p]`, `H¹(V) = Lˣ / Lˣᵖ` and `H²(V) = ℤ / p` (with trivial action), compatibly with
the translations, so for `S = eV` (an idempotent image), `#Hⁱ(S) = #e(Hⁱ(V))`
(`Representation.natCardRange`). The Galois structure of `Lˣ / Lˣᵖ`
(`LocalField.natCardRange_units_quotient_eq`) then gives `χ(S) = ‖#S‖_K`. Every module of the
statement is built from such `S`, by induction on its order: a nonzero `A` maps to `V` by the
coinduction map of a character `A → μ_p` (`ContinuousCohomology.coindQuotLift`), whose image is
an idempotent image (Maschke's theorem,
`Representation.exists_equivariant_proj_of_nsmul_eq_zero`, and
`ContinuousCohomology.exists_coindQuotTranslateAlg_eq_of_comp_self`). The translations of the
coinduced module are in `TateDuality.CoinducedTranslations`.

This file formalises the blueprint node `thm:local-euler-poincare-wild-coprime` of chapter
`chap:poitou-tate`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.7
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §3

## Tags

Euler–Poincaré characteristic, Galois cohomology, local field, coinduced module
-/

@[expose] public section

open CategoryTheory

namespace LocalField

open ContinuousCohomology SeparableClosure IntermediateField ClassFieldTheory ValuativeRel

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- The map `C_L → C_K|_U` for `U ≤ G_K` closed with fixed field `L`, through an isomorphism of
separable closures `Lˢᵉᵖ ≅ Kˢᵉᵖ`, as a morphism of `G_L`-modules (`G_L ≅ U`,
`SeparableClosure.absGalContinuousMulEquiv`). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def unitsRepResHom (U : Subgroup G_K) (hU : IsClosed (U : Set G_K)) :
    unitsRep (IntermediateType (fixedField U)) ⟶
      Rep.res (absGalContinuousMulEquiv U hU).toMulEquiv.toMonoidHom
        (Rep.res U.subtype (unitsRep K)) :=
  Rep.ofHom
    { toLinearMap := (Units.map (IsSepClosure.equiv (IntermediateType (fixedField U))
          (SeparableClosure (IntermediateType (fixedField U))) (SeparableClosure K) :
          SeparableClosure (IntermediateType (fixedField U)) →* SeparableClosure K)).toAdditive
          |>.toIntLinearMap
      isIntertwining' := fun τ => LinearMap.ext fun x => Additive.toMul.injective (Units.ext (by
        have h := coe_absGalContinuousMulEquiv_apply U hU τ (IsSepClosure.equiv
          (IntermediateType (fixedField U)) (SeparableClosure (IntermediateType (fixedField U)))
          (SeparableClosure K) (Additive.toMul x :
            (SeparableClosure (IntermediateType (fixedField U)))ˣ))
        rw [AlgEquiv.symm_apply_apply] at h
        exact h.symm)) }

/-- `LocalField.unitsRepResHom` is the map of units of the isomorphism of separable closures. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem unitsRepResHom_hom_apply (U : Subgroup G_K) (hU : IsClosed (U : Set G_K))
    (x : unitsRep (IntermediateType (fixedField U))) :
    (Additive.toMul ((unitsRepResHom K U hU).hom x) : (SeparableClosure K)ˣ) =
      Units.map (IsSepClosure.equiv (IntermediateType (fixedField U))
        (SeparableClosure (IntermediateType (fixedField U))) (SeparableClosure K) :
        SeparableClosure (IntermediateType (fixedField U)) →* SeparableClosure K)
          (Additive.toMul x) :=
  rfl

/-- `LocalField.unitsRepResHom` is bijective. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem unitsRepResHom_bijective (U : Subgroup G_K) (hU : IsClosed (U : Set G_K)) :
    Function.Bijective (unitsRepResHom K U hU).hom := by
  set e := IsSepClosure.equiv (IntermediateType (fixedField U))
    (SeparableClosure (IntermediateType (fixedField U))) (SeparableClosure K)
  refine ⟨fun x y h => ?_, fun y => ⟨Additive.ofMul (Units.map (e.symm :
    SeparableClosure K →* SeparableClosure (IntermediateType (fixedField U)))
      (Additive.toMul y)), ?_⟩⟩
  · refine Additive.toMul.injective (Units.ext (e.injective ?_))
    have h' := congrArg (fun z => (Additive.toMul z : (SeparableClosure K)ˣ)) h
    rw [unitsRepResHom_hom_apply, unitsRepResHom_hom_apply] at h'
    exact congrArg Units.val h'
  · refine Additive.toMul.injective (Units.ext ?_)
    exact (congrArg Units.val (unitsRepResHom_hom_apply K U hU _)).trans (e.apply_symm_apply _)

/-- **`H¹(G_K, Coind_U^{G_K} C_K) = 0`** for `U ≤ G_K` open: by Shapiro's lemma
(`ContinuousCohomology.nonempty_iso_forgottenContCohomology_coindQuot`) it is `H¹(U, C_K)`,
which is `H¹(G_L, C_L) = 0` (Hilbert 90, `SeparableClosure.isZero_h1_unitsRep_profinite`) for `L`
the fixed field of `U`, through `G_L ≅ U` and `LocalField.unitsRepResHom`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem isZero_forgottenContCohomology_one_coindQuot_unitsRep (U : Subgroup G_K)
    (hU : IsOpen (U : Set G_K)) :
    Limits.IsZero ((forgottenContCohomologyFunctor 1).obj (coindQuot U (unitsRep K))) := by
  have hUc := U.isClosed_of_isOpen hU
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc.isCompact
  obtain ⟨e⟩ := nonempty_iso_forgottenContCohomology_coindQuot U hU 1 (unitsRep K)
    (isDiscrete_unitsRep K)
  refine Limits.IsZero.of_iso ?_ e
  have hd : IsDiscrete (Rep.res U.subtype (unitsRep K)) :=
    isDiscrete_res _ U (isDiscrete_unitsRep K)
  refine Limits.IsZero.of_iso ?_ (tateProfiniteForgottenContIso _ hd 1 le_rfl).symm
  refine isZero_tateProfinite_of_isZero_res_continuousMulEquiv (absGalContinuousMulEquiv U hUc) _
    hd le_rfl ?_
  have := (ConcreteCategory.isIso_iff_bijective _).2 (unitsRepResHom_bijective K U hUc)
  exact (isZero_h1_unitsRep_profinite _).of_iso
    (tateProfiniteMapIso (asIso (unitsRepResHom K U hUc)) 1).symm

section Kummer

open Representation Subrepresentation

variable (p : ℕ) [NeZero (p : K)] (U : Subgroup Gal(SeparableClosure K/K))

/-- The coinduced Kummer sequence `0 → Coind_U μ_p → Coind_U C_K → Coind_U C_K → 0`: the Kummer
sequence through `coindQuotFunctor U`, with its objects written as `coindQuot U μ_p` and
`coindQuot U C_K`, so that the maps it induces in cohomology are maps between the carriers of the
representations `coindQuotTranslateMapRep`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable abbrev coindKummerSequence : ShortComplex (Rep ℤ G_K) :=
  ShortComplex.mk (X₁ := coindQuot U (rootsOfUnityRep K p)) (X₂ := coindQuot U (unitsRep K))
    (X₃ := coindQuot U (unitsRep K)) ((coindQuotFunctor U).map (rootsOfUnityRepIncl K p))
    ((coindQuotFunctor U).map (nPowMap K p)) ((kummerSequence K p).map (coindQuotFunctor U)).zero

/-- The coinduced Kummer sequence is short exact. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindKummerSequence_shortExact : (coindKummerSequence K p U).ShortExact :=
  coindQuotFunctor_map_shortExact U (kummerSequence_shortExact K p)

/-- The right translation by `σ ∈ G_K ⧸ U`, an endomorphism of the coinduced Kummer sequence. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def coindKummerTranslate [U.Normal] (σ : G_K ⧸ U) :
    coindKummerSequence K p U ⟶ coindKummerSequence K p U where
  τ₁ := coindQuotTranslate U (rootsOfUnityRep K p) σ
  τ₂ := coindQuotTranslate U (unitsRep K) σ
  τ₃ := coindQuotTranslate U (unitsRep K) σ
  comm₁₂ := (coindQuotTranslate_naturality U _ σ).symm
  comm₂₃ := (coindQuotTranslate_naturality U _ σ).symm

omit [NeZero (p : K)] in
/-- The first component of `LocalField.coindKummerTranslate` is the translation by `σ`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindKummerTranslate_τ₁ [U.Normal] (σ : G_K ⧸ U) :
    (coindKummerTranslate K p U σ).τ₁ = coindQuotTranslate U (rootsOfUnityRep K p) σ :=
  rfl

omit [NeZero (p : K)] in
/-- The second component of `LocalField.coindKummerTranslate` is the translation by `σ`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindKummerTranslate_τ₂ [U.Normal] (σ : G_K ⧸ U) :
    (coindKummerTranslate K p U σ).τ₂ = coindQuotTranslate U (unitsRep K) σ :=
  rfl

omit [NeZero (p : K)] in
/-- The third component of `LocalField.coindKummerTranslate` is the translation by `σ`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindKummerTranslate_τ₃ [U.Normal] (σ : G_K ⧸ U) :
    (coindKummerTranslate K p U σ).τ₃ = coindQuotTranslate U (unitsRep K) σ :=
  rfl

omit [NeZero (p : K)] in
/-- `Coind_U μ_p` is killed by `p`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem nsmul_coindQuot_rootsOfUnityRep_eq_zero (f : coindQuot U (rootsOfUnityRep K p)) :
    p • f = 0 :=
  funext fun _ => nsmul_rootsOfUnityRep_eq_zero K p _

omit [NeZero (p : K)] in
/-- **The cohomology of an idempotent image in `Coind_U μ_p`**: for `e ∈ ℤ[G_K ⧸ U]` with
`e² ≡ e mod p`, the image `S` of `e` acting on `V = Coind_U μ_p` has `#Hⁱ(G_K, S) = #e(Hⁱ(G_K, V))`
(`ContinuousCohomology.natCard_obj_rangeSubrep`,
`ContinuousCohomology.map_coindQuotTranslateAlg`). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem natCard_forgottenContCohomology_range_coindQuotTranslateAlg [U.Normal]
    {e : MonoidAlgebra ℤ (G_K ⧸ U)} (he : ∃ c, e * e - e = (p : MonoidAlgebra ℤ (G_K ⧸ U)) * c)
    (i : ℕ) :
    Nat.card ((forgottenContCohomologyFunctor i).obj
      (Rep.rangeSubrep (coindQuotTranslateAlg U (rootsOfUnityRep K p) e))) =
      natCardRange (coindQuotTranslateMapRep U (forgottenContCohomologyFunctor i)
        (rootsOfUnityRep K p)) e := by
  have hP := coindQuotTranslateAlg_comp_self U (rootsOfUnityRep K p) e fun f =>
    asAlgebraHom_apply_asAlgebraHom_apply he (nsmul_coindQuot_rootsOfUnityRep_eq_zero K p U f)
  rw [natCard_obj_rangeSubrep _ hP, map_coindQuotTranslateAlg, natCardRange]

end Kummer

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **`#H²(G_K, Coind_U^{G_K} μ_p) = p`** for `U ≤ G_K` open fixing the `p`-th roots of unity
(`p` prime, nonzero in `K`): by Shapiro's lemma and the transport to the fixed field `L` of `U`
(`LocalField.natCard_tateProfinite_coindQuot`) it is `#Ĥ²(G_L, μ_p) = p`
(`LocalField.h2CohMuIso`), `μ_p` having trivial action over `L`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem natCard_forgottenContCohomology_two_coindQuot (p : ℕ) [hp : Fact p.Prime]
    [NeZero (p : K)] (U : Subgroup G_K) (hU : IsOpen (U : Set G_K))
    (hμ : ∀ σ ∈ U, ∀ ζ : SeparableClosure K, ζ ^ p = 1 → σ ζ = ζ) :
    Nat.card ((forgottenContCohomologyFunctor 2).obj (coindQuot U (rootsOfUnityRep K p))) = p := by
  have hUc := U.isClosed_of_isOpen hU
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (rootsOfUnityRep K p) := finite_rootsOfUnityRep K p
  have : Finite (G_K ⧸ U) := U.quotient_finite_of_isOpen hU
  have hdμ := isDiscrete_rootsOfUnityRep K p
  have : Finite (coindQuot U (rootsOfUnityRep K p)) :=
    inferInstanceAs (Finite (G_K ⧸ U → rootsOfUnityRep K p))
  rw [← natCard_tateProfinite_eq_natCard_forgottenContCohomology K _
    (isDiscrete_coindQuot U hU hdμ) 2]
  rw [natCard_tateProfinite_coindQuot K U hU _ hdμ 2]
  -- over the fixed field `L`, the module is `μ_p` with trivial action
  have : FiniteDimensional K (fixedField U) := finiteDimensional_fixedField K ⟨U, hU⟩
  set L := IntermediateType (fixedField U)
  let := valuativeRelOfFinite K L
  let := ValuativeRel.topologicalSpace L
  have := isNonarchimedeanLocalField_of_finite K L
  set φ := absGalContinuousMulEquiv U hUc
  have : NeZero (p : L) := ⟨by
    rw [← map_natCast (algebraMap K L)]
    exact (_root_.map_ne_zero _).2 (NeZero.ne (p : K))⟩
  have hμL (τ : Gal(SeparableClosure L/L)) (ζ : SeparableClosure L) (hζ : ζ ^ p = 1) :
      τ ζ = ζ := by
    set e := IsSepClosure.equiv L (SeparableClosure L) (SeparableClosure K)
    apply e.injective
    have h := hμ (φ τ) (φ τ).property (e ζ) (by rw [← map_pow, hζ, map_one])
    rw [coe_absGalContinuousMulEquiv_apply, e.symm_apply_apply] at h
    exact h
  set B := Rep.res φ.toMulEquiv.toMonoidHom (Rep.res U.subtype (rootsOfUnityRep K p))
  have htrivB (τ : Gal(SeparableClosure L/L)) (b : B) : B.ρ τ b = b :=
    rootsOfUnityRep_ρ_apply_of_forall K (hμ _ (φ τ).property) b
  have htrivμ (τ : Gal(SeparableClosure L/L)) (z : rootsOfUnityRep L p) :
      (rootsOfUnityRep L p).ρ τ z = z :=
    rootsOfUnityRep_ρ_apply_of_forall L (hμL τ) z
  have hcardB : Nat.card B = p := natCard_rootsOfUnityRep K p
  have hcardμ : Nat.card (rootsOfUnityRep L p) = p := natCard_rootsOfUnityRep L p
  have : IsAddCyclic B := isAddCyclic_of_prime_card hcardB
  have : IsAddCyclic (rootsOfUnityRep L p) := isAddCyclic_of_prime_card hcardμ
  let e : B ≃+ rootsOfUnityRep L p := addEquivOfAddCyclicCardEq (hcardB.trans hcardμ.symm)
  let iso : B ≅ rootsOfUnityRep L p :=
    { hom := ConcreteCategory.ofHom (C := Rep ℤ _) ⟨e.toIntLinearEquiv.toLinearMap,
        fun g => LinearMap.ext fun b => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, htrivB, htrivμ]⟩
      inv := ConcreteCategory.ofHom (C := Rep ℤ _) ⟨e.symm.toIntLinearEquiv.toLinearMap,
        fun g => LinearMap.ext fun z => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, htrivB, htrivμ]⟩
      hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext
        (LinearMap.ext fun b => e.symm_apply_apply b))
      inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext
        (LinearMap.ext fun z => e.apply_symm_apply z)) }
  rw [Nat.cast_ofNat, Nat.card_congr (tateProfiniteMapIso iso 2).toLinearEquiv.toEquiv,
    Nat.card_congr (h2CohMuIso L p).toEquiv, ClassFieldTheory.cyclicTarget,
    Nat.card_zmultiples,
    ClassFieldTheory.addOrderOf_cyclicGen hp.out.ne_zero]


section KummerLocal

open Representation Subrepresentation

variable (p : ℕ) [NeZero (p : K)] (U : Subgroup Gal(SeparableClosure K/K))


omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [NeZero (p : K)] in
/-- `Hⁱ(Coind_U C_K) → Hⁱ(Coind_U C_K)` in the coinduced Kummer sequence is multiplication by
`p`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem forgottenContCohomology_map_coindKummerSequence_g (i : ℕ)
    (x : (forgottenContCohomologyFunctor i).obj (coindQuot U (unitsRep K))) :
    ((forgottenContCohomologyFunctor i).map (X := coindQuot U (unitsRep K))
      (Y := coindQuot U (unitsRep K)) (coindKummerSequence K p U).g).hom x = p • x := by
  have h1 : ((coindKummerSequence K p U).g : coindQuot U (unitsRep K) ⟶ coindQuot U (unitsRep K)) =
      p • 𝟙 (coindQuot U (unitsRep K)) := by
    rw [show ((coindKummerSequence K p U).g : coindQuot U (unitsRep K) ⟶ coindQuot U (unitsRep K)) =
      (coindQuotFunctor U).map (p • 𝟙 (unitsRep K)) from rfl, Functor.map_nsmul,
      CategoryTheory.Functor.map_id]
  rw [h1, Functor.map_nsmul, CategoryTheory.Functor.map_id, ModuleCat.hom_nsmul,
    ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **`H⁰(G_K, Coind_U μ_p)` is the `p`-torsion of `H⁰(G_K, Coind_U C_K)`**, compatibly with the
translations: `#e(H⁰(V)) = #e(H⁰(W)[p])`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem natCardRange_zero_coindQuot_rootsOfUnityRep [U.Normal] (hU : IsOpen (U : Set G_K))
    (e : MonoidAlgebra ℤ (G_K ⧸ U)) :
    natCardRange (coindQuotTranslateMapRep U (forgottenContCohomologyFunctor 0)
        (rootsOfUnityRep K p)) e =
      natCardRange (((⊥ : Subrepresentation (coindQuotTranslateMapRep U
        (forgottenContCohomologyFunctor 0) (unitsRep K))).comapNsmul p).subquotient ⊥) e := by
  have : Finite (G_K ⧸ U) := U.quotient_finite_of_isOpen hU
  -- the coinduced Kummer sequence with its objects written out, so that the maps it induces on
  -- `H⁰` are maps between the carriers of the two representations
  let f : coindQuot U (rootsOfUnityRep K p) ⟶ coindQuot U (unitsRep K) :=
    (coindKummerSequence K p U).f
  let g : coindQuot U (unitsRep K) ⟶ coindQuot U (unitsRep K) := (coindKummerSequence K p U).g
  have hfg : f ≫ g = 0 := (coindKummerSequence K p U).zero
  have hS : (ShortComplex.mk f g hfg).ShortExact := coindKummerSequence_shortExact K p U
  have hd : IsDiscrete (ShortComplex.mk f g hfg).X₂ :=
    isDiscrete_coindQuot U hU (isDiscrete_unitsRep K)
  -- `H⁰(f)` is injective: `H⁰` is the left exact functor of invariants
  have hinj : Function.Injective ((forgottenContCohomologyFunctor 0).map f).hom := by
    have : Mono f := hS.mono_f
    have : Mono ((forgottenContCohomologyFunctor 0).map f ≫
        forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))) := by
      rw [forgottenContCohomologyZeroIso.hom.naturality f]
      infer_instance
    exact (ModuleCat.mono_iff_injective _).1
      (mono_of_mono _ (forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))))
  -- `H⁰(g)` is multiplication by `p`
  have hg (x : (forgottenContCohomologyFunctor 0).obj (coindQuot U (unitsRep K))) :
      ((forgottenContCohomologyFunctor 0).map g).hom x = p • x :=
    forgottenContCohomology_map_coindKummerSequence_g K p U 0 x
  have hex : LinearMap.range ((forgottenContCohomologyFunctor 0).map f).hom =
      LinearMap.ker ((forgottenContCohomologyFunctor 0).map g).hom :=
    (mapShortComplex₂_exact hS hd 0).moduleCat_range_eq_ker
  symm
  refine natCardRange_subquotient_bot_eq_of_injective _
    ((forgottenContCohomologyFunctor 0).map f).hom (fun σ z => ?_) hinj (fun x => ?_) e
  · have hc := (coindKummerTranslate K p U σ).comm₁₂
    rw [coindKummerTranslate_τ₁, coindKummerTranslate_τ₂] at hc
    have hc' : coindQuotTranslate U (rootsOfUnityRep K p) σ ≫ f =
        f ≫ coindQuotTranslate U (unitsRep K) σ := hc
    have h := congrArg (fun φ => ((forgottenContCohomologyFunctor 0).map φ).hom z) hc'
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [← coindQuotTranslateMapRep_apply, ← coindQuotTranslateMapRep_apply] at h
    exact h
  · have key : p • x = 0 ↔ ∃ z, ((forgottenContCohomologyFunctor 0).map f).hom z = x := by
      rw [← hg, ← LinearMap.mem_ker, ← hex, LinearMap.mem_range]
    exact (mem_comapNsmul.trans (Submodule.mem_bot ℤ)).trans key

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **`H¹(G_K, Coind_U μ_p)` is `H⁰(G_K, Coind_U C_K) / p`**, compatibly with the translations:
the connecting map of the coinduced Kummer sequence is onto (`H¹(G_K, Coind_U C_K) = 0`,
`LocalField.isZero_forgottenContCohomology_one_coindQuot_unitsRep`) with kernel the multiples of
`p`; so `#e(H¹(V)) = #e(H⁰(W) / p)`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem natCardRange_one_coindQuot_rootsOfUnityRep [U.Normal] (hU : IsOpen (U : Set G_K))
    (e : MonoidAlgebra ℤ (G_K ⧸ U)) :
    natCardRange (coindQuotTranslateMapRep U (forgottenContCohomologyFunctor 1)
        (rootsOfUnityRep K p)) e =
      natCardRange ((⊤ : Subrepresentation (coindQuotTranslateMapRep U
        (forgottenContCohomologyFunctor 0) (unitsRep K))).subquotient
          ((⊤ : Subrepresentation (coindQuotTranslateMapRep U
            (forgottenContCohomologyFunctor 0) (unitsRep K))).nsmul p)) e := by
  have : Finite (G_K ⧸ U) := U.quotient_finite_of_isOpen hU
  have hS := coindKummerSequence_shortExact K p U
  have hd : IsDiscrete (coindKummerSequence K p U).X₂ :=
    isDiscrete_coindQuot U hU (isDiscrete_unitsRep K)
  -- the connecting map, with its objects written out
  let δ₀ : (forgottenContCohomologyFunctor 0).obj (coindQuot U (unitsRep K)) ⟶
      (forgottenContCohomologyFunctor 1).obj (coindQuot U (rootsOfUnityRep K p)) :=
    δ hS hd 0 1 rfl
  have hepi : Function.Surjective δ₀.hom := (ModuleCat.epi_iff_surjective _).1
    (epi_δ_of_isZero hS hd 0 (isZero_forgottenContCohomology_one_coindQuot_unitsRep K U hU))
  have hex : LinearMap.range ((forgottenContCohomologyFunctor 0).map
      (X := coindQuot U (unitsRep K)) (Y := coindQuot U (unitsRep K))
        (coindKummerSequence K p U).g).hom = LinearMap.ker δ₀.hom :=
    (mapShortComplex₃_exact hS hd (i := 0) (j := 1) rfl).moduleCat_range_eq_ker
  symm
  refine natCardRange_subquotient_eq_of_surjective _ _
    (δ₀.hom ∘ₗ (⊤ : Subrepresentation (coindQuotTranslateMapRep U
      (forgottenContCohomologyFunctor 0) (unitsRep K))).toSubmodule.subtype)
    (fun σ x => ?_) (fun y => ?_) (fun x => ?_) e
  · have hn := δ_naturality hS hS hd hd (coindKummerTranslate K p U σ) 0 1 rfl
    rw [coindKummerTranslate_τ₁, coindKummerTranslate_τ₃] at hn
    have hn' : δ₀ ≫ (forgottenContCohomologyFunctor 1).map
        (coindQuotTranslate U (rootsOfUnityRep K p) σ) =
          (forgottenContCohomologyFunctor 0).map (coindQuotTranslate U (unitsRep K) σ) ≫ δ₀ := hn
    have h := congrArg (fun φ => φ.hom x.val) hn'
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [← coindQuotTranslateMapRep_apply, ← coindQuotTranslateMapRep_apply] at h
    exact h.symm
  · obtain ⟨x, hx⟩ := hepi y
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩
  · have key : δ₀.hom x.val = 0 ↔
        ∃ y : (forgottenContCohomologyFunctor 0).obj (coindQuot U (unitsRep K)), p • y = x.val := by
      rw [← LinearMap.mem_ker, ← hex, LinearMap.mem_range]
      exact exists_congr fun y => by rw [forgottenContCohomology_map_coindKummerSequence_g]
    exact key.trans (by
      simp only [mem_nsmul]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩, fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩)

/-- **The translations act trivially on `H²(G_K, Coind_U μ_p)`**, for `U` open, fixing `μ_p`,
of index prime to `p`. The averaging element `e₀ = m ∑_σ σ` (`MonoidAlgebra.exists_average`)
projects `V` onto the constants `≅ μ_p`, so `#e₀(H²(V)) = #H²(G_K, μ_p) = p = #H²(V)`
(`LocalField.h2CohMuIso`, `LocalField.natCard_forgottenContCohomology_two_coindQuot`): `e₀`
acts surjectively on `H²(V)`, and `σ e₀ = e₀`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslateMapRep_two_apply [hp : Fact p.Prime] [U.Normal]
    (hU : IsOpen (U : Set G_K)) (hμ : ∀ σ ∈ U, ∀ ζ : SeparableClosure K, ζ ^ p = 1 → σ ζ = ζ)
    (hUp : (Nat.card (G_K ⧸ U)).Coprime p) (σ : G_K ⧸ U)
    (x : (forgottenContCohomologyFunctor 2).obj (coindQuot U (rootsOfUnityRep K p))) :
    coindQuotTranslateMapRep U (forgottenContCohomologyFunctor 2) (rootsOfUnityRep K p) σ x =
      x := by
  have : Finite (G_K ⧸ U) := U.quotient_finite_of_isOpen hU
  have : Fintype (G_K ⧸ U) := Fintype.ofFinite _
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (rootsOfUnityRep K p) := finite_rootsOfUnityRep K p
  set ρ := coindQuotTranslateMapRep U (forgottenContCohomologyFunctor 2) (rootsOfUnityRep K p)
  have hcard := natCard_forgottenContCohomology_two_coindQuot K p U hU hμ
  have : Finite ((forgottenContCohomologyFunctor 2).obj (coindQuot U (rootsOfUnityRep K p))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.out.ne_zero)
  obtain ⟨m, hm, hσe₀, he₀⟩ := MonoidAlgebra.exists_average hp.out.one_lt hUp
  set e₀ : MonoidAlgebra ℤ (G_K ⧸ U) := ∑ σ, MonoidAlgebra.single σ (m : ℤ)
  -- `T_{e₀}` is the projection onto the constants `≅ μ_p`
  have hT (f : coindQuot U (rootsOfUnityRep K p)) (x : G_K ⧸ U) :
      (coindQuotTranslateAlg U (rootsOfUnityRep K p) e₀).hom f x = m • ∑ y, f y := by
    rw [coindQuotTranslateAlg_sum_single_apply]
    exact Nat.cast_smul_eq_nsmul ℤ m _
  have hc (a : rootsOfUnityRep K p) (x : G_K ⧸ U) :
      (coindQuotConst U (rootsOfUnityRep K p)).hom a x = a :=
    coindQuotConst_hom_apply U _ a x
  let iso := rangeSubrepIsoOfInjective (coindQuotTranslateAlg U (rootsOfUnityRep K p) e₀)
    (coindQuotConst U (rootsOfUnityRep K p)) (coindQuotConst_injective U _) fun x => by
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨m • ∑ y, f y, funext fun x => (hc _ x).trans (hT f x).symm⟩
      · rintro ⟨a, rfl⟩
        refine ⟨(coindQuotConst U _).hom a, funext fun x => ?_⟩
        rw [hT]
        simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, smul_smul]
        exact nsmul_eq_self_of_mod_eq_one hm (nsmul_rootsOfUnityRep_eq_zero K p a)
  have h₀ : natCardRange ρ e₀ = p := by
    rw [← natCard_forgottenContCohomology_range_coindQuotTranslateAlg K p U he₀ 2,
      ← Nat.card_congr ((forgottenContCohomologyFunctor 2).mapIso iso).toLinearEquiv.toEquiv,
      ← natCard_tateProfinite_eq_natCard_forgottenContCohomology K _
        (isDiscrete_rootsOfUnityRep K p) 2, Nat.cast_ofNat,
      Nat.card_congr (h2CohMuIso K p).toEquiv, ClassFieldTheory.cyclicTarget,
      Nat.card_zmultiples, ClassFieldTheory.addOrderOf_cyclicGen hp.out.ne_zero]
  -- `e₀` acts surjectively on `H²(V)`
  have hbij := (Subtype.val_injective (p := fun x => x ∈ LinearMap.range
    (ρ.asAlgebraHom e₀))).bijective_of_nat_card_le (by
      rw [hcard]
      exact h₀.ge.trans_eq (by rw [natCardRange]))
  obtain ⟨⟨_, y, rfl⟩, rfl⟩ := hbij.2 x
  rw [← Representation.asAlgebraHom_single_one, ← mul_apply_eq_comp, ← map_mul, hσe₀]

/-- **`#e(H²(G_K, Coind_U μ_p)) = #e(ℤ / p)`** (trivial action), for `U` open, fixing `μ_p`, of
index prime to `p`: both are trivial representations on cyclic groups of order `p`
(`LocalField.coindQuotTranslateMapRep_two_apply`). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem natCardRange_two_coindQuot_rootsOfUnityRep [hp : Fact p.Prime] [U.Normal]
    (hU : IsOpen (U : Set G_K)) (hμ : ∀ σ ∈ U, ∀ ζ : SeparableClosure K, ζ ^ p = 1 → σ ζ = ζ)
    (hUp : (Nat.card (G_K ⧸ U)).Coprime p) (e : MonoidAlgebra ℤ (G_K ⧸ U)) :
    natCardRange (coindQuotTranslateMapRep U (forgottenContCohomologyFunctor 2)
        (rootsOfUnityRep K p)) e =
      natCardRange (Representation.trivial ℤ (G_K ⧸ U) (ZMod p)) e := by
  have hcard := natCard_forgottenContCohomology_two_coindQuot K p U hU hμ
  have : Finite ((forgottenContCohomologyFunctor 2).obj (coindQuot U (rootsOfUnityRep K p))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.out.ne_zero)
  have : IsAddCyclic ((forgottenContCohomologyFunctor 2).obj (coindQuot U (rootsOfUnityRep K p))) :=
    isAddCyclic_of_prime_card hcard
  have hcardp : Nat.card (ZMod p) = p := Nat.card_zmod p
  have : IsAddCyclic (ZMod p) := isAddCyclic_of_prime_card hcardp
  let φ := addEquivOfAddCyclicCardEq (hcard.trans hcardp.symm)
  exact natCardRange_congr_addEquiv φ (fun σ x => by
    rw [coindQuotTranslateMapRep_two_apply K p U hU hμ hUp σ x, Representation.trivial_apply]) e

/-- The quotient `G_K ⧸ U ≅ Gal(L/K)`, `L` the fixed field of `U` closed normal
(`InfiniteGalois.normalAutEquivQuotient`), as a homomorphism to the Galois group of
`IntermediateType (fixedField U)`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def quotientGalHom [U.Normal] (hU : IsClosed (U : Set G_K)) :
    G_K ⧸ U →* Gal(IntermediateType (fixedField U)/K) :=
  (AlgEquiv.autCongr (IntermediateType.algEquiv (fixedField U))).toMonoidHom.comp
    (InfiniteGalois.normalAutEquivQuotient (⟨U, hU⟩ : ClosedSubgroup G_K)).toMonoidHom

omit [NeZero (p : K)] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- `LocalField.quotientGalHom` is bijective. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem quotientGalHom_bijective [U.Normal] (hU : IsClosed (U : Set G_K)) :
    Function.Bijective (quotientGalHom K U hU) := by
  rw [quotientGalHom, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom]
  exact (AlgEquiv.autCongr _).bijective.comp
    (InfiniteGalois.normalAutEquivQuotient (⟨U, hU⟩ : ClosedSubgroup G_K)).bijective

omit [NeZero (p : K)] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- On the fixed field, `quotientGalHom` acts as any lift to `G_K`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem algebraMap_quotientGalHom_apply [U.Normal] (hU : IsClosed (U : Set G_K)) (s : G_K)
    (v : IntermediateType (fixedField U)) :
    algebraMap (IntermediateType (fixedField U)) (SeparableClosure K)
      (quotientGalHom K U hU (QuotientGroup.mk s) v) =
        s (algebraMap (IntermediateType (fixedField U)) (SeparableClosure K) v) := by
  obtain ⟨w, rfl⟩ := (IntermediateType.algEquiv (fixedField U)).surjective v
  rw [quotientGalHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
    AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, IntermediateType.algebraMap_algEquiv_apply,
    IntermediateType.algebraMap_algEquiv_apply, InfiniteGalois.normalAutEquivQuotient_apply]
  exact AlgEquiv.restrictNormal_commutes s (fixedField U) w

omit [NeZero (p : K)] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **`H⁰(G_K, Coind_U C_K) = Lˣ`**, `L` the fixed field of `U`: the invariants of the coinduced
module are `C_K^U` (`ContinuousCohomology.coindQuotInvariantsEquiv`), which are the units of the
fixed field (`SeparableClosure.unitsRepInvariantsEquivFixedField`). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def coindQuotUnitsZeroEquiv :
    (forgottenContCohomologyFunctor 0).obj (coindQuot U (unitsRep K)) ≃+
      Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U)) :=
  ((forgottenContCohomologyZeroIso.app (coindQuot U (unitsRep K))).toLinearEquiv.toAddEquiv.trans
    (coindQuotInvariantsEquiv U (unitsRep K)).toAddEquiv).trans
    ((unitsRepInvariantsEquivFixedField K U).trans
      ((MulEquiv.toAdditive (Units.mapEquiv (IntermediateType.algEquiv (fixedField U) :
        fixedField U ≃* IntermediateType (fixedField U)))).trans
        (unitsAutRepEquiv K (IntermediateType (fixedField U))).symm))

omit [NeZero (p : K)] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The value of `LocalField.coindQuotUnitsZeroEquiv`: the value at the coset `U` of the invariant
function. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem algebraMap_coindQuotUnitsZeroEquiv
    (x : (forgottenContCohomologyFunctor 0).obj (coindQuot U (unitsRep K))) :
    algebraMap (IntermediateType (fixedField U)) (SeparableClosure K)
      ((Additive.toMul (unitsAutRepEquiv K _ (coindQuotUnitsZeroEquiv K U x)) :
        (IntermediateType (fixedField U))ˣ) : IntermediateType (fixedField U)) =
      ((Additive.toMul ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x
        |>.val (QuotientGroup.mk 1)) : (SeparableClosure K)ˣ) : SeparableClosure K) := by
  have h : (coindQuotInvariantsEquiv U (unitsRep K)
      ((forgottenContCohomologyZeroIso.app (coindQuot U (unitsRep K))).toLinearEquiv x)).val =
      ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x).val
        (QuotientGroup.mk 1) := by
    rw [coindQuotInvariantsEquiv_apply, Iso.toLinearEquiv_apply, Iso.app_hom]
  rw [coindQuotUnitsZeroEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
    Units.coe_mapEquiv, MulEquiv.coe_toMulEquiv, IntermediateType.algebraMap_algEquiv_apply,
    coe_unitsRepInvariantsEquivFixedField_apply, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_toAddEquiv]
  exact congrArg (fun v => ((Additive.toMul (v : Additive (SeparableClosure K)ˣ) :
    (SeparableClosure K)ˣ) : SeparableClosure K)) h

omit [NeZero (p : K)] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **`H⁰(G_K, Coind_U C_K) ≅ Lˣ` is equivariant**: the translation by `σ ∈ G_K ⧸ U`
corresponds to the Galois action of `σ ∈ Gal(L/K)` (`LocalField.quotientGalHom`): for an
invariant function `f`, `(T_σ f)(U) = f(σ) = s • f(U)` for any lift `s` of `σ`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotUnitsZeroEquiv_ρ_mk [U.Normal] (hU : IsClosed (U : Set G_K)) (s : G_K)
    (x : (forgottenContCohomologyFunctor 0).obj (coindQuot U (unitsRep K))) :
    coindQuotUnitsZeroEquiv K U (coindQuotTranslateMapRep U (forgottenContCohomologyFunctor 0)
        (unitsRep K) (QuotientGroup.mk s) x) =
      (Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U))).ρ
        (quotientGalHom K U hU (QuotientGroup.mk s)) (coindQuotUnitsZeroEquiv K U x) := by
  rw [coindQuotTranslateMapRep_apply]
  set y := ((forgottenContCohomologyFunctor 0).map (coindQuotTranslate U (unitsRep K)
    (QuotientGroup.mk s))).hom x
  set f := ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x).val
  -- `(T_σ f)(U) = f(sU) = s • f(U)`
  have hnat := congrArg (fun φ => (φ.hom x).val (QuotientGroup.mk 1))
    (forgottenContCohomologyZeroIso.hom.naturality (coindQuotTranslate U (unitsRep K)
      (QuotientGroup.mk s)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  have hinv := congrFun
    (((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x).property s)
    (QuotientGroup.mk s)
  rw [coindQuot_ρ_apply, inv_smul_mk] at hinv
  have h1 : (((Rep.invariantsFunctor ℤ G_K).map (coindQuotTranslate U (unitsRep K)
      (QuotientGroup.mk s))).hom
        ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x)).val
        (QuotientGroup.mk 1) = f (QuotientGroup.mk s) :=
    (coindQuotTranslate_hom_apply U (unitsRep K) _ f _).trans (congrArg f (one_mul _))
  have hy : ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom y).val
      (QuotientGroup.mk 1) = (unitsRep K).ρ s (f (QuotientGroup.mk 1)) :=
    hnat.trans (h1.trans hinv.symm)
  -- the values in `Kˢᵉᵖ`
  have hval : algebraMap (IntermediateType (fixedField U)) (SeparableClosure K)
      ((Additive.toMul (unitsAutRepEquiv K _ (coindQuotUnitsZeroEquiv K U y)) :
        (IntermediateType (fixedField U))ˣ) : IntermediateType (fixedField U)) =
      algebraMap (IntermediateType (fixedField U)) (SeparableClosure K)
        ((Additive.toMul (unitsAutRepEquiv K _
          ((Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U))).ρ
            (quotientGalHom K U hU (QuotientGroup.mk s)) (coindQuotUnitsZeroEquiv K U x))) :
              (IntermediateType (fixedField U))ˣ) : IntermediateType (fixedField U)) := by
    rw [algebraMap_coindQuotUnitsZeroEquiv, unitsAutRepEquiv_ρ_apply, Units.coe_map,
      MonoidHom.coe_ofClass, algebraMap_quotientGalHom_apply, algebraMap_coindQuotUnitsZeroEquiv,
      hy]
    rfl
  exact (unitsAutRepEquiv K _).injective (Additive.toMul.injective (Units.ext
    ((algebraMap (IntermediateType (fixedField U)) (SeparableClosure K)).injective hval)))

omit [NeZero (p : K)] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **`H⁰(G_K, Coind_U C_K) ≅ Lˣ` is equivariant** for `G_K ⧸ U ≅ Gal(L/K)`
(`LocalField.coindQuotUnitsZeroEquiv_ρ_mk`). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotUnitsZeroEquiv_ρ [U.Normal] (hU : IsClosed (U : Set G_K)) (σ : G_K ⧸ U)
    (x : (forgottenContCohomologyFunctor 0).obj (coindQuot U (unitsRep K))) :
    coindQuotUnitsZeroEquiv K U
        (coindQuotTranslateMapRep U (forgottenContCohomologyFunctor 0) (unitsRep K) σ x) =
      (Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U))).ρ (quotientGalHom K U hU σ)
        (coindQuotUnitsZeroEquiv K U x) := by
  induction σ using QuotientGroup.induction_on with
  | H s => exact coindQuotUnitsZeroEquiv_ρ_mk K U hU s _

/-- **`H⁰(G_K, Coind_U C_K) = Lˣ` up to an idempotent**: for `U` open normal and `e ∈ ℤ[G_K ⧸ U]`
with `e² ≡ e mod p`, `#e(H⁰(W) / p) = #e(H⁰(W)[p]) · #e(ℤ / p) · #e((𝒪_K / p)[G_K ⧸ U])`: the
Galois structure of `Lˣ / Lˣᵖ` (`LocalField.natCardRange_units_quotient_eq`), transported along
`LocalField.coindQuotUnitsZeroEquiv` and `G_K ⧸ U ≅ Gal(L/K)`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem natCardRange_coindQuotUnits_quotient [hp : Fact p.Prime] [U.Normal]
    (hU : IsOpen (U : Set G_K)) {e : MonoidAlgebra ℤ (G_K ⧸ U)}
    (he : ∃ c, e * e - e = (p : MonoidAlgebra ℤ (G_K ⧸ U)) * c) :
    natCardRange ((⊤ : Subrepresentation (coindQuotTranslateMapRep U
        (forgottenContCohomologyFunctor 0) (unitsRep K))).subquotient
          ((⊤ : Subrepresentation (coindQuotTranslateMapRep U
            (forgottenContCohomologyFunctor 0) (unitsRep K))).nsmul p)) e =
      natCardRange (((⊥ : Subrepresentation (coindQuotTranslateMapRep U
          (forgottenContCohomologyFunctor 0) (unitsRep K))).comapNsmul p).subquotient ⊥) e *
        natCardRange (Representation.trivial ℤ (G_K ⧸ U) (ZMod p)) e *
        natCardRange (funLeft ℤ (G_K ⧸ U) (𝒪[K] ⧸ Ideal.span ({(p : 𝒪[K])} : Set 𝒪[K]))) e := by
  have hUc := U.isClosed_of_isOpen hU
  have : FiniteDimensional K (fixedField U) := finiteDimensional_fixedField K ⟨U, hU⟩
  have hGal : IsGalois K (fixedField U) :=
    isGalois_fixedField K ⟨⟨U, hU⟩, inferInstance⟩
  let := valuativeRelOfFinite K (IntermediateType (fixedField U))
  let := ValuativeRel.topologicalSpace (IntermediateType (fixedField U))
  have := isNonarchimedeanLocalField_of_finite K (IntermediateType (fixedField U))
  have := valuativeExtension_valuativeRelOfFinite K (IntermediateType (fixedField U))
  have : IsGalois K (IntermediateType (fixedField U)) :=
    IsGalois.of_algEquiv (IntermediateType.algEquiv (fixedField U))
  set α := quotientGalHom K U hUc
  have he' : ∃ c, MonoidAlgebra.mapDomain α e * MonoidAlgebra.mapDomain α e -
      MonoidAlgebra.mapDomain α e =
        (p : MonoidAlgebra ℤ Gal(IntermediateType (fixedField U)/K)) * c := by
    obtain ⟨c, hc⟩ := he
    refine ⟨MonoidAlgebra.mapDomain α c, ?_⟩
    have h := congrArg (MonoidAlgebra.mapDomainRingHom ℤ α) hc
    simpa only [map_sub, map_mul, map_natCast, MonoidAlgebra.mapDomainRingHom_apply] using h
  have hB := natCardRange_units_quotient_eq K (IntermediateType (fixedField U))
    (NeZero.ne (p : K)) he'
  have hΦ (σ : G_K ⧸ U) (x : (forgottenContCohomologyFunctor 0).obj (coindQuot U (unitsRep K))) :
      coindQuotUnitsZeroEquiv K U
          (coindQuotTranslateMapRep U (forgottenContCohomologyFunctor 0) (unitsRep K) σ x) =
        ((Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U))).ρ.comp α) σ
          (coindQuotUnitsZeroEquiv K U x) :=
    coindQuotUnitsZeroEquiv_ρ K U hUc σ x
  have h1 := natCardRange_top_nsmul_congr (coindQuotUnitsZeroEquiv K U) hΦ p e
  have h2 := natCardRange_torsion_congr (coindQuotUnitsZeroEquiv K U) hΦ p e
  have h1' := natCardRange_subquotient_comp
    (⊤ : Subrepresentation (Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U))).ρ)
    ((⊤ : Subrepresentation (Rep.ofAlgebraAutOnUnits K
      (IntermediateType (fixedField U))).ρ).nsmul p) α e
  have h2' := natCardRange_subquotient_comp
    ((⊥ : Subrepresentation (Rep.ofAlgebraAutOnUnits K
      (IntermediateType (fixedField U))).ρ).comapNsmul p) ⊥ α e
  have h3 := natCardRange_comp
    (Representation.trivial ℤ Gal(IntermediateType (fixedField U)/K) (ZMod p)) α e
  -- the regular module, reindexed along `α`
  have h4 : natCardRange (funLeft ℤ (G_K ⧸ U) (𝒪[K] ⧸ Ideal.span ({(p : 𝒪[K])} : Set 𝒪[K]))) e =
      natCardRange (funLeft ℤ Gal(IntermediateType (fixedField U)/K)
        (𝒪[K] ⧸ Ideal.span ({(p : 𝒪[K])} : Set 𝒪[K]))) (MonoidAlgebra.mapDomain α e) := by
    rw [← natCardRange_comp]
    have hα := quotientGalHom_bijective K U hUc
    let F : (Gal(IntermediateType (fixedField U)/K) → 𝒪[K] ⧸ Ideal.span {(p : 𝒪[K])}) ≃+
        (G_K ⧸ U → 𝒪[K] ⧸ Ideal.span {(p : 𝒪[K])}) :=
      { toFun := fun v => v ∘ α
        invFun := fun w => w ∘ (Equiv.ofBijective α hα).symm
        left_inv := fun v => funext fun τ =>
          congrArg v ((Equiv.ofBijective α hα).apply_symm_apply τ)
        right_inv := fun w => funext fun σ =>
          congrArg w ((Equiv.ofBijective α hα).symm_apply_apply σ)
        map_add' := fun _ _ => rfl }
    refine (natCardRange_congr_addEquiv F (fun σ v => funext fun x => ?_) e).symm
    rw [funLeft_apply]
    have h : funLeft ℤ Gal(IntermediateType (fixedField U)/K) _ (α σ) v (α x) =
        v (α (σ⁻¹ * x)) := by
      rw [funLeft_apply, map_mul, map_inv]
    exact h
  set ρL := (Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U))).ρ
  have h1'' : natCardRange ((⊤ : Subrepresentation (ρL.comp α)).subquotient
      ((⊤ : Subrepresentation (ρL.comp α)).nsmul p)) e =
      natCardRange ((⊤ : Subrepresentation ρL).subquotient
        ((⊤ : Subrepresentation ρL).nsmul p)) (MonoidAlgebra.mapDomain α e) :=
    (natCardRange_subquotient_congr (top_comp α).symm (by rw [nsmul_comp, top_comp]) e).trans h1'
  have h2'' : natCardRange (((⊥ : Subrepresentation (ρL.comp α)).comapNsmul p).subquotient ⊥) e =
      natCardRange (((⊥ : Subrepresentation ρL).comapNsmul p).subquotient ⊥)
        (MonoidAlgebra.mapDomain α e) :=
    (natCardRange_subquotient_congr (by rw [comapNsmul_comp, bot_comp]) (bot_comp α).symm e).trans
      h2'
  have h3' : natCardRange (Representation.trivial ℤ (G_K ⧸ U) (ZMod p)) e =
      natCardRange (Representation.trivial ℤ Gal(IntermediateType (fixedField U)/K) (ZMod p))
        (MonoidAlgebra.mapDomain α e) := h3
  rw [h1, h2, h4, h3', h1'', h2'']
  exact hB

/-- **The Euler–Poincaré characteristic of an idempotent image in `Coind_U μ_p`**: for `U` open
normal, fixing `μ_p`, of index prime to `p`, and `e ∈ ℤ[G_K ⧸ U]` with `e² ≡ e mod p`, the image
`S` of `e` on `Coind_U μ_p` has `χ(G_K, S) = 1 / #e((𝒪_K / p)[G_K ⧸ U])`. Its cohomology is the
`e`-part of that of `Coind_U μ_p`
(`LocalField.natCard_forgottenContCohomology_range_coindQuotTranslateAlg`), computed by the
coinduced Kummer sequence: `H⁰ = Lˣ[p]`, `H¹ = Lˣ / p`, `H² = ℤ / p`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem tateEulerChar_rangeSubrep_coindQuotTranslateAlg [hp : Fact p.Prime] [U.Normal]
    (hU : IsOpen (U : Set G_K)) (hμ : ∀ σ ∈ U, ∀ ζ : SeparableClosure K, ζ ^ p = 1 → σ ζ = ζ)
    (hUp : (Nat.card (G_K ⧸ U)).Coprime p) {e : MonoidAlgebra ℤ (G_K ⧸ U)}
    (he : ∃ c, e * e - e = (p : MonoidAlgebra ℤ (G_K ⧸ U)) * c) :
    tateEulerChar K (Rep.rangeSubrep (coindQuotTranslateAlg U (rootsOfUnityRep K p) e)) =
      1 / natCardRange (funLeft ℤ (G_K ⧸ U) (𝒪[K] ⧸ Ideal.span ({(p : 𝒪[K])} : Set 𝒪[K]))) e := by
  have : Finite (G_K ⧸ U) := U.quotient_finite_of_isOpen hU
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (rootsOfUnityRep K p) := finite_rootsOfUnityRep K p
  have : Finite (coindQuot U (rootsOfUnityRep K p)) :=
    inferInstanceAs (Finite (G_K ⧸ U → rootsOfUnityRep K p))
  set S := Rep.rangeSubrep (coindQuotTranslateAlg U (rootsOfUnityRep K p) e)
  have : Finite S := Rep.finite_rangeSubrep _
  have hdS : IsDiscrete S := isDiscrete_subrepresentation _ _
    (isDiscrete_coindQuot U hU (isDiscrete_rootsOfUnityRep K p))
  have : NeZero (Nat.card S : K) := ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne (p : K))
    fun x => Subtype.ext (nsmul_coindQuot_rootsOfUnityRep_eq_zero K p U x.val)⟩
  have hc (i : ℕ) : Nat.card (tateProfinite S i) = natCardRange (coindQuotTranslateMapRep U
      (forgottenContCohomologyFunctor i) (rootsOfUnityRep K p)) e := by
    rw [natCard_tateProfinite_eq_natCard_forgottenContCohomology K S hdS i,
      natCard_forgottenContCohomology_range_coindQuotTranslateAlg K p U he i]
  have hpos (i : ℤ) : 0 < Nat.card (tateProfinite S i) := by
    have := finite_tateProfinite_of_finite K S hdS i
    exact Nat.card_pos
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  rw [natCardRange_zero_coindQuot_rootsOfUnityRep K p U hU] at h0
  rw [natCardRange_one_coindQuot_rootsOfUnityRep K p U hU,
    natCardRange_coindQuotUnits_quotient K p U hU he] at h1
  rw [natCardRange_two_coindQuot_rootsOfUnityRep K p U hU hμ hUp] at h2
  have hp0 := hpos 0
  have hp2 := hpos 2
  rw [tateEulerChar, h1, h0, h2]
  rw [h0] at hp0
  rw [h2] at hp2
  have hp0' : (natCardRange (((⊥ : Subrepresentation (coindQuotTranslateMapRep U
      (forgottenContCohomologyFunctor 0) (unitsRep K))).comapNsmul p).subquotient ⊥) e : ℚ) ≠ 0 :=
    by exact_mod_cast hp0.ne'
  have hp2' : (natCardRange (Representation.trivial ℤ (G_K ⧸ U) (ZMod p)) e : ℚ) ≠ 0 := by
    exact_mod_cast hp2.ne'
  push_cast
  field_simp

end KummerLocal

section Coprime

open Representation

/-! ### The Euler–Poincaré formula for an idempotent image -/

/-- **The module norm of a module of order `pᵐ`**: `‖pᵐ‖_K = #(𝒪_K / p)^(-m)`, as
`#(𝒪_K / p) = q^(v_K(p))` (`IsDiscreteValuationRing.natCard_quotient_span_singleton`). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem moduleNorm_eq_one_div_pow {A : Type*} {p m : ℕ} (hp : (p : K) ≠ 0)
    (hA : Nat.card A = p ^ m) :
    moduleNorm K A = 1 / (Nat.card (𝒪[K] ⧸ Ideal.span {(p : 𝒪[K])}) : ℚ) ^ m := by
  have hA' : (Nat.card A : K) ≠ 0 := by
    rw [hA, Nat.cast_pow]
    exact pow_ne_zero _ hp
  have hN : (p : 𝒪[K]) ≠ 0 := fun h => hp (by simpa using congrArg Subtype.val h)
  have hu : Units.mk0 (Nat.card A : K) hA' =
      Units.mk0 (((p : 𝒪[K]) : K)) (by simpa using hp) ^ m :=
    Units.ext (by simp [hA])
  rw [moduleNorm_eq_zpow K hA', hu, ofMul_pow, map_nsmul, addVal_integer K _ hN,
    IsDiscreteValuationRing.natCard_quotient_span_singleton hN]
  push_cast
  rw [nsmul_eq_mul, neg_mul_eq_mul_neg, zpow_mul', zpow_neg, zpow_natCast, zpow_natCast, inv_pow,
    one_div]

/-- **The Euler–Poincaré formula for an idempotent image in `Coind_U μ_p`**: for `U` open normal,
fixing `μ_p`, of index prime to `p`, and `e ∈ ℤ[G_K ⧸ U]` with `e² ≡ e mod p`, the image `S` of
`e` on `Coind_U μ_p` satisfies `χ(G_K, S) = ‖#S‖_K`. With `#(𝒪_K / p) = pᵈ`,
`χ(G_K, S) = 1 / #e((𝒪_K / p)[G_K ⧸ U]) = 1 / #e(𝔽_p[G_K ⧸ U])ᵈ`
(`LocalField.tateEulerChar_rangeSubrep_coindQuotTranslateAlg`,
`Representation.natCardRange_funLeft_eq_pow`), and `#S = #e(𝔽_p[G_K ⧸ U]) = pᵐ`
(`ContinuousCohomology.natCardRange_coindQuotTranslateRep`, `μ_p ≅ ℤ / p`), so
`‖#S‖_K = #(𝒪_K / p)^(-m) = p^(-dm)` (`LocalField.moduleNorm_eq_one_div_pow`). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem tateEulerChar_rangeSubrep_coindQuotTranslateAlg_eq_moduleNorm (p : ℕ) [NeZero (p : K)]
    (U : Subgroup G_K) [hp : Fact p.Prime] [U.Normal]
    (hU : IsOpen (U : Set G_K)) (hμ : ∀ σ ∈ U, ∀ ζ : SeparableClosure K, ζ ^ p = 1 → σ ζ = ζ)
    (hUp : (Nat.card (G_K ⧸ U)).Coprime p) {e : MonoidAlgebra ℤ (G_K ⧸ U)}
    (he : ∃ c, e * e - e = (p : MonoidAlgebra ℤ (G_K ⧸ U)) * c) :
    tateEulerChar K (Rep.rangeSubrep (coindQuotTranslateAlg U (rootsOfUnityRep K p) e)) =
      moduleNorm K (Rep.rangeSubrep (coindQuotTranslateAlg U (rootsOfUnityRep K p) e)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpK : (p : K) ≠ 0 := NeZero.ne _
  set S := Rep.rangeSubrep (coindQuotTranslateAlg U (rootsOfUnityRep K p) e)
  -- `𝒪_K / p ≅ 𝔽_pᵈ`
  have hN : (p : 𝒪[K]) ≠ 0 := fun h => hpK (by simpa using congrArg Subtype.val h)
  have : Finite (𝒪[K] ⧸ Ideal.span {(p : 𝒪[K])}) := Nat.finite_of_card_ne_zero (by
    rw [IsDiscreteValuationRing.natCard_quotient_span_singleton hN]
    exact pow_ne_zero _ Nat.card_pos.ne')
  obtain ⟨d, hd, hde⟩ := natCardRange_funLeft_eq_pow
    (G := G_K ⧸ U) (N := 𝒪[K] ⧸ Ideal.span {(p : 𝒪[K])}) (p := p) (fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_nsmul, nsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) e
  -- `#S = #e(𝔽_p[G_K ⧸ U])`
  have : Finite (rootsOfUnityRep K p) := finite_rootsOfUnityRep K p
  have hcardμ : Nat.card (rootsOfUnityRep K p) = p := natCard_rootsOfUnityRep K p
  have : IsAddCyclic (rootsOfUnityRep K p) := isAddCyclic_of_prime_card hcardμ
  have : IsAddCyclic (ZMod p) := isAddCyclic_of_prime_card (Nat.card_zmod p)
  have hS : Nat.card S = natCardRange (funLeft ℤ (G_K ⧸ U) (ZMod p)) e := by
    rw [natCard_rangeSubrep_coindQuotTranslateAlg, natCardRange_coindQuotTranslateRep,
      natCardRange_funLeft_congr
        (addEquivOfAddCyclicCardEq (hcardμ.trans (Nat.card_zmod p).symm))]
  -- `#S = pᵐ`
  have : Finite (coindQuot U (rootsOfUnityRep K p)) := by
    have : Finite (G_K ⧸ U) := U.quotient_finite_of_isOpen hU
    exact inferInstanceAs (Finite (G_K ⧸ U → rootsOfUnityRep K p))
  have : Finite S := Rep.finite_rangeSubrep _
  -- `IsAddPGroup.iff_card` with the group structure of `S` given explicitly: instance search for
  -- `AddGroup ↑S` on the carrier of `Rep.rangeSubrep` runs out of its budget
  obtain ⟨m, hm⟩ := (@IsAddPGroup.iff_card p S (inferInstance : AddCommGroup S).toAddGroup _ _).1
    fun x => ⟨1, by
      rw [pow_one]
      exact Subtype.ext (nsmul_coindQuot_rootsOfUnityRep_eq_zero K p U x.val)⟩
  rw [tateEulerChar_rangeSubrep_coindQuotTranslateAlg K p U hU hμ hUp he, hde, ← hS, hm,
    moduleNorm_eq_one_div_pow K hpK hm, hd]
  push_cast
  rw [← pow_mul, ← pow_mul, mul_comm]

/-! ### Fixing the `p`-th roots of unity -/

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **Shrinking an open normal subgroup to fix `μ_p`**: for `p` prime and nonzero in `K` and
`U ⊴ G_K` open of index prime to `p`, some open normal `U' ≤ U` of index prime to `p` fixes the
`p`-th roots of unity. Take `U' = U ∩ V` for `V` the kernel of the cyclotomic character
`G_K → (ℤ / p)ˣ` (`modularCyclotomicCharacter`), whose index divides `p - 1`; `V` contains the
stabiliser of the `p`-th roots of unity, which is open. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem exists_le_forall_pow_eq_one_fixed (p : ℕ) [hp : Fact p.Prime] [NeZero (p : K)]
    (U : Subgroup G_K) [U.Normal] (hU : IsOpen (U : Set G_K)) (hUp : U.index.Coprime p) :
    ∃ U' : Subgroup G_K, U'.Normal ∧ IsOpen (U' : Set G_K) ∧ U' ≤ U ∧ U'.index.Coprime p ∧
      ∀ σ ∈ U', ∀ ζ : SeparableClosure K, ζ ^ p = 1 → σ ζ = ζ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hn := HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) p
  -- `V`: the kernel of the cyclotomic character modulo `p`
  set ι := MulSemiringAction.toRingAut G_K (SeparableClosure K)
  set χ : G_K →* (ZMod p)ˣ := (modularCyclotomicCharacter (SeparableClosure K) hn).comp ι
  set V := χ.ker
  have hι (σ : G_K) (x : SeparableClosure K) : ι σ x = σ x := rfl
  have hVμ (σ : G_K) (hσ : σ ∈ V) (ζ : SeparableClosure K) (hζ : ζ ^ p = 1) : σ ζ = ζ := by
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.out.ne_zero] at hζ
      exact zero_ne_one hζ
    have ht : Units.mk0 ζ hζ0 ∈ rootsOfUnity p (SeparableClosure K) := by
      rw [mem_rootsOfUnity]
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hζ, Units.val_one])
    have h := modularCyclotomicCharacter.spec (SeparableClosure K) hn (ι σ) ht
    rw [show modularCyclotomicCharacter (SeparableClosure K) hn (ι σ) = 1 from hσ, Units.val_one,
      ZMod.val_one, pow_one, Units.val_mk0, hι] at h
    exact h
  -- `V` is open: it contains the stabiliser of the `p`-th roots of unity
  set S : Finset (SeparableClosure K) := Polynomial.nthRootsFinset p (1 : SeparableClosure K)
  set V₀ : Subgroup G_K := ⨅ ζ ∈ S, MulAction.stabilizer G_K ζ
  have hV₀ : IsOpen (V₀ : Set G_K) := by
    simp only [V₀, Subgroup.coe_iInf]
    exact S.finite_toSet.isOpen_biInter fun ζ _ => stabilizer_isOpen_of_isIntegral ζ
  have hV₀V : V₀ ≤ V := by
    intro σ hσ
    have h1 := modularCyclotomicCharacter.unique (SeparableClosure K) hn (ι σ) (c := 1)
      fun t ht => ?_
    · exact Units.ext h1.symm
    · have htS : (t : SeparableClosure K) ∈ S :=
        (Polynomial.mem_nthRootsFinset hp.out.pos 1).2 (by
          rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity p t).1 ht, Units.val_one])
      have h' := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hσ (t : SeparableClosure K)) htS
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at h'
      rw [ZMod.val_one, pow_one, hι, h']
  have hV : IsOpen (V : Set G_K) := Subgroup.isOpen_mono hV₀V hV₀
  -- `[G_K : V]` divides `p - 1`
  have hVp : V.index.Coprime p := by
    have h1 : V.index ∣ p - 1 := by
      rw [Subgroup.index_ker, ← ZMod.card_units p, ← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card χ.range
    exact Nat.Coprime.coprime_dvd_left h1
      ((Nat.coprime_self_sub_left hp.out.one_lt.le).2 (Nat.coprime_one_left p))
  refine ⟨V ⊓ U, inferInstance, hV.inter hU, inf_le_right, ?_, fun σ hσ => hVμ σ hσ.1⟩
  rw [← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right]
  exact Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_left (V.relIndex_dvd_index_of_normal U) hVp)
    hUp

/-! ### The coprime case -/

/-- **The local Euler–Poincaré formula in the coprime case, for `U` fixing `μ_p`**: for `p` prime
and nonzero in `K`, `U ⊴ G_K` open of index prime to `p` fixing the `p`-th roots of unity, and `A`
finite, killed by `p` and fixed by `U`, `χ(G_K, A) = ‖#A‖_K`.

By induction on `#A`. For `A ≠ 0`, a character `l : A → μ_p` with `l a ≠ 0`
(`SeparableClosure.exists_linearMap_rootsOfUnityRep_apply_ne_zero`) gives the coinduction map
`Φ : A → V = Coind_U μ_p` (`ContinuousCohomology.coindQuotLift`), with `a ∉ ker Φ`. The image of
`Φ` is the image of an idempotent `T_e`, `e² ≡ e mod p`: by Maschke's theorem
(`Representation.exists_equivariant_proj_of_nsmul_eq_zero`, for the action of `G_K ⧸ U` of order
prime to `p`) it is the image of an equivariant idempotent, which is a translation
(`ContinuousCohomology.exists_coindQuotTranslateAlg_eq_of_comp_self`). So
`χ(G_K, Φ(A)) = ‖#Φ(A)‖_K`
(`LocalField.tateEulerChar_rangeSubrep_coindQuotTranslateAlg_eq_moduleNorm`),
`χ(G_K, ker Φ) = ‖#ker Φ‖_K` by induction, and both sides are multiplicative
(`LocalField.tateEulerChar_eq_mul_of_surjective`,
`LocalField.moduleNorm_eq_mul_of_natCard_eq_mul`). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem localEulerPoincare_of_coprime_of_fixing (p : ℕ) [hp : Fact p.Prime] [NeZero (p : K)]
    (U : Subgroup G_K) [U.Normal] (hU : IsOpen (U : Set G_K))
    (hμ : ∀ σ ∈ U, ∀ ζ : SeparableClosure K, ζ ^ p = 1 → σ ζ = ζ) (hUp : U.index.Coprime p)
    (A : Rep ℤ G_K) [Finite A] (hpA : ∀ a : A, p • a = 0)
    (hUA : ∀ g ∈ U, ∀ a : A, A.ρ g a = a) : tateEulerChar K A = moduleNorm K A := by
  have : Finite (G_K ⧸ U) := U.quotient_finite_of_isOpen hU
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpK : (p : K) ≠ 0 := NeZero.ne _
  have hcardμ : Nat.card (rootsOfUnityRep K p) = p := natCard_rootsOfUnityRep K p
  have hUμ (g : G_K) (hg : g ∈ U) (z : rootsOfUnityRep K p) : (rootsOfUnityRep K p).ρ g z = z :=
    rootsOfUnityRep_ρ_apply_of_forall K (hμ g hg) z
  -- `U` acts trivially on `V = Coind_U μ_p`, through which `G_K ⧸ U` acts
  set V := coindQuot U (rootsOfUnityRep K p)
  -- the `ℤ`-module structure of the representation, rather than `AddCommGroup.toIntModule`
  let _ : Module ℤ V := V.hV2
  have hpV (v : V) : p • v = 0 := nsmul_coindQuot_rootsOfUnityRep_eq_zero K p U v
  have hUV : Representation.IsTrivial (V.ρ.comp U.subtype) :=
    ⟨fun u => DFunLike.ext _ _ fun f => funext fun x => by
      induction x using QuotientGroup.induction_on with | H s => ?_
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, coindQuot_ρ_apply,
        MulAction.Quotient.smul_mk, smul_eq_mul, hUμ _ u.property]
      refine congrArg f (QuotientGroup.eq.2 ?_)
      have h := (inferInstance : U.Normal).conj_mem _ u.property s⁻¹
      rw [inv_inv] at h
      rwa [mul_inv_rev, inv_inv]⟩
  set ρQ := V.ρ.ofQuotient U
  -- the image of a morphism into `V` is the image of an idempotent `T_e`
  have hidem {B : Rep ℤ G_K} (Φ : B ⟶ V) :
      ∃ e : MonoidAlgebra ℤ (G_K ⧸ U), (∃ c, e * e - e = (p : MonoidAlgebra ℤ (G_K ⧸ U)) * c) ∧
        Rep.rangeSubrep (coindQuotTranslateAlg U (rootsOfUnityRep K p) e) = Rep.rangeSubrep Φ := by
    obtain ⟨P, hPeq, hPS, hPid⟩ :=
      Representation.exists_equivariant_proj_of_nsmul_eq_zero ρQ hpV hUp _ fun q => by
        induction q using QuotientGroup.induction_on with | H g => exact Rep.range_le_comap Φ g
    let P' : V ⟶ V := ConcreteCategory.ofHom (C := Rep ℤ G_K) ⟨P, fun g => DFunLike.ext _ _
      fun v => hPeq (QuotientGroup.mk g) v⟩
    have hP' : P' ≫ P' = P' := Rep.hom_ext (DFunLike.ext _ _ fun v =>
      (hPid _ (hPS v) : P (P v) = P v))
    obtain ⟨e, hTe, he⟩ := exists_coindQuotTranslateAlg_eq_of_comp_self U (rootsOfUnityRep K p)
      hcardμ P' hP'
    refine ⟨e, he, Rep.subrepresentation_congr _ ?_ _ _⟩
    rw [hTe]
    ext v
    exact ⟨fun ⟨w, hw⟩ => hw ▸ hPS w, fun hv => ⟨v, hPid v hv⟩⟩
  -- induction on `#A`
  suffices key : ∀ n (A : Rep ℤ G_K) [Finite A], (∀ a : A, p • a = 0) →
      (∀ g ∈ U, ∀ a : A, A.ρ g a = a) → Nat.card A = n → tateEulerChar K A = moduleNorm K A from
    key _ A hpA hUA rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A _ hpA hUA hn
    by_cases hsub : Subsingleton A
    · have : NeZero (Nat.card A : 𝓀[K]) :=
        ⟨by rw [Nat.card_unique, Nat.cast_one]; exact one_ne_zero⟩
      rw [tateEulerChar_of_subsingleton, moduleNorm_eq_one K A]
    have : Nontrivial A := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have : NeZero (Nat.card A : K) := ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero hpK hpA⟩
    have hdA : IsDiscrete A := (isDiscrete_iff A).2 fun x => by
      rw [← coe_repStab]
      exact Subgroup.isOpen_mono (fun g hg => mem_repStab.2 (hUA g hg x)) hU
    -- a character `l : A → μ_p` with `l a ≠ 0`, and the coinduction map `Φ : A → V`
    obtain ⟨l, hl⟩ := exists_linearMap_rootsOfUnityRep_apply_ne_zero K hpA ha
    set Φ := coindQuotLift U A (rootsOfUnityRep K p) hUA hUμ l
    -- `0 → ker Φ → A → Φ(A) → 0`, and `χ(Φ(A)) = ‖#Φ(A)‖`
    set f := Rep.toRangeSubrep Φ
    have hf : Function.Surjective f.hom := Rep.toRangeSubrep_surjective Φ
    obtain ⟨e, he, hrange⟩ := hidem Φ
    have hX : tateEulerChar K (Rep.rangeSubrep Φ) = moduleNorm K (Rep.rangeSubrep Φ) := by
      rw [← hrange]
      exact tateEulerChar_rangeSubrep_coindQuotTranslateAlg_eq_moduleNorm K p U hU hμ hUp he
    rw [tateEulerChar_eq_mul_of_surjective K hdA f hf, moduleNorm_eq_mul_of_natCard_eq_mul K
      (Rep.natCard_X₂_eq_mul_of_shortExact (Rep.kerSubrep_shortExact f hf))]
    congr 1
    -- the kernel is smaller: `a ∉ ker Φ`
    have hfa : f.hom a ≠ 0 := fun h => hl (by
      have h' := congrArg (fun z : Rep.rangeSubrep Φ => (z : V) (QuotientGroup.mk 1)) h
      rw [← coindQuotLift_hom_apply_one U A (rootsOfUnityRep K p) hUA hUμ l a,
        ← Rep.coe_toRangeSubrep_hom_apply]
      exact h')
    refine ih _ ?_ (Rep.kerSubrep f) (fun x => Subtype.ext ?_) (fun g hg x => Subtype.ext ?_) rfl
    · rw [← hn]
      exact Finite.card_subtype_lt (x := a) fun h => hfa h
    · rw [Submodule.coe_smul_of_tower]
      exact hpA x.val
    · exact hUA g hg x.val

end Coprime

end LocalField
