/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftIso
public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInducedAcyclic
public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInvariantsShortExact

/-!
# Shapiro's lemma for an open subgroup of a profinite group

For a profinite group `G`, an open subgroup `H ≤ G` and a discrete `G`-module `A`, the
continuous cohomology of `G` with coefficients in the coinduced module
`Coind_H^G(Res_H A)` is the continuous cohomology of `H` with coefficients in `A`:
`Hⁱ(G, Coind_H^G A) ≅ Hⁱ(H, A)` for every `i ≥ 0`.

## Main definitions

* `ContinuousCohomology.coindQuot H A`: the coinduced module, on the functions `G ⧸ H → A` with
  the action `(g • f)(x) = g • f(g⁻¹ • x)`.
* `ContinuousCohomology.coindQuotFunctor H`: `A ↦ coindQuot H A`, an exact functor.
* `ContinuousCohomology.coindQuotConst H A`: the inclusion `A → coindQuot H A` as the constant
  functions.
* `ContinuousCohomology.coindQuotTranslate H A σ`: for `H` normal, the right translation
  `(T_σ f)(x) = f(x σ)` by `σ ∈ G ⧸ H`, an endomorphism of `coindQuot H A`.

## Main statements

* `ContinuousCohomology.coindQuotFunctor_map_shortExact`: `coindQuot H` is exact.
* `ContinuousCohomology.isDiscrete_coindQuot`: `coindQuot H A` is discrete when `A` is.
* `ContinuousCohomology.coindQuotInvariantsNatIso`: Frobenius reciprocity in degree `0`,
  `(Coind_H^G A)^G ≅ A^H`, naturally in `A`.
* `ContinuousCohomology.coindQuotContIndIso`: `Coind_H^G` of the continuous coinduced module
  `contInd A = C(G, A)` is the continuous coinduced module of `Coind_H^G A`; in particular it is
  acyclic.
* `ContinuousCohomology.nonempty_iso_forgottenContCohomology_coindQuot`: **Shapiro's lemma**,
  `Hⁱ(G, Coind_H^G A) ≅ Hⁱ(H, A)` for every `i`.
* `ContinuousCohomology.coindQuotTranslate_sub_id_eq_zero_iff`: when `σ` generates `G ⧸ H`, the
  kernel of `T_σ - 1` is the constant functions.

## Implementation notes

The proof is by dimension shifting along CFT_clean's continuous dimension shift
`0 → A → contInd A → contShiftUp A → 0` (`ContinuousCohomology.contShiftUpShortComplex`), for all
discrete `A` at once. Its restriction to `H` has an `H`-acyclic middle term
(`ContinuousCohomology.isZero_continuousCohomology_res_contInd`), and its image under the exact
functor `coindQuot H` has a `G`-acyclic middle term, since `coindQuot H (contInd A)` is the
continuous coinduced module of `coindQuot H A` (swap the two arguments of
`G ⧸ H → C(G, A)`; `ContinuousCohomology.isZero_continuousCohomology_contInd`). In degrees
`i ≥ 1` the connecting maps of the two long exact sequences are isomorphisms
`Hⁱ(−, contShiftUp A) ≅ Hⁱ⁺¹(−, A)`; in degree `1` both groups are the cokernel of the map
induced on `H⁰` by `contInd A → contShiftUp A`, and Frobenius reciprocity identifies the two
cokernels. In degree `0` both groups are invariants
(`ContinuousCohomology.forgottenContCohomologyZeroIso`).

The coinduced module is built on the functions on the finite set `G ⧸ H` rather than with
Mathlib's `Rep.coind`, so that its elements are plain functions: exactness is checked pointwise
and the comparison with `contInd` is the swap of two arguments.

This file formalises the node `thm:shapiro-open` of blueprint chapter `chap:poitou-tate`, an input
of `thm:local-euler-poincare-tame`. The constant functions and the right translations of the
coinduced module, with their evaluation lemmas, are listed in the node
`thm:local-euler-poincare-tame`, whose proof filters `Coind_H^G A` by the images of the powers of
`T_σ - 1`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §3 (1.6.4)
* J.-P. Serre, *Galois Cohomology*, Chapter I, §2.5

## Tags

Shapiro's lemma, coinduced module, profinite group, continuous cohomology
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ContinuousCohomology

section CoindQuot

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)

/-- The action `(g • f)(x) = g • f(g⁻¹ • x)` of `G` on the functions `G ⧸ H → A`. -/
-- blueprint: thm:shapiro-open
noncomputable def coindQuotRepr (A : Rep k G) : Representation k G (G ⧸ H → A) where
  toFun g :=
    { toFun := fun f x => A.ρ g (f (g⁻¹ • x))
      map_add' := fun f f' => funext fun x => map_add _ _ _
      map_smul' := fun c f => funext fun x => map_smul _ _ _ }
  map_one' := by
    refine LinearMap.ext fun f => funext fun x => ?_
    simp
  map_mul' g g' := by
    refine LinearMap.ext fun f => funext fun x => ?_
    simp [mul_smul]

/-- The **coinduced module** `Coind_H^G(Res_H A)`, on the functions `G ⧸ H → A` with the action
`(g • f)(x) = g • f(g⁻¹ • x)`. -/
-- blueprint: thm:shapiro-open
noncomputable abbrev coindQuot (A : Rep k G) : Rep k G := Rep.of (coindQuotRepr H A)

/-- The action of `G` on `coindQuot H A`. -/
-- blueprint: thm:shapiro-open
theorem coindQuot_ρ_apply (A : Rep k G) (g : G) (f : G ⧸ H → A) (x : G ⧸ H) :
    (coindQuot H A).ρ g f x = A.ρ g (f (g⁻¹ • x)) :=
  rfl

/-- The **coinduction functor** `A ↦ Coind_H^G(Res_H A)`, acting on morphisms by
postcomposition. -/
-- blueprint: thm:shapiro-open
noncomputable abbrev coindQuotFunctor : Rep k G ⥤ Rep k G where
  obj A := coindQuot H A
  map {A B} φ := Rep.ofHom ⟨LinearMap.compLeft φ.hom.toLinearMap (G ⧸ H), fun g => by
    refine LinearMap.ext fun f => funext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply,
      coindQuot_ρ_apply, coindQuot_ρ_apply, LinearMap.compLeft_apply, Function.comp_apply]
    exact Rep.hom_comm_apply φ g _⟩
  map_id A := rfl
  map_comp φ ψ := rfl

instance : (coindQuotFunctor (k := k) H).Additive where
  map_add := rfl

/-- `coindQuotFunctor H` acts on morphisms by postcomposition. -/
-- blueprint: thm:shapiro-open
theorem coindQuotFunctor_map_hom_apply {A B : Rep k G} (φ : A ⟶ B) (f : G ⧸ H → A)
    (x : G ⧸ H) : ((coindQuotFunctor H).map φ).hom f x = φ.hom (f x) :=
  rfl

/-- **The coinduction functor is exact**: kernels and images of morphisms of functions on
`G ⧸ H` are computed pointwise. -/
-- blueprint: thm:shapiro-open
theorem coindQuotFunctor_map_shortExact {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (S.map (coindQuotFunctor H)).ShortExact := by
  have hf : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  have hg : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  have hex : Function.Exact S.f.hom S.g.hom := by
    have := hS.exact.map (forget₂ (Rep k G) (ModuleCat k))
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 this
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply Functor.reflects_exact_of_faithful (forget₂ (Rep k G) (ModuleCat k))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro f
    constructor
    · intro h
      choose e he using fun x => (hex (f x)).1 (congrFun h x)
      exact ⟨e, funext he⟩
    · rintro ⟨e, rfl⟩
      exact funext fun x => (hex _).2 ⟨e x, rfl⟩
  · rw [Rep.mono_iff_injective]
    exact fun f f' h => funext fun x => hf (congrFun h x)
  · rw [Rep.epi_iff_surjective]
    intro f
    choose e he using fun x => hg (f x)
    exact ⟨e, funext he⟩

/-- `h⁻¹ • H = H` in `G ⧸ H` for `h ∈ H`. -/
-- blueprint: thm:shapiro-open
theorem inv_smul_mk_one (h : H) :
    (h : G)⁻¹ • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1 := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, inv_inv, mul_one]
  exact h.property

/-- `g⁻¹ • gH = H` in `G ⧸ H`. -/
-- blueprint: thm:shapiro-open
theorem inv_smul_mk (g : G) :
    g⁻¹ • (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk 1 := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]

/-- The function `gH ↦ g • a` on `G ⧸ H`, for `a` fixed by `H`. -/
-- blueprint: thm:shapiro-open
noncomputable def coindQuotOfInvariant (A : Rep k G) (a : (Rep.res H.subtype A).ρ.invariants) :
    G ⧸ H → A := fun x =>
  Quotient.liftOn' x (fun g => A.ρ g a.val) fun g g' hgg' => by
    have h := a.property ⟨g⁻¹ * g', QuotientGroup.leftRel_apply.1 hgg'⟩
    rw [Rep.coe_res_obj_ρ', Subgroup.subtype_apply, Subgroup.coe_mk] at h
    calc A.ρ g a.val = A.ρ g (A.ρ (g⁻¹ * g') a.val) := by rw [h]
      _ = A.ρ g' a.val := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

/-- `coindQuotOfInvariant H A a (gH) = g • a`. -/
-- blueprint: thm:shapiro-open
theorem coindQuotOfInvariant_mk (A : Rep k G) (a : (Rep.res H.subtype A).ρ.invariants) (g : G) :
    coindQuotOfInvariant H A a (QuotientGroup.mk g) = A.ρ g a.val :=
  rfl

/-- **Frobenius reciprocity in degree `0`**: a `G`-invariant function `f : G ⧸ H → A` is
determined by `f(H)`, which is `H`-invariant, and every `H`-invariant `a` is `f(H)` for
`f(gH) = g • a`. -/
-- blueprint: thm:shapiro-open
noncomputable def coindQuotInvariantsEquiv (A : Rep k G) :
    (coindQuot H A).ρ.invariants ≃ₗ[k] (Rep.res H.subtype A).ρ.invariants where
  toFun f := ⟨f.val (QuotientGroup.mk 1), fun h => by
    have hf := congrFun (f.property (h : G)) (QuotientGroup.mk 1)
    rw [coindQuot_ρ_apply, inv_smul_mk_one] at hf
    exact hf⟩
  map_add' f f' := rfl
  map_smul' c f := rfl
  invFun a := ⟨coindQuotOfInvariant H A a, fun g => funext fun x => by
    induction x using QuotientGroup.induction_on with | H g' => ?_
    rw [coindQuot_ρ_apply, MulAction.Quotient.smul_mk, smul_eq_mul, coindQuotOfInvariant_mk,
      coindQuotOfInvariant_mk, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
  left_inv f := Subtype.ext <| funext fun x => by
    induction x using QuotientGroup.induction_on with | H g => ?_
    have hf := congrFun (f.property g) (QuotientGroup.mk g)
    rw [coindQuot_ρ_apply, inv_smul_mk] at hf
    exact (coindQuotOfInvariant_mk H A _ g).trans hf
  right_inv a := Subtype.ext <| (coindQuotOfInvariant_mk H A a 1).trans <| by
    rw [map_one, one_apply_eq_self]

/-- `coindQuotInvariantsEquiv` evaluates a `G`-invariant function at the coset `H`. -/
-- blueprint: thm:shapiro-open
theorem coindQuotInvariantsEquiv_apply (A : Rep k G) (f : (coindQuot H A).ρ.invariants) :
    (coindQuotInvariantsEquiv H A f).val = f.val (QuotientGroup.mk 1) :=
  rfl

/-- `coindQuotInvariantsEquiv` is natural in `A`: evaluation at the coset `H` commutes with the
maps induced by a morphism `φ : A ⟶ B` (`ContinuousCohomology.coindQuotInvariantsEquiv_apply`). -/
-- blueprint: thm:shapiro-open
theorem coindQuotInvariantsEquiv_naturality {A B : Rep k G} (φ : A ⟶ B) :
    (Rep.invariantsFunctor k G).map ((coindQuotFunctor H).map φ) ≫
        (coindQuotInvariantsEquiv H B).toModuleIso.hom =
      (coindQuotInvariantsEquiv H A).toModuleIso.hom ≫
        (Rep.invariantsFunctor k H).map ((Rep.resFunctor H.subtype).map φ) := by
  ext f
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_hom, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    coindQuotInvariantsEquiv_apply]
  exact congrArg ((Rep.resFunctor H.subtype).map φ).hom (coindQuotInvariantsEquiv_apply H A f).symm

/-- **Frobenius reciprocity in degree `0`, natural version**: the invariants of the coinduced
module are, naturally in `A`, the `H`-invariants of `A`. -/
-- blueprint: thm:shapiro-open
noncomputable def coindQuotInvariantsNatIso :
    coindQuotFunctor H ⋙ Rep.invariantsFunctor k G ≅
      Rep.resFunctor H.subtype ⋙ Rep.invariantsFunctor k H :=
  NatIso.ofComponents (fun A => (coindQuotInvariantsEquiv H A).toModuleIso)
    (coindQuotInvariantsEquiv_naturality H)

end CoindQuot

section ConstTranslate

/-! ### The constant functions and the right translations -/

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)

/-- The inclusion of `A` into `coindQuot H A` as the constant functions. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable def coindQuotConst (A : Rep k G) : A ⟶ coindQuot H A :=
  Rep.ofHom ⟨{ toFun := fun a _ => a,
               map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl },
    fun g => LinearMap.ext fun a => funext fun x => (coindQuot_ρ_apply H A g (fun _ => a) x).symm⟩

/-- `coindQuotConst H A a` is the constant function with value `a`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem coindQuotConst_hom_apply (A : Rep k G) (a : A) (x : G ⧸ H) :
    (coindQuotConst H A).hom a x = a :=
  rfl

/-- The inclusion of `A` into `coindQuot H A` as the constant functions is injective: evaluate at
the coset `H`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem coindQuotConst_injective (A : Rep k G) : Function.Injective (coindQuotConst H A).hom :=
  fun _ _ h => congrFun h (QuotientGroup.mk 1)

/-- Right translation by `σ ∈ G ⧸ H` on the coinduced module `coindQuot H A`, for `H` normal:
`(T f)(x) = f(x σ)`; it commutes with the action. -/
-- blueprint: thm:local-euler-poincare-tame
noncomputable def coindQuotTranslate [H.Normal] (A : Rep k G) (σ : G ⧸ H) :
    coindQuot H A ⟶ coindQuot H A :=
  Rep.ofHom ⟨{ toFun := fun f x => f (x * σ),
               map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl },
    fun g => LinearMap.ext fun f => funext fun x => by
      -- `-implicitDefEqProofs`: each rewrite enters the term as its lemma, not as a defeq cast
      simp -implicitDefEqProofs only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [coindQuot_ρ_apply, coindQuot_ρ_apply]
      induction x using QuotientGroup.induction_on with | H x => ?_
      induction σ using QuotientGroup.induction_on with | H s => ?_
      simp only [← QuotientGroup.mk_mul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]⟩

/-- `coindQuotTranslate H A σ` is the right translation by `σ`: `(T f)(x) = f(x σ)`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem coindQuotTranslate_hom_apply [H.Normal] (A : Rep k G) (σ : G ⧸ H) (f : coindQuot H A)
    (x : G ⧸ H) : (coindQuotTranslate H A σ).hom f x = f (x * σ) :=
  rfl

/-- The powers of the right translation by `σ` are the right translations by the powers of `σ`:
`(T_σʲ f)(x) = f(x σʲ)`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem coindQuotTranslate_pow_apply [H.Normal] (A : Rep k G) (σ : G ⧸ H) (j : ℕ)
    (f : coindQuot H A) (x : G ⧸ H) :
    (((coindQuotTranslate H A σ).hom.toLinearMap ^ j) f) x = f (x * σ ^ j) := by
  induction j generalizing f with
  | zero => rw [pow_zero, pow_zero, mul_one, one_apply_eq_self]
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, ← mul_assoc,
      Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslate_hom_apply]

/-- `T_σ - 1` vanishes exactly on the constant functions when `σ` generates `G ⧸ H`. -/
-- blueprint: thm:local-euler-poincare-tame
theorem coindQuotTranslate_sub_id_eq_zero_iff [H.Normal] (A : Rep k G) (σ : G ⧸ H)
    (hσ : ∀ x : G ⧸ H, ∃ i : ℕ, σ ^ i = x) (f : coindQuot H A) :
    (coindQuotTranslate H A σ - 𝟙 _).hom f = 0 ↔ f ∈ Set.range (coindQuotConst H A).hom := by
  rw [Rep.sub_hom, Representation.IntertwiningMap.coe_sub, Pi.sub_apply, Rep.hom_id,
    Representation.IntertwiningMap.id_apply, sub_eq_zero]
  constructor
  · intro hf
    have hpow (j : ℕ) (x : G ⧸ H) : f (x * σ ^ j) = f x := by
      induction j with
      | zero => rw [pow_zero, mul_one]
      | succ j ih =>
        rw [pow_succ, ← mul_assoc, ← coindQuotTranslate_hom_apply H A σ f (x * σ ^ j), hf, ih]
    refine ⟨f 1, funext fun x => ?_⟩
    obtain ⟨i, hi⟩ := hσ x
    rw [coindQuotConst_hom_apply, ← hpow i 1, one_mul, hi]
  · rintro ⟨a, rfl⟩
    funext x
    rw [coindQuotTranslate_hom_apply, coindQuotConst_hom_apply, coindQuotConst_hom_apply]

end ConstTranslate

section Discrete

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G)

/-- The stabiliser of a coset `g₀H` is open when `H` is: it is the preimage of `H` under the
continuous map `g ↦ g₀⁻¹ g g₀`. -/
-- blueprint: thm:shapiro-open
theorem isOpen_setOf_smul_eq (hH : IsOpen (H : Set G)) (x : G ⧸ H) :
    IsOpen {g : G | g • x = x} := by
  induction x using QuotientGroup.induction_on with | H g₀ => ?_
  have hset : {g : G | g • (QuotientGroup.mk g₀ : G ⧸ H) = QuotientGroup.mk g₀} =
      (fun g => g₀⁻¹ * g * g₀) ⁻¹' (H : Set G) := by
    ext g
    have e : (g * g₀)⁻¹ * g₀ = (g₀⁻¹ * g * g₀)⁻¹ := by group
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, MulAction.Quotient.smul_mk, smul_eq_mul,
      QuotientGroup.eq, SetLike.mem_coe, e, inv_mem_iff]
  rw [hset]
  exact hH.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- **The coinduced module of a discrete module is discrete**: the stabiliser of `f` contains
the open subgroup of the `g` fixing every coset `x` and every value `f x`. -/
-- blueprint: thm:shapiro-open
theorem isDiscrete_coindQuot (hH : IsOpen (H : Set G)) [Finite (G ⧸ H)] {A : Rep k G}
    (hA : IsDiscrete A) : IsDiscrete (coindQuot H A) := by
  intro f
  set T : Set G := ⋂ x : G ⧸ H, ({g : G | g • x = x} ∩ {g : G | A.ρ g (f x) = f x}) with hT
  have hopen : IsOpen T :=
    isOpen_iInter_of_finite fun x => (isOpen_setOf_smul_eq H hH x).inter (hA (f x))
  have hsub : T ⊆ (repStab (coindQuot H A) f : Set G) := by
    intro g hg
    rw [hT, Set.mem_iInter] at hg
    rw [SetLike.mem_coe, mem_repStab]
    funext x
    obtain ⟨h₁, h₂⟩ := hg x
    have hx : g⁻¹ • x = x := by
      rw [inv_smul_eq_iff]
      exact h₁.symm
    rw [coindQuot_ρ_apply, hx]
    exact h₂
  have h₁ : (1 : G) ∈ T := by
    rw [hT, Set.mem_iInter]
    intro x
    refine ⟨one_smul G x, ?_⟩
    rw [Set.mem_ofPred_eq, map_one, one_apply_eq_self]
  rw [← coe_repStab]
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hopen.mem_nhds h₁) hsub)

end Discrete

section ContInd

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) [Finite (G ⧸ H)]

/-- **Coinduction commutes with the continuous coinduced module**:
`Coind_H^G(C(G, A)) ≅ C(G, Coind_H^G A)`, by swapping the two arguments of
`G ⧸ H → C(G, A)`. A function `F : G ⧸ H → C(G, A)` gives the continuous map
`τ ↦ (x ↦ F x τ)` into the discrete module `G ⧸ H → A`, as `G ⧸ H` is finite. -/
-- blueprint: thm:shapiro-open
noncomputable def coindQuotContIndIso (A : Rep k G) :
    coindQuot H (contInd A) ≅ contInd (coindQuot H A) := by
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : IsTopologicalAddGroup A :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  haveI : ContinuousConstSMul k A := ⟨fun _ => continuous_of_discreteTopology⟩
  letI : TopologicalSpace (coindQuot H A) := ⊥
  haveI : DiscreteTopology (coindQuot H A) := ⟨rfl⟩
  haveI : IsTopologicalAddGroup (coindQuot H A) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  haveI : ContinuousConstSMul k (coindQuot H A) := ⟨fun _ => continuous_of_discreteTopology⟩
  let cA : contInd A → C(G, A) := fun f => f
  let cQ : contInd (coindQuot H A) → C(G, coindQuot H A) := fun f => f
  have hfwd : ∀ F : G ⧸ H → contInd A,
      Continuous fun τ : G => ((fun x => cA (F x) τ : G ⧸ H → A) : coindQuot H A) := by
    intro F
    rw [continuous_discrete_rng]
    intro b
    have hset : (fun τ : G => ((fun x => cA (F x) τ : G ⧸ H → A) : coindQuot H A)) ⁻¹' {b} =
        ⋂ x, (cA (F x)) ⁻¹' {b x} := by
      ext τ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      exact funext_iff
    rw [hset]
    exact isOpen_iInter_of_finite fun x => (isOpen_discrete _).preimage (cA (F x)).continuous
  refine Rep.mkIso (Representation.Equiv.mk
    { toFun := fun F => (⟨fun τ => ((fun x => cA (F x) τ : G ⧸ H → A) : coindQuot H A),
        hfwd F⟩ : C(G, coindQuot H A))
      map_add' := fun F F' => by
        apply ContinuousMap.ext; intro τ; rfl
      map_smul' := fun c F => by
        apply ContinuousMap.ext; intro τ; rfl
      invFun := fun Ψ x => (⟨fun τ => cQ Ψ τ x,
        (continuous_of_discreteTopology (f := fun f : coindQuot H A => f x)).comp
          (cQ Ψ).continuous⟩ : C(G, A))
      left_inv := fun F => by
        funext x
        apply ContinuousMap.ext
        intro τ
        rfl
      right_inv := fun Ψ => by
        apply ContinuousMap.ext
        intro τ
        rfl } ?_)
  intro g
  apply LinearMap.ext
  intro F
  apply ContinuousMap.ext
  intro τ
  funext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, contIndRepr_apply_apply, coindQuot_ρ_apply]
  -- `-implicitDefEqProofs`: each rewrite enters the term as its lemma, not as a defeq cast
  simp -implicitDefEqProofs only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
  rw [coindQuot_ρ_apply]
  exact contIndRepr_apply_apply A g (F (g⁻¹ • x)) τ

variable [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G]

/-- **`Coind_H^G(C(G, A))` is acyclic**: it is the continuous coinduced module of the discrete
module `Coind_H^G A` (`ContinuousCohomology.coindQuotContIndIso`), whose continuous cohomology
vanishes in positive degrees (`ContinuousCohomology.isZero_continuousCohomology_contInd`). -/
-- blueprint: thm:shapiro-open
theorem isZero_continuousCohomology_coindQuot_contInd (hH : IsOpen (H : Set G))
    {A : Rep.{u} k G} (hA : IsDiscrete A) (i : ℕ) (hi : 1 ≤ i) :
    IsZero (continuousCohomology i (discreteModel (coindQuot H (contInd A)))) :=
  isZero_continuousCohomology_discreteModel_of_iso (coindQuotContIndIso H A) i
    (isZero_continuousCohomology_contInd (isDiscrete_coindQuot H hH hA) i hi)

end ContInd

section Cokernel

/-- In two exact sequences `X₁ → X₂ → X₃ → 0` of modules, isomorphisms of the first two terms
compatible with the first maps give an isomorphism of the third terms, the cokernels. -/
-- blueprint: thm:shapiro-open
theorem _root_.CategoryTheory.ShortComplex.Exact.nonempty_iso_X₃ {R : Type*} [Ring R]
    {S S' : ShortComplex (ModuleCat R)} (hS : S.Exact) (hS' : S'.Exact) [Epi S.g] [Epi S'.g]
    (α : S.X₁ ≅ S'.X₁) (β : S.X₂ ≅ S'.X₂) (w : S.f ≫ β.hom = α.hom ≫ S'.f) :
    Nonempty (S.X₃ ≅ S'.X₃) :=
  ⟨hS.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel S.f) ≪≫
    cokernel.mapIso S.f S'.f α β w ≪≫
    (hS'.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel S'.f)).symm⟩

end Cokernel

section ShapiroZero

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)

/-- **Shapiro's lemma in degree `0`**: `H⁰(G, Coind_H^G A) ≅ H⁰(H, A)`; both are invariants
(`ContinuousCohomology.forgottenContCohomologyZeroIso`), identified by Frobenius reciprocity
(`ContinuousCohomology.coindQuotInvariantsEquiv`). -/
-- blueprint: thm:shapiro-open
noncomputable def shapiroZeroIso [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : Rep.{u} k G) :
    (forgottenContCohomologyFunctor 0).obj (coindQuot.{u, u} H A) ≅
      (forgottenContCohomologyFunctor 0).obj (Rep.res H.subtype A) :=
  forgottenContCohomologyZeroIso.app (coindQuot.{u, u} H A) ≪≫
    (coindQuotInvariantsEquiv.{u, u} H A).toModuleIso ≪≫
    (forgottenContCohomologyZeroIso.app (Rep.res H.subtype A)).symm

/-- The degree-`0` Shapiro isomorphism is natural in `A`. -/
-- blueprint: thm:shapiro-open
theorem shapiroZeroIso_naturality [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G]
    [IsTopologicalGroup G] {A B : Rep.{u} k G} (φ : A ⟶ B) :
    (forgottenContCohomologyFunctor 0).map ((coindQuotFunctor.{u, u} H).map φ) ≫
        (shapiroZeroIso H B).hom =
      (shapiroZeroIso H A).hom ≫
        (forgottenContCohomologyFunctor 0).map ((Rep.resFunctor H.subtype).map φ) := by
  have h₁ := forgottenContCohomologyZeroIso.hom.naturality
    ((coindQuotFunctor.{u, u} (k := k) H).map φ)
  have h₂ := forgottenContCohomologyZeroIso.inv.naturality
    ((Rep.resFunctor.{u} (k := k) H.subtype).map φ)
  rw [shapiroZeroIso, shapiroZeroIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% (coindQuotInvariantsEquiv_naturality H φ), h₂]

end ShapiroZero

section Shapiro

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  (H : Subgroup G) [CompactSpace H]

/-- **Shapiro's lemma** for an open subgroup `H` of a profinite group `G`: for every discrete
`G`-module `A` and every `i ≥ 0`, `Hⁱ(G, Coind_H^G A) ≅ Hⁱ(H, A)` (continuous cohomology).

By induction on `i`, for all discrete `A` at once, along the continuous dimension shift
`0 → A → contInd A → contShiftUp A → 0` and its images under `coindQuot H` and `Res_H`, whose
middle terms are acyclic (`ContinuousCohomology.isZero_continuousCohomology_coindQuot_contInd`,
`ContinuousCohomology.isZero_continuousCohomology_res_contInd`). In degree `1` both groups are the
cokernel of the map induced on `H⁰` by `contInd A → contShiftUp A`, and the degree-`0`
isomorphism is natural (`ContinuousCohomology.shapiroZeroIso_naturality`); in degrees
`i + 1 ≥ 2` both connecting maps `Hⁱ(−, contShiftUp A) → Hⁱ⁺¹(−, A)` are isomorphisms. -/
-- blueprint: thm:shapiro-open
theorem nonempty_iso_forgottenContCohomology_coindQuot (hH : IsOpen (H : Set G)) (i : ℕ) :
    ∀ (A : Rep.{u} k G), IsDiscrete A →
      Nonempty ((forgottenContCohomologyFunctor i).obj (coindQuot.{u, u} H A) ≅
        (forgottenContCohomologyFunctor i).obj (Rep.res H.subtype A)) := by
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  have hHc : IsClosed (H : Set G) := H.isClosed_of_isOpen hH
  induction i with
  | zero => exact fun A _ => ⟨shapiroZeroIso H A⟩
  | succ j ih =>
    intro A hA
    -- the dimension shift, and its images under `coindQuot H` and `Res_H`
    have hSG := coindQuotFunctor_map_shortExact.{u, u} H
      (contShiftUpShortComplex_shortExact.{u, u} A)
    have hdG : IsDiscrete
        ((contShiftUpShortComplex.{u, u} A).map (coindQuotFunctor.{u, u} H)).X₂ :=
      isDiscrete_coindQuot H hH (isDiscrete_contInd hA)
    have hzG (n : ℕ) (hn : 1 ≤ n) : IsZero ((forgottenContCohomologyFunctor n).obj
        ((contShiftUpShortComplex.{u, u} A).map (coindQuotFunctor.{u, u} H)).X₂) :=
      (isZero_forgottenContCohomology_iff n _).2
        (isZero_continuousCohomology_coindQuot_contInd H hH hA n hn)
    have hSH := resContShiftUpShortComplex_shortExact A H
    have hdH : IsDiscrete (resContShiftUpShortComplex A H).X₂ :=
      isDiscrete_res (contInd A) H (isDiscrete_contInd hA)
    have hzH (n : ℕ) (hn : 1 ≤ n) : IsZero ((forgottenContCohomologyFunctor n).obj
        (resContShiftUpShortComplex A H).X₂) :=
      (isZero_forgottenContCohomology_iff n _).2
        (isZero_continuousCohomology_res_contInd A hA H hHc n hn)
    rcases j with _ | j
    · -- degree `1`: both groups are the cokernel of the map induced on `H⁰`
      have : Epi (mapShortComplex₃ hSG hdG (i := 0) (j := 1) rfl).g :=
        epi_δ_of_isZero hSG hdG 0 (hzG 1 le_rfl)
      have : Epi (mapShortComplex₃ hSH hdH (i := 0) (j := 1) rfl).g :=
        epi_δ_of_isZero hSH hdH 0 (hzH 1 le_rfl)
      exact (mapShortComplex₃_exact hSG hdG (i := 0) (j := 1) rfl).nonempty_iso_X₃
        (mapShortComplex₃_exact hSH hdH (i := 0) (j := 1) rfl)
        (shapiroZeroIso H _) (shapiroZeroIso H _)
        (shapiroZeroIso_naturality H (contShiftUpShortComplex.{u, u} A).g)
    · -- degrees `j + 2 ≥ 2`: the connecting maps are isomorphisms
      have := isIso_δ_of_isZero hSG hdG (j + 1) (hzG (j + 1) (by omega))
        (hzG (j + 1 + 1) (by omega))
      have := isIso_δ_of_isZero hSH hdH (j + 1) (hzH (j + 1) (by omega))
        (hzH (j + 1 + 1) (by omega))
      obtain ⟨e⟩ := ih (contShiftUp A) (isDiscrete_contShiftUp hA)
      exact ⟨(asIso (δ hSG hdG (j + 1) (j + 1 + 1) rfl)).symm ≪≫ e ≪≫
        asIso (δ hSH hdH (j + 1) (j + 1 + 1) rfl)⟩

end Shapiro

end ContinuousCohomology
