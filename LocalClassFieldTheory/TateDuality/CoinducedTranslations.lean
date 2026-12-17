/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.EulerPoincare
public import LocalClassFieldTheory.RepresentationTheory.IdempotentImage
public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyBiproductZero

/-!
# The translations of a coinduced module

For `H` a normal subgroup of a group `G` and `A` a `G`-module, the right translations
`(T_σ f)(x) = f(x σ)`, `σ ∈ G ⧸ H`, of the coinduced module `Coind_H^G A = coindQuot H A`
(`ContinuousCohomology.coindQuotTranslate`) commute with the action of `G`, so they make
`Coind_H^G A` a module over `k[G ⧸ H]` by endomorphisms of representations, and every functor
(continuous cohomology, for instance) inherits an action of `k[G ⧸ H]`.

When `A` has prime order `p`, every endomorphism of the representation `Coind_H^G A` is a
translation `T_e`, `e ∈ ℤ[G ⧸ H]`, and an idempotent endomorphism is the translation by an
idempotent modulo `p`; with Maschke's theorem
(`Representation.exists_equivariant_proj_of_nsmul_eq_zero`), every image of a morphism into
`Coind_H^G A` is then the image of such an idempotent.

## Main definitions

* `ContinuousCohomology.coindQuotTranslateRep`, `ContinuousCohomology.coindQuotTranslateAlg`: the
  right translations of a coinduced module, as a representation of `G ⧸ H`, and the action of
  `k[G ⧸ H]`.
* `ContinuousCohomology.coindQuotTranslateMapRep`: the induced representation of `G ⧸ H` on
  `F(coindQuot H A)`, for a functor `F`.
* `ContinuousCohomology.coindQuotLift`: the coinduction map `A → Coind_H^G B`,
  `a ↦ (gH ↦ g l(g⁻¹ a))`, attached to a linear map `l : A → B`, for `H` fixing `A` and `B`.
* `Rep.rangeSubrep`, `Rep.toRangeSubrep`: the image of a morphism of representations, and the
  corestriction of the morphism to it.

## Main statements

* `ContinuousCohomology.map_coindQuotTranslateAlg`: an additive functor carries the action of
  `e ∈ ℤ[G ⧸ H]` to the action of `e` through `coindQuotTranslateMapRep`.
* `ContinuousCohomology.natCard_obj_rangeSubrep`: for an idempotent endomorphism `P` and any
  functor `F`, `F(P X)` has the order of the image of `F(P)`.
* `ContinuousCohomology.exists_coindQuotTranslateAlg_eq`,
  `ContinuousCohomology.exists_coindQuotTranslateAlg_eq_of_comp_self`: for `A` of prime order `p`,
  the endomorphisms of `Coind_H^G A` are the translations `T_e`, and the idempotent ones are the
  `T_e` with `e² ≡ e mod p`.
* `ContinuousCohomology.natCardRange_coindQuotTranslateRep`: the translations of `Coind_H^G A`
  form the left regular representation `Representation.funLeft`.

This file formalises the blueprint node `thm:coinduced-translations` of chapter
`chap:poitou-tate`, an input of `thm:local-euler-poincare-wild-coprime`.

## Tags

coinduced module, translation, group ring, idempotent
-/

@[expose] public section

open CategoryTheory

universe u

namespace ContinuousCohomology

/-- The forgetful functor from topological `ℤ`-modules is additive. -/
-- blueprint: thm:coinduced-translations
instance forgetTopModuleCat_additive : (forgetTopModuleCat ℤ).Additive :=
  ⟨rfl⟩

/-- Continuous cohomology `Hⁱ(G, -)` (with the topology forgotten) is an additive functor. -/
-- blueprint: thm:coinduced-translations
instance forgottenContCohomologyFunctor_additive {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (i : ℕ) :
    (forgottenContCohomologyFunctor (k := ℤ) (H := G) i).Additive := by
  unfold forgottenContCohomologyFunctor forgottenContCochainComplex
  infer_instance

end ContinuousCohomology

namespace ContinuousCohomology

section Translate

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G) [H.Normal]

/-- The right translations `T_σ` of `coindQuot H A`, `σ ∈ G ⧸ H`, as a representation of
`G ⧸ H`: `T_σ T_τ = T_{στ}`. -/
-- blueprint: thm:coinduced-translations
noncomputable def coindQuotTranslateRep (A : Rep.{u} k G) :
    Representation k (G ⧸ H) (coindQuot H A) where
  toFun σ := (coindQuotTranslate H A σ).hom.toLinearMap
  map_one' := LinearMap.ext fun f => funext fun x => by
    rw [Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslate_hom_apply, mul_one]
    rfl
  map_mul' σ τ := LinearMap.ext fun f => funext fun x => by
    rw [mul_apply_eq_comp, Representation.IntertwiningMap.toLinearMap_apply,
      coindQuotTranslate_hom_apply, Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslate_hom_apply,
      coindQuotTranslate_hom_apply, mul_assoc]

/-- `T_σ` in `ContinuousCohomology.coindQuotTranslateRep`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateRep_apply (A : Rep.{u} k G) (σ : G ⧸ H) (f : coindQuot H A) :
    coindQuotTranslateRep H A σ f = (coindQuotTranslate H A σ).hom f :=
  rfl

/-- The action of `e ∈ k[G ⧸ H]` on `coindQuot H A` by translations, a morphism of
representations (each `T_σ` is). -/
-- blueprint: thm:coinduced-translations
noncomputable def coindQuotTranslateAlg (A : Rep.{u} k G) (e : MonoidAlgebra k (G ⧸ H)) :
    coindQuot H A ⟶ coindQuot H A :=
  Rep.ofHom ⟨(coindQuotTranslateRep H A).asAlgebraHom e, fun g => LinearMap.ext fun f =>
    Representation.asAlgebraHom_apply_comm (ρ := coindQuotTranslateRep H A)
      (σ := coindQuotTranslateRep H A) ((coindQuot H A).ρ g)
      (fun σ v => by
        rw [coindQuotTranslateRep_apply, coindQuotTranslateRep_apply]
        exact (Rep.hom_comm_apply (coindQuotTranslate H A σ) g v).symm) e f |>.symm⟩

/-- `coindQuotTranslateAlg H A e` acts as `e` through `coindQuotTranslateRep`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateAlg_hom_apply (A : Rep.{u} k G) (e : MonoidAlgebra k (G ⧸ H))
    (f : coindQuot H A) :
    (coindQuotTranslateAlg H A e).hom f = (coindQuotTranslateRep H A).asAlgebraHom e f :=
  rfl

/-- `T_1 = 1`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslate_one (A : Rep.{u} k G) : coindQuotTranslate H A 1 = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => funext fun x => by
    rw [Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslate_hom_apply, mul_one]
    rfl))

/-- `T_{στ} = T_σ ∘ T_τ`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslate_mul (A : Rep.{u} k G) (σ τ : G ⧸ H) :
    coindQuotTranslate H A (σ * τ) = coindQuotTranslate H A τ ≫ coindQuotTranslate H A σ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => funext fun x => by
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply, coindQuotTranslate_hom_apply,
      coindQuotTranslate_hom_apply, coindQuotTranslate_hom_apply, mul_assoc]))

/-- `T_0 = 0`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateAlg_zero (A : Rep.{u} k G) : coindQuotTranslateAlg H A 0 = 0 :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
    rw [Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslateAlg_hom_apply,
      map_zero]
    rfl))

/-- `T_{a + b} = T_a + T_b`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateAlg_add (A : Rep.{u} k G) (a b : MonoidAlgebra k (G ⧸ H)) :
    coindQuotTranslateAlg H A (a + b) = coindQuotTranslateAlg H A a + coindQuotTranslateAlg H A b :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply, Rep.add_hom,
      Representation.IntertwiningMap.coe_add, Pi.add_apply, coindQuotTranslateAlg_hom_apply,
      coindQuotTranslateAlg_hom_apply, coindQuotTranslateAlg_hom_apply, map_add,
      LinearMap.add_apply]))

/-- `T_{r σ} = r T_σ`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateAlg_single (A : Rep.{u} k G) (σ : G ⧸ H) (r : k) :
    coindQuotTranslateAlg H A (MonoidAlgebra.single σ r) = r • coindQuotTranslate H A σ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslateAlg_hom_apply,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, coindQuotTranslateRep_apply,
      Rep.smul_hom, Representation.IntertwiningMap.smul_apply]))

/-- `T_{1 σ} = T_σ`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateAlg_single_one (A : Rep.{u} k G) (σ : G ⧸ H) :
    coindQuotTranslateAlg H A (MonoidAlgebra.single σ 1) = coindQuotTranslate H A σ := by
  rw [coindQuotTranslateAlg_single, one_smul]

/-- `T_e` is idempotent when `e` acts idempotently. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateAlg_comp_self (A : Rep.{u} k G) (e : MonoidAlgebra k (G ⧸ H))
    (h : ∀ f, (coindQuotTranslateRep H A).asAlgebraHom e
      ((coindQuotTranslateRep H A).asAlgebraHom e f) =
        (coindQuotTranslateRep H A).asAlgebraHom e f) :
    coindQuotTranslateAlg H A e ≫ coindQuotTranslateAlg H A e = coindQuotTranslateAlg H A e :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply, coindQuotTranslateAlg_hom_apply,
      coindQuotTranslateAlg_hom_apply]
    exact h f))

/-- **The averaging element acts by summation**: `T_{∑ r σ} f` is the constant function
`r ∑_y f(y)`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateAlg_sum_single_apply [Fintype (G ⧸ H)] (A : Rep.{u} k G) (r : k)
    (f : coindQuot H A) (x : G ⧸ H) :
    (coindQuotTranslateAlg H A (∑ σ, MonoidAlgebra.single σ r)).hom f x = r • ∑ y, f y := by
  rw [coindQuotTranslateAlg_hom_apply, map_sum, LinearMap.sum_apply, Finset.sum_apply,
    Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun σ => ?_
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, coindQuotTranslateRep_apply,
    Pi.smul_apply, coindQuotTranslate_hom_apply, Equiv.coe_mulLeft]

/-- The translations of `coindQuot H A` induce a representation of `G ⧸ H` on `F(coindQuot H A)`
for every functor `F`. -/
-- blueprint: thm:coinduced-translations
noncomputable def coindQuotTranslateMapRep (F : Rep.{u} k G ⥤ ModuleCat.{u} k) (A : Rep.{u} k G) :
    Representation k (G ⧸ H) (F.obj (coindQuot H A)) where
  toFun σ := (F.map (coindQuotTranslate H A σ)).hom
  map_one' := by
    rw [coindQuotTranslate_one, F.map_id]
    rfl
  map_mul' σ τ := by
    rw [coindQuotTranslate_mul, F.map_comp]
    rfl

/-- `T_σ` on `F(coindQuot H A)` in `ContinuousCohomology.coindQuotTranslateMapRep` is `F(T_σ)`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateMapRep_apply (F : Rep.{u} k G ⥤ ModuleCat.{u} k) (A : Rep.{u} k G)
    (σ : G ⧸ H) : coindQuotTranslateMapRep H F A σ = (F.map (coindQuotTranslate H A σ)).hom :=
  rfl

end Translate

/-- **The action of `e` on `F(coindQuot H A)`**: for an additive functor `F`,
`F(coindQuotTranslateAlg H A e)` is the action of `e` through
`ContinuousCohomology.coindQuotTranslateMapRep`. -/
-- blueprint: thm:coinduced-translations
theorem map_coindQuotTranslateAlg {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    (F : Rep.{0} ℤ G ⥤ ModuleCat.{0} ℤ) [F.Additive] (A : Rep.{0} ℤ G)
    (e : MonoidAlgebra ℤ (G ⧸ H)) :
    (F.map (coindQuotTranslateAlg H A e)).hom =
      (coindQuotTranslateMapRep H F A).asAlgebraHom e := by
  have hzero : (F.map (coindQuotTranslateAlg H A 0)).hom = 0 := by
    rw [coindQuotTranslateAlg_zero, F.map_zero]
    rfl
  have hadd (a b : MonoidAlgebra ℤ (G ⧸ H)) : (F.map (coindQuotTranslateAlg H A (a + b))).hom =
      (F.map (coindQuotTranslateAlg H A a)).hom + (F.map (coindQuotTranslateAlg H A b)).hom := by
    rw [coindQuotTranslateAlg_add, F.map_add, ModuleCat.hom_add]
  have hone (σ : G ⧸ H) : (F.map (coindQuotTranslateAlg H A (MonoidAlgebra.single σ 1))).hom =
      coindQuotTranslateMapRep H F A σ := by
    rw [coindQuotTranslateAlg_single_one, coindQuotTranslateMapRep_apply]
  induction e using MonoidAlgebra.induction_linear with
  | zero => rw [hzero, map_zero]
  | add a b ha hb => rw [hadd, map_add, ha, hb]
  | single σ r =>
    induction r using Int.induction_on with
    | zero => rw [MonoidAlgebra.single_zero, hzero, map_zero]
    | succ r ih =>
      rw [MonoidAlgebra.single_add, hadd, map_add, ih, hone,
        Representation.asAlgebraHom_single_one]
    | pred r ih =>
      have e1 : MonoidAlgebra.single σ (-(r : ℤ) - 1) + MonoidAlgebra.single σ 1 =
          MonoidAlgebra.single σ (-(r : ℤ)) := by
        rw [← MonoidAlgebra.single_add, sub_add_cancel]
      have h1 := hadd (MonoidAlgebra.single σ (-(r : ℤ) - 1)) (MonoidAlgebra.single σ 1)
      rw [e1, ih, hone] at h1
      have h2 := map_add (coindQuotTranslateMapRep H F A).asAlgebraHom
        (MonoidAlgebra.single σ (-(r : ℤ) - 1)) (MonoidAlgebra.single σ 1)
      rw [e1, Representation.asAlgebraHom_single_one] at h2
      exact add_right_cancel (h1.symm.trans h2)

end ContinuousCohomology

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G) [H.Normal]

/-- The right translations are natural in the module. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslate_naturality {A B : Rep.{u} k G} (f : A ⟶ B) (σ : G ⧸ H) :
    (coindQuotFunctor H).map f ≫ coindQuotTranslate H B σ =
      coindQuotTranslate H A σ ≫ (coindQuotFunctor H).map f :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun g => funext fun x => by
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.comp_apply,
      coindQuotTranslate_hom_apply, coindQuotFunctor_map_hom_apply,
      coindQuotFunctor_map_hom_apply, coindQuotTranslate_hom_apply]))

/-- The image of a morphism of representations, as a representation. -/
-- blueprint: thm:coinduced-translations
noncomputable abbrev _root_.Rep.rangeSubrep {G' : Type u} [Monoid G'] {A B : Rep.{u} k G'}
    (f : A ⟶ B) : Rep.{u} k G' :=
  Rep.subrepresentation B (LinearMap.range f.hom.toLinearMap) (Rep.range_le_comap f)

/-- The image of a morphism into a finite representation is finite. -/
-- blueprint: thm:coinduced-translations
theorem _root_.Rep.finite_rangeSubrep {G' : Type u} [Monoid G'] {A B : Rep.{u} k G'} [Finite B]
    (f : A ⟶ B) : Finite (Rep.rangeSubrep f) :=
  Subtype.finite

/-- An element of the image of a morphism, as an element of the target. -/
-- blueprint: thm:coinduced-translations
theorem _root_.Rep.rangeSubrep_coe_mem {G' : Type u} [Monoid G'] {A B : Rep.{u} k G'}
    (f : A ⟶ B) (x : Rep.rangeSubrep f) : ∃ a, f.hom a = (x : B) :=
  x.property

/-- **An image as a representation, through an injective model**: if `ι : A ⟶ X` is injective
with the image of `f : B ⟶ X`, then `A ≅ Rep.rangeSubrep f`. -/
-- blueprint: thm:coinduced-translations
noncomputable def rangeSubrepIsoOfInjective {G' : Type u} [Monoid G'] {A B X : Rep.{u} k G'}
    (f : B ⟶ X) (ι : A ⟶ X) (hι : Function.Injective ι.hom)
    (h : ∀ x, (∃ y, f.hom y = x) ↔ ∃ a, ι.hom a = x) : A ≅ Rep.rangeSubrep f :=
  have hmem (a : A) : ι.hom a ∈ LinearMap.range f.hom.toLinearMap := (h _).2 ⟨a, rfl⟩
  have hbij : Function.Bijective (ι.hom.toLinearMap.codRestrict _ hmem) :=
    ⟨fun a b hab => hι (congrArg Subtype.val hab), fun ⟨x, hx⟩ => by
      obtain ⟨a, rfl⟩ := (h x).1 hx
      exact ⟨a, rfl⟩⟩
  let φ : A ⟶ Rep.rangeSubrep f := Rep.ofHom ⟨ι.hom.toLinearMap.codRestrict _ hmem,
    fun g => LinearMap.ext fun a => Subtype.ext (Rep.hom_comm_apply ι g a)⟩
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective _).2 hbij
  asIso φ

/-- **The image of an idempotent endomorphism through a functor**: for `P : X ⟶ X` with
`P ≫ P = P` and any functor `F`, `F(P X)` has the order of the image of `F(P)`: `P X` is a
retract of `X`, through which `P` factors. -/
-- blueprint: thm:coinduced-translations
theorem natCard_obj_rangeSubrep {G' : Type u} [Monoid G'] {X : Rep.{u} k G'}
    (P : X ⟶ X) (hP : P ≫ P = P) (F : Rep.{u} k G' ⥤ ModuleCat.{u} k) :
    Nat.card (F.obj (Rep.rangeSubrep P)) = Nat.card (LinearMap.range (F.map P).hom) := by
  set W := LinearMap.range P.hom.toLinearMap
  have hPP (x : X) : P.hom (P.hom x) = P.hom x := by
    have h := congrArg (fun f : X ⟶ X => f.hom x) hP
    exact h
  let ι := Rep.subtype X W (Rep.range_le_comap P)
  let π : X ⟶ Rep.subrepresentation X W (Rep.range_le_comap P) :=
    Rep.ofHom ⟨P.hom.toLinearMap.codRestrict W fun x => ⟨x, rfl⟩, fun g => LinearMap.ext fun x =>
      Subtype.ext (Rep.hom_comm_apply P g x)⟩
  have hπι : π ≫ ι = P :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl))
  have hιπ : ι ≫ π = 𝟙 _ := Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun w => Subtype.ext (by
      obtain ⟨_, y, rfl⟩ := w
      exact hPP y)))
  have hinj : Function.Injective (F.map ι).hom := by
    intro a b h
    have h' := congrArg (F.map π).hom h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp,
      hιπ, F.map_id] at h'
  have hFP : F.map P = F.map π ≫ F.map ι := by rw [← F.map_comp, hπι]
  have hrange : LinearMap.range (F.map P).hom = LinearMap.range (F.map ι).hom := by
    rw [hFP, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top]
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(F.map ι).hom y, ?_⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, hιπ, F.map_id]
    rfl
  rw [hrange]
  exact Nat.card_congr (LinearEquiv.ofInjective _ hinj).toEquiv

/-- **The averaging element of `ℤ[Q]`**: for a finite group `Q` of order prime to `p > 1`, there
is `m` with `m #Q ≡ 1 mod p` (`Nat.exists_mul_mod_eq_one_of_coprime`); `e₀ = ∑_σ m σ` satisfies
`σ e₀ = e₀` and `e₀² ≡ e₀ mod p`. -/
-- blueprint: thm:coinduced-translations
theorem _root_.MonoidAlgebra.exists_average {Q : Type*} [Group Q] [Fintype Q] {p : ℕ}
    (hp : 1 < p) (hQp : (Nat.card Q).Coprime p) :
    ∃ m : ℕ, m * Nat.card Q % p = 1 ∧
      (∀ σ : Q, MonoidAlgebra.single σ (1 : ℤ) * ∑ τ, MonoidAlgebra.single τ (m : ℤ) =
        ∑ τ, MonoidAlgebra.single τ (m : ℤ)) ∧
      ∃ c, (∑ τ, MonoidAlgebra.single τ (m : ℤ)) * (∑ τ, MonoidAlgebra.single τ (m : ℤ)) -
        ∑ τ, MonoidAlgebra.single τ (m : ℤ) = (p : MonoidAlgebra ℤ Q) * c := by
  set N := Nat.card Q
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hQp hp
  rw [mul_comm] at hm
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.1 ((Nat.mod_eq_of_lt hp).trans hm.symm : 1 ≡ m * N [MOD p])
  rw [Nat.cast_one] at ht
  set e₀ : MonoidAlgebra ℤ Q := ∑ σ, MonoidAlgebra.single σ (m : ℤ)
  have hσe₀ (σ : Q) : MonoidAlgebra.single σ (1 : ℤ) * e₀ = e₀ := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
    rw [MonoidAlgebra.single_mul_single, one_mul]
    rfl
  refine ⟨m, hm, hσe₀, t • e₀, ?_⟩
  have h1 : e₀ * e₀ = ((m * N : ℕ) : ℤ) • e₀ := by
    rw [Finset.sum_mul]
    have h2 (σ : Q) : MonoidAlgebra.single σ (m : ℤ) * e₀ = (m : ℤ) • e₀ := by
      have h3 : MonoidAlgebra.single σ (m : ℤ) = (m : ℤ) • MonoidAlgebra.single σ (1 : ℤ) := by
        rw [MonoidAlgebra.smul_single', mul_one]
      rw [h3, smul_mul_assoc, hσe₀]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card]
    rw [Nat.cast_mul, mul_comm, mul_smul, natCast_zsmul]
    rfl
  rw [h1]
  calc ((m * N : ℕ) : ℤ) • e₀ - e₀ = (((m * N : ℕ) : ℤ) - 1) • e₀ := by
        rw [sub_smul, one_smul]
    _ = ((p : ℤ) * t) • e₀ := by rw [ht]
    _ = (p : MonoidAlgebra ℤ Q) * (t • e₀) := by
        rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]

end ContinuousCohomology

/-! ### The image of a morphism, and the coinduction map -/

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)

/-- The corestriction of a morphism of representations to its image. -/
-- blueprint: thm:coinduced-translations
noncomputable def _root_.Rep.toRangeSubrep {G' : Type u} [Monoid G'] {A B : Rep.{u} k G'}
    (f : A ⟶ B) : A ⟶ Rep.rangeSubrep f :=
  Rep.ofHom ⟨f.hom.toLinearMap.rangeRestrict, fun g => LinearMap.ext fun x =>
    Subtype.ext (Rep.hom_comm_apply f g x)⟩

/-- `Rep.toRangeSubrep f` is `f`, into the image. -/
-- blueprint: thm:coinduced-translations
theorem _root_.Rep.coe_toRangeSubrep_hom_apply {G' : Type u} [Monoid G'] {A B : Rep.{u} k G'}
    (f : A ⟶ B) (x : A) : ((Rep.toRangeSubrep f).hom x : B) = f.hom x :=
  rfl

/-- `Rep.toRangeSubrep f` is onto. -/
-- blueprint: thm:coinduced-translations
theorem _root_.Rep.toRangeSubrep_surjective {G' : Type u} [Monoid G'] {A B : Rep.{u} k G'}
    (f : A ⟶ B) : Function.Surjective (Rep.toRangeSubrep f).hom := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, Subtype.ext (Rep.coe_toRangeSubrep_hom_apply f x)⟩

/-- Subrepresentations with equal carriers are equal. -/
-- blueprint: thm:coinduced-translations
theorem _root_.Rep.subrepresentation_congr {G' : Type u} [Monoid G'] (A : Rep.{u} k G')
    {W W' : Submodule k A} (h : W = W') (hW : ∀ g, W ≤ W.comap (A.ρ g))
    (hW' : ∀ g, W' ≤ W'.comap (A.ρ g)) :
    Rep.subrepresentation A W hW = Rep.subrepresentation A W' hW' := by
  subst h
  rfl

/-- The function `gH ↦ g l(g⁻¹ a)` on `G ⧸ H`, for `l : A → B` linear and `H` fixing `A` and
`B`. -/
-- blueprint: thm:coinduced-translations
noncomputable def coindQuotLiftFun (A B : Rep k G) (hA : ∀ h ∈ H, ∀ a : A, A.ρ h a = a)
    (hB : ∀ h ∈ H, ∀ b : B, B.ρ h b = b) (l : A →ₗ[k] B) (a : A) : G ⧸ H → B := fun x =>
  Quotient.liftOn' x (fun g => B.ρ g (l (A.ρ g⁻¹ a))) fun g g' hgg' => by
    have hh : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.1 hgg'
    have hρA (a b : G) (x : A) : A.ρ a (A.ρ b x) = A.ρ (a * b) x := by
      rw [map_mul, mul_apply_eq_comp]
    have hρB (a b : G) (x : B) : B.ρ a (B.ρ b x) = B.ρ (a * b) x := by
      rw [map_mul, mul_apply_eq_comp]
    calc B.ρ g (l (A.ρ g⁻¹ a))
        = B.ρ g (B.ρ (g⁻¹ * g') (l (A.ρ (g⁻¹ * g')⁻¹ (A.ρ g⁻¹ a)))) := by
          rw [hA _ (inv_mem hh), hB _ hh]
      _ = B.ρ g' (l (A.ρ g'⁻¹ a)) := by
          rw [hρB, hρA, ← mul_inv_rev, mul_inv_cancel_left]

/-- `coindQuotLiftFun H A B hA hB l a (gH) = g l(g⁻¹ a)`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotLiftFun_mk (A B : Rep k G) (hA : ∀ h ∈ H, ∀ a : A, A.ρ h a = a)
    (hB : ∀ h ∈ H, ∀ b : B, B.ρ h b = b) (l : A →ₗ[k] B) (a : A) (g : G) :
    coindQuotLiftFun H A B hA hB l a (QuotientGroup.mk g) = B.ρ g (l (A.ρ g⁻¹ a)) :=
  rfl

/-- **The coinduction map** `A → Coind_H^G B`, `a ↦ (gH ↦ g l(g⁻¹ a))`, attached to a linear
map `l : A → B`, for `H` fixing `A` and `B`: the adjoint transpose of `l` under restriction ⊣
coinduction, i.e. the unit `A → Coind_H^G (Res_H A)` followed by `Coind_H^G (l)`. -/
-- blueprint: thm:coinduced-translations
noncomputable def coindQuotLift (A B : Rep k G) (hA : ∀ h ∈ H, ∀ a : A, A.ρ h a = a)
    (hB : ∀ h ∈ H, ∀ b : B, B.ρ h b = b) (l : A →ₗ[k] B) : A ⟶ coindQuot H B :=
  Rep.ofHom ⟨{ toFun := coindQuotLiftFun H A B hA hB l
               map_add' := fun a a' => funext fun x => by
                 induction x using QuotientGroup.induction_on with | H g => ?_
                 rw [Pi.add_apply, coindQuotLiftFun_mk, coindQuotLiftFun_mk, coindQuotLiftFun_mk,
                   map_add, map_add, map_add]
               map_smul' := fun r a => funext fun x => by
                 induction x using QuotientGroup.induction_on with | H g => ?_
                 rw [coindQuotLiftFun_mk, map_smul, map_smul, map_smul, RingHom.id_apply,
                   Pi.smul_apply, coindQuotLiftFun_mk] },
    fun g => LinearMap.ext fun a => funext fun x => by
      induction x using QuotientGroup.induction_on with | H s => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        coindQuot_ρ_apply, MulAction.Quotient.smul_mk, smul_eq_mul, coindQuotLiftFun_mk,
        coindQuotLiftFun_mk, ← mul_apply_eq_comp (A.ρ s⁻¹), ← map_mul,
        ← mul_apply_eq_comp (B.ρ g), ← map_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv]⟩

/-- The coinduction map evaluates at the coset `gH` as `g l(g⁻¹ a)`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotLift_hom_apply_mk (A B : Rep k G) (hA : ∀ h ∈ H, ∀ a : A, A.ρ h a = a)
    (hB : ∀ h ∈ H, ∀ b : B, B.ρ h b = b) (l : A →ₗ[k] B) (a : A) (g : G) :
    (coindQuotLift H A B hA hB l).hom a (QuotientGroup.mk g) = B.ρ g (l (A.ρ g⁻¹ a)) :=
  rfl

/-- The coinduction map evaluates at the coset `H` as `l`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotLift_hom_apply_one (A B : Rep k G) (hA : ∀ h ∈ H, ∀ a : A, A.ρ h a = a)
    (hB : ∀ h ∈ H, ∀ b : B, B.ρ h b = b) (l : A →ₗ[k] B) (a : A) :
    (coindQuotLift H A B hA hB l).hom a (QuotientGroup.mk 1) = l a := by
  rw [coindQuotLift_hom_apply_mk, inv_one, map_one, one_apply_eq_self, map_one, one_apply_eq_self]

end ContinuousCohomology

/-! ### The endomorphisms of `Coind_H^G A` for `A` of prime order -/

namespace ContinuousCohomology

variable {G : Type} [Group G] (H : Subgroup G) [H.Normal]

/-- `T_{r σ} = r T_σ` on elements (`r ∈ ℤ`). -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateAlg_hom_single_apply (A : Rep ℤ G) (σ : G ⧸ H) (r : ℤ)
    (f : coindQuot H A) :
    (coindQuotTranslateAlg H A (MonoidAlgebra.single σ r)).hom f =
      r • (coindQuotTranslate H A σ).hom f := by
  have hadd (a b : MonoidAlgebra ℤ (G ⧸ H)) : (coindQuotTranslateAlg H A (a + b)).hom f =
      (coindQuotTranslateAlg H A a).hom f + (coindQuotTranslateAlg H A b).hom f := by
    rw [coindQuotTranslateAlg_add]
    rfl
  induction r using Int.induction_on with
  | zero =>
    rw [MonoidAlgebra.single_zero, coindQuotTranslateAlg_zero, zero_smul]
    rfl
  | succ r ih =>
    rw [MonoidAlgebra.single_add, hadd, ih, coindQuotTranslateAlg_single_one, add_smul, one_smul]
  | pred r ih =>
    have e1 : MonoidAlgebra.single σ (-(r : ℤ) - 1) + MonoidAlgebra.single σ 1 =
        MonoidAlgebra.single σ (-(r : ℤ)) := by
      rw [← MonoidAlgebra.single_add, sub_add_cancel]
    have h1 := hadd (MonoidAlgebra.single σ (-(r : ℤ) - 1)) (MonoidAlgebra.single σ 1)
    rw [e1, ih, coindQuotTranslateAlg_single_one] at h1
    rw [sub_smul, one_smul, h1, add_sub_cancel_right]

open Classical in
/-- **The action of `ℤ[G ⧸ H]` on `δ = Pi.single 1 ζ`**: `(T_c δ)(y) = c(y⁻¹) ζ`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuotTranslateAlg_hom_single_one_apply (A : Rep ℤ G) (ζ : A)
    (c : MonoidAlgebra ℤ (G ⧸ H)) (y : G ⧸ H) :
    (coindQuotTranslateAlg H A c).hom (Pi.single (1 : G ⧸ H) ζ) y = c.coeff y⁻¹ • ζ := by
  induction c using MonoidAlgebra.induction_linear with
  | zero =>
    rw [coindQuotTranslateAlg_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_smul]
    rfl
  | add a b ha hb =>
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_zsmul, ← ha, ← hb,
      coindQuotTranslateAlg_add]
    rfl
  | single x r =>
    rw [coindQuotTranslateAlg_hom_single_apply, Pi.smul_apply, coindQuotTranslate_hom_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Pi.single_apply]
    by_cases h : x = y⁻¹
    · rw [ite_eq_left h, ite_eq_left (by rw [h, mul_inv_cancel])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (eq_inv_of_mul_eq_one_right h'))]
      exact (zsmul_zero (α := A) r).trans (zero_zsmul ζ).symm

open Classical in
/-- `g δ = Pi.single gH (g ζ)` for `δ = Pi.single 1 ζ`. -/
-- blueprint: thm:coinduced-translations
theorem coindQuot_ρ_single_one (A : Rep ℤ G) (ζ : A) (g : G) :
    (coindQuot H A).ρ g (Pi.single (1 : G ⧸ H) ζ) =
      Pi.single (QuotientGroup.mk g : G ⧸ H) (A.ρ g ζ) := by
  funext x
  rw [coindQuot_ρ_apply, Pi.single_apply, Pi.single_apply]
  have hx : g⁻¹ • x = 1 ↔ x = QuotientGroup.mk g := by
    rw [inv_smul_eq_iff, ← QuotientGroup.mk_one, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  by_cases h : x = QuotientGroup.mk g
  · rw [ite_eq_left (hx.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hx.1 h')), ite_eq_right h, map_zero]

/-- **The endomorphisms of `Coind_H^G A`, `A` of prime order, are translations**: every
endomorphism `P` of the representation is `T_e` for some `e ∈ ℤ[G ⧸ H]`. With `ζ ≠ 0`, `T_e` and
`P` are equivariant and agree on `δ = Pi.single 1 ζ` for `e(y⁻¹) ζ = (P δ)(y)`
(`ContinuousCohomology.coindQuotTranslateAlg_hom_single_one_apply`), and the translates
`g δ = Pi.single gH (g ζ)` generate (`ContinuousCohomology.coindQuot_ρ_single_one`; `g ζ ≠ 0`
generates `A`). -/
-- blueprint: thm:coinduced-translations
theorem exists_coindQuotTranslateAlg_eq [Finite (G ⧸ H)] (A : Rep ℤ G) {p : ℕ}
    [hp : Fact p.Prime] (hA : Nat.card A = p) (P : coindQuot H A ⟶ coindQuot H A) :
    ∃ e : MonoidAlgebra ℤ (G ⧸ H), coindQuotTranslateAlg H A e = P := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact hp.out.ne_zero)
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by rw [hA]; exact hp.out.one_lt)
  obtain ⟨ζ, hζ⟩ := exists_ne (0 : A)
  have hgen {z : A} (hz : z ≠ 0) (a : A) : ∃ n : ℤ, n • z = a :=
    AddSubgroup.mem_zmultiples_iff.1 (mem_zmultiples_of_prime_card hA hz)
  set δ : coindQuot H A := Pi.single (1 : G ⧸ H) ζ
  choose b hb using fun x => hgen hζ (P.hom δ x)
  set e : MonoidAlgebra ℤ (G ⧸ H) :=
    MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun x => b x⁻¹)
  refine ⟨e, ?_⟩
  have hδ : (coindQuotTranslateAlg H A e).hom δ = P.hom δ := funext fun y => by
    rw [coindQuotTranslateAlg_hom_single_one_apply, ← hb y]
    simp [e]
  -- every `f` is a combination of the translates of `δ`
  have hdec (f : coindQuot H A) (x : G ⧸ H) : ∃ n : ℤ,
      (Pi.single x (f x) : coindQuot H A) = n • (coindQuot H A).ρ x.out δ := by
    have hgζ : A.ρ x.out ζ ≠ 0 := fun h => hζ ((Representation.apply_bijective A.ρ _).injective
      (by rw [h, map_zero]))
    obtain ⟨n, hn⟩ := hgen hgζ (f x)
    refine ⟨n, ?_⟩
    rw [coindQuot_ρ_single_one, QuotientGroup.out_eq', ← hn]
    exact map_zsmul (AddMonoidHom.single (fun _ : G ⧸ H => A) x) n _
  refine Rep.hom_ext (DFunLike.ext _ _ fun f => ?_)
  choose n hn using hdec f
  have hf : f = ∑ x, n x • (coindQuot H A).ρ x.out δ := by
    conv_lhs => rw [← Finset.univ_sum_single f]
    exact Finset.sum_congr rfl fun x _ => hn x
  rw [hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul, map_zsmul, Rep.hom_comm_apply, Rep.hom_comm_apply, hδ]

/-- **The idempotent endomorphisms of `Coind_H^G A`, `A` of prime order `p`, are the translations
by the idempotents modulo `p`**: if `P = T_e`
(`ContinuousCohomology.exists_coindQuotTranslateAlg_eq`) is idempotent, then `T_{e² - e} = 0`,
so `p` divides every coefficient of `e² - e` (`(T_c δ)(y) = c(y⁻¹) ζ`, `ζ` of order `p`). -/
-- blueprint: thm:coinduced-translations
theorem exists_coindQuotTranslateAlg_eq_of_comp_self [Finite (G ⧸ H)] (A : Rep ℤ G) {p : ℕ}
    [hp : Fact p.Prime] (hA : Nat.card A = p) (P : coindQuot H A ⟶ coindQuot H A)
    (hP : P ≫ P = P) :
    ∃ e : MonoidAlgebra ℤ (G ⧸ H), coindQuotTranslateAlg H A e = P ∧
      ∃ c, e * e - e = (p : MonoidAlgebra ℤ (G ⧸ H)) * c := by
  classical
  obtain ⟨e, rfl⟩ := exists_coindQuotTranslateAlg_eq H A hA P
  refine ⟨e, rfl, ?_⟩
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact hp.out.ne_zero)
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by rw [hA]; exact hp.out.one_lt)
  obtain ⟨ζ, hζ⟩ := exists_ne (0 : A)
  have hord : addOrderOf ζ = p := addOrderOf_eq_prime (by rw [← hA]; exact card_nsmul_eq_zero') hζ
  -- `T_{e e - e} = 0`
  have hT (f : coindQuot H A) : (coindQuotTranslateAlg H A (e * e - e)).hom f = 0 := by
    have h := congrArg (fun φ : coindQuot H A ⟶ coindQuot H A => φ.hom f) hP
    have hmul : coindQuotTranslateAlg H A (e * e) =
        coindQuotTranslateAlg H A e ≫ coindQuotTranslateAlg H A e :=
      Rep.hom_ext (DFunLike.ext _ _ fun f => by
        rw [coindQuotTranslateAlg_hom_apply, map_mul, Rep.comp_apply,
          coindQuotTranslateAlg_hom_apply, coindQuotTranslateAlg_hom_apply]
        rfl)
    have hsub : coindQuotTranslateAlg H A (e * e - e) =
        coindQuotTranslateAlg H A (e * e) - coindQuotTranslateAlg H A e := by
      rw [eq_sub_iff_add_eq, ← coindQuotTranslateAlg_add, sub_add_cancel]
    rw [hsub, hmul, Rep.sub_hom]
    exact sub_eq_zero.2 h
  have hdvd (z : G ⧸ H) : (p : ℤ) ∣ (e * e - e).coeff z := by
    have h := coindQuotTranslateAlg_hom_single_one_apply H A ζ (e * e - e) z⁻¹
    rw [hT, inv_inv] at h
    rw [← hord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h.symm
  choose t ht using hdvd
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm t), ?_⟩
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun z => ?_)
  rw [MonoidAlgebra.coeff_natCast_mul, ht z]
  simp

/-- **The translations of `Coind_H^G A` form the left regular representation**, through
`f ↦ (x ↦ f x⁻¹)`: `#e(Coind_H^G A) = #e(A[G ⧸ H])`. -/
-- blueprint: thm:coinduced-translations
theorem natCardRange_coindQuotTranslateRep (A : Rep ℤ G) (e : MonoidAlgebra ℤ (G ⧸ H)) :
    Representation.natCardRange (coindQuotTranslateRep H A) e =
      Representation.natCardRange (Representation.funLeft ℤ (G ⧸ H) A) e := by
  refine Representation.natCardRange_congr_addEquiv
    (σ' := Representation.funLeft ℤ (G ⧸ H) A)
    { toFun := fun f x => f x⁻¹
      invFun := fun f x => f x⁻¹
      left_inv := fun f => funext fun x => by simp
      right_inv := fun f => funext fun x => by simp
      map_add' := fun _ _ => rfl } (fun σ f => funext fun x => ?_) e
  rw [Representation.funLeft_apply]
  have h : coindQuotTranslateRep H A σ f x⁻¹ = f (σ⁻¹ * x)⁻¹ := by
    rw [coindQuotTranslateRep_apply, coindQuotTranslate_hom_apply, mul_inv_rev, inv_inv]
  exact h

/-- The order of the image of `coindQuotTranslateAlg H A e` is `#e(Coind_H^G A)`. -/
-- blueprint: thm:coinduced-translations
theorem natCard_rangeSubrep_coindQuotTranslateAlg {k : Type} [CommRing k] (A : Rep k G)
    (e : MonoidAlgebra k (G ⧸ H)) :
    Nat.card (Rep.rangeSubrep (coindQuotTranslateAlg H A e)) =
      Representation.natCardRange (coindQuotTranslateRep H A) e := by
  rw [Representation.natCardRange]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_)
  rw [LinearMap.mem_range, LinearMap.mem_range]
  refine exists_congr fun g => ?_
  rw [Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslateAlg_hom_apply]

end ContinuousCohomology
