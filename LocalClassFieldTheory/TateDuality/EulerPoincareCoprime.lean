/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.EulerPoincare
public import LocalClassFieldTheory.UnitsCohomology.PowerQuotient
public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyBiproductZero

/-!
# The local Euler–Poincaré characteristic in the coprime case

For `K` a nonarchimedean local field with residue characteristic `p` (nonzero in `K`) and
`U ⊴ G_K` open of index prime to `p` and fixing the `p`-th roots of unity, every finite
`G_K`-module `A` killed by `p` and fixed by `U` satisfies `χ(G_K, A) = ‖#A‖_K`.

## Main statements

* `ContinuousCohomology.coindQuotTranslateRep`, `ContinuousCohomology.coindQuotTranslateAlg`: the
  right translations of a coinduced module, as a representation of `G ⧸ H`, and the action of
  `k[G ⧸ H]`.
* `LocalField.tateEulerChar_range_coindQuotTranslateAlg`: for `e ∈ ℤ[G_K ⧸ U]` with
  `e² ≡ e mod p`, the image `S` of `e` acting on `V = Coind_U^{G_K} μ_p` satisfies
  `χ(G_K, S) = ‖#S‖_K`.
* `LocalField.localEulerPoincare_of_coprime_of_fixing`: the coprime case of the formula, for `U`
  fixing `μ_p`.

## Implementation notes

Let `L` be the fixed field of `U`, `G = G_K ⧸ U ≅ Gal(L/K)`. The cohomology of `V` is computed by
the coinduced Kummer sequence `0 → V → W → W → 0`, `W = Coind_U^{G_K} C_K`: `H⁰(W) = Lˣ`,
`H⁰(V) = Lˣ[p]`, `H¹(V) = Lˣ / Lˣᵖ` and `H²(V) = ℤ / p` (with trivial action), compatibly with
the translations, so for `S = eV` (an idempotent image), `#Hⁱ(S) = #e(Hⁱ(V))`
(`Representation.natCardRange`). The Galois structure of `Lˣ / Lˣᵖ`
(`LocalField.natCardRange_units_quotient_eq`) then gives `χ(S) = ‖#S‖_K`. Every module of the
statement is built from such `S` (Maschke's theorem: a submodule of `V` is an idempotent image),
by induction on its order.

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

universe u

namespace ContinuousCohomology

/-- The forgetful functor from topological `ℤ`-modules is additive. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
instance forgetTopModuleCat_additive : (forgetTopModuleCat ℤ).Additive :=
  ⟨rfl⟩

/-- Continuous cohomology `Hⁱ(G, -)` (with the topology forgotten) is an additive functor. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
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
-- blueprint: thm:local-euler-poincare-wild-coprime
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
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslateRep_apply (A : Rep.{u} k G) (σ : G ⧸ H) (f : coindQuot H A) :
    coindQuotTranslateRep H A σ f = (coindQuotTranslate H A σ).hom f :=
  rfl

/-- The action of `e ∈ k[G ⧸ H]` on `coindQuot H A` by translations, a morphism of
representations (each `T_σ` is). -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def coindQuotTranslateAlg (A : Rep.{u} k G) (e : MonoidAlgebra k (G ⧸ H)) :
    coindQuot H A ⟶ coindQuot H A :=
  Rep.ofHom ⟨(coindQuotTranslateRep H A).asAlgebraHom e, fun g => LinearMap.ext fun f =>
    Representation.asAlgebraHom_apply_comm (ρ := coindQuotTranslateRep H A)
      (σ := coindQuotTranslateRep H A) ((coindQuot H A).ρ g)
      (fun σ v => (Rep.hom_comm_apply (coindQuotTranslate H A σ) g v).symm) e f |>.symm⟩

/-- `coindQuotTranslateAlg H A e` acts as `e` through `coindQuotTranslateRep`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslateAlg_hom_apply (A : Rep.{u} k G) (e : MonoidAlgebra k (G ⧸ H))
    (f : coindQuot H A) :
    (coindQuotTranslateAlg H A e).hom f = (coindQuotTranslateRep H A).asAlgebraHom e f :=
  rfl

/-- `T_1 = 1`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslate_one (A : Rep.{u} k G) : coindQuotTranslate H A 1 = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => funext fun x => by
    rw [Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslate_hom_apply, mul_one]
    rfl))

/-- `T_{στ} = T_σ ∘ T_τ`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslate_mul (A : Rep.{u} k G) (σ τ : G ⧸ H) :
    coindQuotTranslate H A (σ * τ) = coindQuotTranslate H A τ ≫ coindQuotTranslate H A σ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => funext fun x => by
    rw [Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslate_hom_apply,
      ← mul_assoc]
    rfl))

/-- `T_0 = 0`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslateAlg_zero (A : Rep.{u} k G) : coindQuotTranslateAlg H A 0 = 0 :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
    rw [Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslateAlg_hom_apply,
      map_zero]
    rfl))

/-- `T_{a + b} = T_a + T_b`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslateAlg_add (A : Rep.{u} k G) (a b : MonoidAlgebra k (G ⧸ H)) :
    coindQuotTranslateAlg H A (a + b) = coindQuotTranslateAlg H A a + coindQuotTranslateAlg H A b :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
    rw [Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslateAlg_hom_apply,
      map_add]
    rfl))

/-- `T_{r σ} = r T_σ`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslateAlg_single (A : Rep.{u} k G) (σ : G ⧸ H) (r : k) :
    coindQuotTranslateAlg H A (MonoidAlgebra.single σ r) = r • coindQuotTranslate H A σ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
    rw [Representation.IntertwiningMap.toLinearMap_apply, coindQuotTranslateAlg_hom_apply,
      Representation.asAlgebraHom_single]
    rfl))

/-- `T_{1 σ} = T_σ`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslateAlg_single_one (A : Rep.{u} k G) (σ : G ⧸ H) :
    coindQuotTranslateAlg H A (MonoidAlgebra.single σ 1) = coindQuotTranslate H A σ := by
  rw [coindQuotTranslateAlg_single, one_smul]

/-- `T_e` is idempotent when `e` acts idempotently. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslateAlg_comp_self (A : Rep.{u} k G) (e : MonoidAlgebra k (G ⧸ H))
    (h : ∀ f, (coindQuotTranslateRep H A).asAlgebraHom e
      ((coindQuotTranslateRep H A).asAlgebraHom e f) =
        (coindQuotTranslateRep H A).asAlgebraHom e f) :
    coindQuotTranslateAlg H A e ≫ coindQuotTranslateAlg H A e = coindQuotTranslateAlg H A e :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => h f))

/-- **The averaging element acts by summation**: `T_{∑ r σ} f` is the constant function
`r ∑_y f(y)`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslateAlg_sum_single_apply [Fintype (G ⧸ H)] (A : Rep.{u} k G) (r : k)
    (f : coindQuot H A) (x : G ⧸ H) :
    (coindQuotTranslateAlg H A (∑ σ, MonoidAlgebra.single σ r)).hom f x = r • ∑ y, f y := by
  rw [coindQuotTranslateAlg_hom_apply, map_sum, LinearMap.sum_apply, Finset.sum_apply,
    Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun σ => ?_
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, coindQuotTranslateRep_apply]
  rfl

/-- The translations of `coindQuot H A` induce a representation of `G ⧸ H` on `F(coindQuot H A)`
for every functor `F`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def coindQuotTranslateMapRep (F : Rep.{u} k G ⥤ ModuleCat.{u} k) (A : Rep.{u} k G) :
    Representation k (G ⧸ H) (F.obj (coindQuot H A)) where
  toFun σ := (F.map (coindQuotTranslate H A σ)).hom
  map_one' := by
    rw [coindQuotTranslate_one, F.map_id]
    rfl
  map_mul' σ τ := by
    rw [coindQuotTranslate_mul, F.map_comp]
    rfl

end Translate

/-- **The action of `e` on `F(coindQuot H A)`**: for an additive functor `F`,
`F(coindQuotTranslateAlg H A e)` is the action of `e` through
`ContinuousCohomology.coindQuotTranslateMapRep`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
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
    rw [coindQuotTranslateAlg_single_one]
    rfl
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
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindQuotTranslate_naturality {A B : Rep.{u} k G} (f : A ⟶ B) (σ : G ⧸ H) :
    (coindQuotFunctor H).map f ≫ coindQuotTranslate H B σ =
      coindQuotTranslate H A σ ≫ (coindQuotFunctor H).map f :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => funext fun _ => rfl))

/-- The image of a morphism of representations, as a representation. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable abbrev _root_.Rep.rangeSubrep {G' : Type u} [Monoid G'] {A B : Rep.{u} k G'}
    (f : A ⟶ B) : Rep.{u} k G' :=
  Rep.subrepresentation B (LinearMap.range f.hom.toLinearMap) (Rep.range_le_comap f)

/-- The image of a morphism into a finite representation is finite. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem _root_.Rep.finite_rangeSubrep {G' : Type u} [Monoid G'] {A B : Rep.{u} k G'} [Finite B]
    (f : A ⟶ B) : Finite (Rep.rangeSubrep f) :=
  Subtype.finite

/-- An element of the image of a morphism, as an element of the target. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem _root_.Rep.rangeSubrep_coe_mem {G' : Type u} [Monoid G'] {A B : Rep.{u} k G'}
    (f : A ⟶ B) (x : Rep.rangeSubrep f) : ∃ a, f.hom a = (x : B) :=
  x.property

/-- **An image as a representation, through an injective model**: if `ι : A ⟶ X` is injective
with the image of `f : B ⟶ X`, then `A ≅ Rep.rangeSubrep f`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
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
-- blueprint: thm:local-euler-poincare-wild-coprime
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

/-- **The averaging element of `ℤ[Q]`**: for a finite group `Q` of order prime to `p`, there is
`m` with `m #Q ≡ 1 mod p`; `e₀ = ∑_σ m σ` satisfies `σ e₀ = e₀` and `e₀² ≡ e₀ mod p`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem _root_.MonoidAlgebra.exists_average {Q : Type*} [Group Q] [Fintype Q] {p : ℕ} [NeZero p]
    (hQp : (Nat.card Q).Coprime p) :
    ∃ m : ℕ, ((m * Nat.card Q : ℕ) : ZMod p) = 1 ∧
      (∀ σ : Q, MonoidAlgebra.single σ (1 : ℤ) * ∑ τ, MonoidAlgebra.single τ (m : ℤ) =
        ∑ τ, MonoidAlgebra.single τ (m : ℤ)) ∧
      ∃ c, (∑ τ, MonoidAlgebra.single τ (m : ℤ)) * (∑ τ, MonoidAlgebra.single τ (m : ℤ)) -
        ∑ τ, MonoidAlgebra.single τ (m : ℤ) = (p : MonoidAlgebra ℤ Q) * c := by
  set N := Nat.card Q
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m * N : ℕ) : ZMod p) = 1 := by
    refine ⟨((ZMod.unitOfCoprime N hQp)⁻¹ : (ZMod p)ˣ).val.val, ?_⟩
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
    exact (ZMod.unitOfCoprime N hQp).mul_inv
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ (m * N : ℕ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hm, Int.cast_one,
      sub_self]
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
    exact congrArg (fun z => ((Additive.toMul z : (SeparableClosure K)ˣ) : SeparableClosure K)) h
  · refine Additive.toMul.injective (Units.ext ?_)
    exact e.apply_symm_apply _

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

/-- The coinduced Kummer sequence `0 → Coind_U μ_p → Coind_U C_K → Coind_U C_K → 0`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable abbrev coindKummerSequence : ShortComplex (Rep ℤ G_K) :=
  (kummerSequence K p).map (coindQuotFunctor U)

/-- The coinduced Kummer sequence is short exact. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem coindKummerSequence_shortExact : (coindKummerSequence K p U).ShortExact :=
  coindQuotFunctor_map_shortExact U (kummerSequence_shortExact K p)

/-- The right translation by `σ ∈ G_K ⧸ U`, an endomorphism of the coinduced Kummer sequence. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
noncomputable def coindKummerTranslate [U.Normal] (σ : G_K ⧸ U) :
    coindKummerSequence K p U ⟶ coindKummerSequence K p U where
  τ₁ := coindQuotTranslate U _ σ
  τ₂ := coindQuotTranslate U _ σ
  τ₃ := coindQuotTranslate U _ σ
  comm₁₂ := (coindQuotTranslate_naturality U _ σ).symm
  comm₂₃ := (coindQuotTranslate_naturality U _ σ).symm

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
  rw [natCard_obj_rangeSubrep _ hP, map_coindQuotTranslateAlg]
  rfl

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
  set S := coindKummerSequence K p U
  have hS := coindKummerSequence_shortExact K p U
  have hd : IsDiscrete S.X₂ := isDiscrete_coindQuot U hU (isDiscrete_unitsRep K)
  set F := forgottenContCohomologyFunctor (k := ℤ) (H := G_K) 0
  -- `F S.f` is injective: `H⁰` is the left exact functor of invariants
  have hinj : Function.Injective (F.map S.f).hom := by
    have := hS.mono_f
    have : Mono (F.map S.f ≫ forgottenContCohomologyZeroIso.hom.app S.X₂) := by
      rw [forgottenContCohomologyZeroIso.hom.naturality S.f]
      infer_instance
    exact (ModuleCat.mono_iff_injective _).1
      (mono_of_mono _ (forgottenContCohomologyZeroIso.hom.app S.X₂))
  -- `F S.g` is multiplication by `p`
  have hg (x : F.obj S.X₂) : (F.map S.g).hom x = p • x := by
    have h1 : S.g = p • 𝟙 _ := by
      rw [show S.g = (coindQuotFunctor U).map (p • 𝟙 (unitsRep K)) from rfl,
        Functor.map_nsmul, CategoryTheory.Functor.map_id]
      rfl
    rw [h1, Functor.map_nsmul, CategoryTheory.Functor.map_id, ModuleCat.hom_nsmul,
      ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
  have hex := (mapShortComplex₂_exact hS hd 0).moduleCat_range_eq_ker
  symm
  refine natCardRange_subquotient_bot_eq_of_injective _ (F.map S.f).hom (fun σ z => ?_) hinj
    (fun x => ?_) e
  · have h := congrArg (fun φ => (F.map φ).hom z) (coindKummerTranslate K p U σ).comm₁₂
    simp only [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  · have hex' : LinearMap.range (F.map S.f).hom = LinearMap.ker (F.map S.g).hom := hex
    have key : p • x = 0 ↔ ∃ z, (F.map S.f).hom z = x := by
      rw [← hg, ← LinearMap.mem_ker, ← hex', LinearMap.mem_range]
    exact (mem_comapNsmul.trans (Submodule.mem_bot ℤ)).trans key

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [NeZero (p : K)] in
/-- `Hⁱ(Coind_U C_K) → Hⁱ(Coind_U C_K)` in the coinduced Kummer sequence is multiplication by
`p`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem forgottenContCohomology_map_coindKummerSequence_g (i : ℕ)
    (x : (forgottenContCohomologyFunctor i).obj (coindKummerSequence K p U).X₂) :
    ((forgottenContCohomologyFunctor i).map (coindKummerSequence K p U).g).hom x = p • x := by
  have h1 : (coindKummerSequence K p U).g = p • 𝟙 _ := by
    rw [show (coindKummerSequence K p U).g = (coindQuotFunctor U).map (p • 𝟙 (unitsRep K))
      from rfl, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  rw [h1, Functor.map_nsmul, CategoryTheory.Functor.map_id, ModuleCat.hom_nsmul,
    ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]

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
  set S := coindKummerSequence K p U
  have hS := coindKummerSequence_shortExact K p U
  have hd : IsDiscrete S.X₂ := isDiscrete_coindQuot U hU (isDiscrete_unitsRep K)
  set δ₀ := δ hS hd 0 1 rfl
  have hepi : Function.Surjective δ₀.hom := (ModuleCat.epi_iff_surjective _).1
    (epi_δ_of_isZero hS hd 0 (isZero_forgottenContCohomology_one_coindQuot_unitsRep K U hU))
  have hex : LinearMap.range ((forgottenContCohomologyFunctor 0).map S.g).hom =
      LinearMap.ker δ₀.hom :=
    (mapShortComplex₃_exact hS hd (i := 0) (j := 1) rfl).moduleCat_range_eq_ker
  symm
  refine natCardRange_subquotient_eq_of_surjective _ _
    (δ₀.hom ∘ₗ (⊤ : Subrepresentation (coindQuotTranslateMapRep U
      (forgottenContCohomologyFunctor 0) (unitsRep K))).toSubmodule.subtype)
    (fun σ x => ?_) (fun y => ?_) (fun x => ?_) e
  · have h := congrArg (fun φ => φ.hom x.val)
      (δ_naturality hS hS hd hd (coindKummerTranslate K p U σ) 0 1 rfl)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.symm
  · obtain ⟨x, hx⟩ := hepi y
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩
  · have key : δ₀.hom x.val = 0 ↔
        ∃ y : (forgottenContCohomologyFunctor 0).obj S.X₂, p • y = x.val := by
      rw [← LinearMap.mem_ker, ← hex, LinearMap.mem_range]
      exact exists_congr fun y => by
        rw [show ((forgottenContCohomologyFunctor 0).map S.g).hom y = p • y from
          forgottenContCohomology_map_coindKummerSequence_g K p U 0 y]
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
  obtain ⟨m, hm, hσe₀, he₀⟩ := MonoidAlgebra.exists_average (p := p) hUp
  set e₀ : MonoidAlgebra ℤ (G_K ⧸ U) := ∑ σ, MonoidAlgebra.single σ (m : ℤ)
  -- `T_{e₀}` is the projection onto the constants `≅ μ_p`
  have hT (f : coindQuot U (rootsOfUnityRep K p)) (x : G_K ⧸ U) :
      (coindQuotTranslateAlg U (rootsOfUnityRep K p) e₀).hom f x = m • ∑ y, f y := by
    rw [coindQuotTranslateAlg_sum_single_apply]
    exact Nat.cast_smul_eq_nsmul ℤ m _
  have hc (a : rootsOfUnityRep K p) (x : G_K ⧸ U) :
      (coindQuotConst U (rootsOfUnityRep K p)).hom a x = a := rfl
  have hmN : m • (Nat.card (G_K ⧸ U) • ∑ _y : G_K ⧸ U, (0 : rootsOfUnityRep K p)) = 0 := by
    simp
  let iso := rangeSubrepIsoOfInjective (coindQuotTranslateAlg U (rootsOfUnityRep K p) e₀)
    (coindQuotConst U (rootsOfUnityRep K p)) (coindQuotConst_injective U _) fun x => by
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨m • ∑ y, f y, funext fun x => (hT f x).symm⟩
      · rintro ⟨a, rfl⟩
        refine ⟨(coindQuotConst U _).hom a, funext fun x => ?_⟩
        rw [hT]
        simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, smul_smul]
        have hpa : p • a = 0 := nsmul_rootsOfUnityRep_eq_zero K p a
        obtain ⟨t', ht'⟩ : ∃ t' : ℕ, m * Nat.card (G_K ⧸ U) = p * t' + 1 := by
          have h3 : (m * Nat.card (G_K ⧸ U) : ℕ) % p = 1 := by
            rw [← ZMod.val_natCast, hm, ZMod.val_one]
          exact ⟨(m * Nat.card (G_K ⧸ U)) / p, by rw [← h3, Nat.div_add_mod]⟩
        rw [ht', mul_comm p t', add_smul, one_smul, mul_smul, hpa, smul_zero, zero_add]
  have h₀ : natCardRange ρ e₀ = p := by
    rw [← natCard_forgottenContCohomology_range_coindQuotTranslateAlg K p U he₀ 2,
      ← Nat.card_congr ((forgottenContCohomologyFunctor 2).mapIso iso).toLinearEquiv.toEquiv,
      ← natCard_tateProfinite_eq_natCard_forgottenContCohomology K _
        (isDiscrete_rootsOfUnityRep K p) 2, Nat.cast_ofNat,
      Nat.card_congr (h2CohMuIso K p).toEquiv, ClassFieldTheory.cyclicTarget,
      Nat.card_zmultiples, ClassFieldTheory.addOrderOf_cyclicGen hp.out.ne_zero]
  -- `e₀` acts surjectively on `H²(V)`
  have hbij := (Subtype.val_injective (p := fun x => x ∈ LinearMap.range
    (ρ.asAlgebraHom e₀))).bijective_of_nat_card_le (by rw [hcard]; exact h₀.ge)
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
  (MulEquiv.refl _ : Gal(fixedField U/K) ≃* Gal(IntermediateType (fixedField U)/K)).toMonoidHom.comp
    (InfiniteGalois.normalAutEquivQuotient (⟨U, hU⟩ : ClosedSubgroup G_K)).toMonoidHom

omit [NeZero (p : K)] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- `LocalField.quotientGalHom` is bijective. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem quotientGalHom_bijective [U.Normal] (hU : IsClosed (U : Set G_K)) :
    Function.Bijective (quotientGalHom K U hU) :=
  (InfiniteGalois.normalAutEquivQuotient (⟨U, hU⟩ : ClosedSubgroup G_K)).bijective

omit [NeZero (p : K)] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- On the fixed field, `quotientGalHom` acts as any lift to `G_K`. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem algebraMap_quotientGalHom_apply [U.Normal] (hU : IsClosed (U : Set G_K)) (s : G_K)
    (v : IntermediateType (fixedField U)) :
    algebraMap (IntermediateType (fixedField U)) (SeparableClosure K)
      (quotientGalHom K U hU (QuotientGroup.mk s) v) =
        s (algebraMap (IntermediateType (fixedField U)) (SeparableClosure K) v) := by
  have h := InfiniteGalois.normalAutEquivQuotient_apply (⟨U, hU⟩ : ClosedSubgroup G_K) s
  have h2 := AlgEquiv.restrictNormal_commutes s (fixedField U) v
  have h3 : (quotientGalHom K U hU (QuotientGroup.mk s)) v =
      (AlgEquiv.restrictNormalHom (fixedField U) s) v :=
    congrArg (fun τ : Gal(fixedField U/K) => τ v) h
  rw [h3]
  exact h2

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
      (AddEquiv.refl (Additive (fixedField U)ˣ) :
        Additive (fixedField U)ˣ ≃+ Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U))))

omit [NeZero (p : K)] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The value of `LocalField.coindQuotUnitsZeroEquiv`: the value at the coset `U` of the invariant
function. -/
-- blueprint: thm:local-euler-poincare-wild-coprime
theorem algebraMap_coindQuotUnitsZeroEquiv
    (x : (forgottenContCohomologyFunctor 0).obj (coindQuot U (unitsRep K))) :
    algebraMap (IntermediateType (fixedField U)) (SeparableClosure K)
      ((@Additive.toMul (IntermediateType (fixedField U))ˣ) (coindQuotUnitsZeroEquiv K U x)) =
      ((Additive.toMul ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x
        |>.val (QuotientGroup.mk 1)) : (SeparableClosure K)ˣ) : SeparableClosure K) := by
  have h1 := congrArg (fun z => ((Additive.toMul z.val : (SeparableClosure K)ˣ) :
    SeparableClosure K)) ((unitsRepInvariantsEquivFixedField K U).symm_apply_apply
      (coindQuotInvariantsEquiv U (unitsRep K)
        ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x)))
  exact h1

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
  set y := (coindQuotTranslateMapRep U (forgottenContCohomologyFunctor 0) (unitsRep K)
    (QuotientGroup.mk s)) x
  set f := ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x).val
  -- `(T_σ f)(U) = f(sU) = s • f(U)`
  have hnat := congrArg (fun φ => (φ.hom x).val (QuotientGroup.mk 1))
    (forgottenContCohomologyZeroIso.hom.naturality (coindQuotTranslate U (unitsRep K)
      (QuotientGroup.mk s)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  have hinv := congrFun (((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x).property s)
    (QuotientGroup.mk s)
  rw [coindQuot_ρ_apply, inv_smul_mk] at hinv
  have h1 : (((Rep.invariantsFunctor ℤ G_K).map (coindQuotTranslate U (unitsRep K)
      (QuotientGroup.mk s))).hom ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom x)).val
        (QuotientGroup.mk 1) = f (QuotientGroup.mk s) := by
    rw [Rep.invariantsFunctor_map_hom]
    exact congrArg f (one_mul _)
  have hy : ((forgottenContCohomologyZeroIso.hom.app (coindQuot U (unitsRep K))).hom y).val (QuotientGroup.mk 1) =
      (unitsRep K).ρ s (f (QuotientGroup.mk 1)) := hnat.trans (h1.trans hinv.symm)
  -- the values in `Kˢᵉᵖ`
  have hval : algebraMap (IntermediateType (fixedField U)) (SeparableClosure K)
      ((@Additive.toMul (IntermediateType (fixedField U))ˣ) (coindQuotUnitsZeroEquiv K U y)) =
      algebraMap (IntermediateType (fixedField U)) (SeparableClosure K) ((@Additive.toMul (IntermediateType (fixedField U))ˣ)
        ((Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U))).ρ (quotientGalHom K U hU (QuotientGroup.mk s))
          (coindQuotUnitsZeroEquiv K U x))) := by
    refine (algebraMap_coindQuotUnitsZeroEquiv K U y).trans ?_
    refine Eq.trans ?_ (algebraMap_quotientGalHom_apply K U hU s
      ((@Additive.toMul (IntermediateType (fixedField U))ˣ) (coindQuotUnitsZeroEquiv K U x))).symm
    rw [algebraMap_coindQuotUnitsZeroEquiv, hy]
    rfl
  exact (@Additive.toMul (IntermediateType (fixedField U))ˣ).injective (Units.ext
    ((algebraMap (IntermediateType (fixedField U)) (SeparableClosure K)).injective hval))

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
  have : IsGalois K (IntermediateType (fixedField U)) := hGal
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
        left_inv := fun v => funext fun τ => congrArg v ((Equiv.ofBijective α hα).apply_symm_apply τ)
        right_inv := fun w => funext fun σ => congrArg w ((Equiv.ofBijective α hα).symm_apply_apply σ)
        map_add' := fun _ _ => rfl }
    refine (natCardRange_congr_addEquiv F (fun σ v => funext fun x => ?_) e).symm
    simp only [F, MonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      funLeft_apply, map_mul, map_inv]
  set ρL := (Rep.ofAlgebraAutOnUnits K (IntermediateType (fixedField U))).ρ
  have h1'' : natCardRange ((⊤ : Subrepresentation (ρL.comp α)).subquotient
      ((⊤ : Subrepresentation (ρL.comp α)).nsmul p)) e =
      natCardRange ((⊤ : Subrepresentation ρL).subquotient
        ((⊤ : Subrepresentation ρL).nsmul p)) (MonoidAlgebra.mapDomain α e) := h1'
  have h2'' : natCardRange (((⊥ : Subrepresentation (ρL.comp α)).comapNsmul p).subquotient ⊥) e =
      natCardRange (((⊥ : Subrepresentation ρL).comapNsmul p).subquotient ⊥)
        (MonoidAlgebra.mapDomain α e) := h2'
  have h3' : natCardRange (Representation.trivial ℤ (G_K ⧸ U) (ZMod p)) e =
      natCardRange (Representation.trivial ℤ Gal(IntermediateType (fixedField U)/K) (ZMod p))
        (MonoidAlgebra.mapDomain α e) := h3
  rw [h1, h2, h4, h3', h1'', h2'']
  exact hB

/-- **The Euler–Poincaré characteristic of an idempotent image in `Coind_U μ_p`**: for `U` open
normal, fixing `μ_p`, of index prime to `p`, and `e ∈ ℤ[G_K ⧸ U]` with `e² ≡ e mod p`, the image
`S` of `e` on `Coind_U μ_p` has `χ(G_K, S) = 1 / #e((𝒪_K / p)[G_K ⧸ U])`. Its cohomology is the
`e`-part of that of `Coind_U μ_p` (`LocalField.natCard_forgottenContCohomology_range_coindQuotTranslateAlg`),
computed by the coinduced Kummer sequence: `H⁰ = Lˣ[p]`, `H¹ = Lˣ / p`, `H² = ℤ / p`. -/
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

end LocalField
