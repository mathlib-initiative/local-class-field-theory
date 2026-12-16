/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.CartierDual
public import LocalClassFieldTheory.TateDuality.DualityPairing
public import LocalClassFieldTheory.TateDuality.Finiteness
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Duality for finite modules: characters into `ℚ/ℤ` and the double Cartier dual

Two finite dualities that the local duality theorem reduces to.

* **Characters of finite abelian groups.** For a finite abelian group `Y`, the group of characters
  `Y →+ ℚ/ℤ` has `#Y` elements, the characters separate the points of `Y`, and a character that
  vanishes on the kernel of a homomorphism `f : X →+ Y` factors through `f` (`ℚ/ℤ` is divisible).
  Hence for a bi-additive pairing `P : X × Y → ℚ/ℤ` of finite abelian groups, the two adjoints
  `X → Hom(Y, ℚ/ℤ)` and `Y → Hom(X, ℚ/ℤ)` are bijective as soon as one of them is, the first is
  surjective as soon as the second is injective, and a surjective adjoint between groups of the
  same order is bijective.
* **The double Cartier dual.** For a field `K` and a finite `G_K`-module `A` whose order is
  nonzero in `K`, the Cartier dual `A' = Hom(A, C_K)` (`LocalField.cartierDual`) is finite of order
  `#A' ≤ #A`, discrete if `A` is, killed by `#A` (so its order is again nonzero in `K`), and the
  evaluation map `A → A''`, `a ↦ (φ ↦ φ(a))`, is an isomorphism of `G_K`-modules. In particular
  `A` and `A''` have Tate groups of the same order in every degree.

## Main definitions

* `LocalField.cartierDualDual`: the evaluation map `A ⟶ A''`.

## Main statements

* `ClassFieldTheory.QModZ.natCard_addMonoidHom`: `#Hom(Y, ℚ/ℤ) = #Y` for `Y` finite.
* `ClassFieldTheory.QModZ.exists_comp_eq_of_ker_le`: characters into `ℚ/ℤ` extend along
  homomorphisms.
* `ClassFieldTheory.QModZ.bijective_flip_of_bijective`,
  `ClassFieldTheory.QModZ.surjective_of_injective_flip`,
  `ClassFieldTheory.QModZ.bijective_of_surjective_of_natCard_eq`: the counting lemmas for pairings
  of finite abelian groups.
* `LocalField.isIso_cartierDualDual`: the evaluation map `A ⟶ A''` is an isomorphism.
* `LocalField.natCard_tateProfinite_cartierDual_cartierDual`: `#Ĥʲ(G_K, A'') = #Ĥʲ(G_K, A)`.

## Implementation notes

The order of the character group is read off Mathlib's count of the complex characters of a finite
abelian group (`AddChar.card_eq`), through the circle-valued characters
(`AddChar.circleEquivComplex`) and CFT_clean's identification of the characters into `ℚ/ℤ` with
the continuous characters into the circle group (`TateCohomology.algDualPontryaginEquiv`). The
separation of points and the extension of characters are Mathlib's facts about character modules
(`CharacterModule.exists_character_apply_ne_zero_of_ne_zero`,
`CharacterModule.dual_surjective_of_injective`); a character into `ℚ/ℤ` is a character module
element, `ℚ/ℤ` being `AddCircle (1 : ℚ)` by definition.

The order bound `#A' ≤ #A` injects `A'` into the monoid homomorphisms `A → (Kˢᵉᵖ)ˣ`, whose number
is `#A` (`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`): `Kˢᵉᵖ` has enough roots of unity of
order the exponent of `A`, as `#A` is nonzero in `K`. The evaluation map is injective because
characters into `μ_{#A}` separate points
(`SeparableClosure.exists_linearMap_rootsOfUnityRep_apply_ne_zero`), hence bijective, as
`#A'' ≤ #A' ≤ #A`.

These are inputs of the Stage 4 node `thm:local-tate-duality` of blueprint chapter
`chap:poitou-tate`; this file realises the node `thm:finite-double-dual`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §2
* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.1

## Tags

character group, finite abelian group, Pontryagin duality, Cartier dual, double dual
-/

@[expose] public section

open CategoryTheory SeparableClosure ContinuousCohomology TateCohomology MonoidalCategory

/-! ### Characters of finite abelian groups into `ℚ/ℤ` -/

namespace ClassFieldTheory.QModZ

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- **Characters into `ℚ/ℤ` separate points**: for `y ≠ 0` in an abelian group `Y` some
character `χ : Y →+ ℚ/ℤ` has `χ y ≠ 0`. This is Mathlib's
`CharacterModule.exists_character_apply_ne_zero_of_ne_zero`, `ℚ/ℤ` being `AddCircle (1 : ℚ)`. -/
-- blueprint: thm:finite-double-dual
theorem exists_apply_ne_zero {y : Y} (hy : y ≠ 0) : ∃ χ : Y →+ QModZ, χ y ≠ 0 :=
  CharacterModule.exists_character_apply_ne_zero_of_ne_zero hy

/-- **Characters into `ℚ/ℤ` extend along homomorphisms**: a character `φ : X →+ ℚ/ℤ` that vanishes
on the kernel of `f : X →+ Y` is `ψ ∘ f` for a character `ψ` of `Y`. It factors through
`X / ker f ≅ range f`, and extends along `range f ↪ Y` since `ℚ/ℤ` is injective
(`CharacterModule.dual_surjective_of_injective`). -/
-- blueprint: thm:finite-double-dual
theorem exists_comp_eq_of_ker_le (f : X →+ Y) (φ : X →+ QModZ) (h : f.ker ≤ φ.ker) :
    ∃ ψ : Y →+ QModZ, ψ.comp f = φ := by
  -- `φ` factors through `X ⧸ ker f ≃ range f`
  let φ' : f.range →+ QModZ := (QuotientAddGroup.lift f.ker φ h).comp
    (QuotientAddGroup.quotientKerEquivRange f).symm.toAddMonoidHom
  have hφ' (x : X) : φ' ⟨f x, x, rfl⟩ = φ x := by
    have : (QuotientAddGroup.quotientKerEquivRange f).symm ⟨f x, x, rfl⟩ = (x : X ⧸ f.ker) :=
      (QuotientAddGroup.quotientKerEquivRange f).symm_apply_eq.2 rfl
    simp only [φ', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, this,
      QuotientAddGroup.lift_mk]
  -- extend `φ'` along the inclusion `range f ↪ Y`
  obtain ⟨ψ, hψ⟩ := CharacterModule.dual_surjective_of_injective
    (f.range.subtype.toIntLinearMap) Subtype.val_injective φ'
  let ψ' : Y →+ QModZ := ψ
  refine ⟨ψ', AddMonoidHom.ext fun x => ?_⟩
  calc (ψ'.comp f) x = (CharacterModule.dual f.range.subtype.toIntLinearMap ψ) ⟨f x, x, rfl⟩ :=
        rfl
    _ = φ x := (congrArg (fun c : CharacterModule f.range => c ⟨f x, x, rfl⟩) hψ).trans (hφ' x)

/-- **A finite abelian group has as many characters into `ℚ/ℤ` as elements**:
`#Hom(Y, ℚ/ℤ) = #Y`. The map `χ ↦ (y ↦ e^{2πi χ(y)})` is a bijection onto the complex characters
of `Y` (injective as `ℚ/ℤ ↪ Circle` is, surjective by CFT_clean's identification of the characters
into `ℚ/ℤ` with the continuous characters into `Circle`, `TateCohomology.algDualPontryaginEquiv`),
and there are `#Y` complex characters (`AddChar.card_eq`). -/
-- blueprint: thm:finite-double-dual
theorem natCard_addMonoidHom (Y : Type) [AddCommGroup Y] [Finite Y] :
    Nat.card (Y →+ QModZ) = Nat.card Y := by
  let : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  let Θ : (Y →+ QModZ) → AddChar Y ℂ := fun χ =>
    AddChar.circleEquivComplex
      (AddChar.toMonoidHomEquiv.symm (ContinuousCohomology.qCircleHom.comp χ.toMultiplicative))
  have hΘ : Function.Bijective Θ := by
    constructor
    · intro χ₁ χ₂ h
      have h' := AddChar.circleEquivComplex.injective h
      refine AddMonoidHom.ext fun y => ?_
      have h'' := DFunLike.congr_fun h' y
      exact Multiplicative.ofAdd.injective (ContinuousCohomology.qCircleHom_injective h'')
    · intro ψ
      let ψc : AddChar Y Circle := AddChar.circleEquivComplex.symm ψ
      let χpd : PontryaginDual (Multiplicative Y) :=
        { toMonoidHom := AddChar.toMonoidHomEquiv ψc
          continuous_toFun := continuous_of_discreteTopology }
      refine ⟨(TateCohomology.algDualPontryaginEquiv Y).symm (Additive.ofMul χpd), ?_⟩
      apply AddChar.circleEquivComplex.symm.injective
      rw [AddEquiv.symm_apply_apply]
      ext y
      exact congrArg (fun z : Circle => (z : ℂ))
        (TateCohomology.qCircleHom_algDualPontryaginEquiv_symm_apply (Additive.ofMul χpd) y)
  have : Fintype Y := Fintype.ofFinite Y
  rw [Nat.card_eq_of_bijective Θ hΘ, Nat.card_eq_fintype_card, AddChar.card_eq,
    Nat.card_eq_fintype_card]

/-- The characters `Y →+ ℚ/ℤ` of a finite abelian group form a finite group. -/
-- blueprint: thm:finite-double-dual
theorem finite_addMonoidHom (Y : Type) [AddCommGroup Y] [Finite Y] : Finite (Y →+ QModZ) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_addMonoidHom]; exact Nat.card_pos.ne')

/-- **A pairing with a surjective adjoint has an injective second adjoint**: for a bi-additive
pairing `P : X × Y → ℚ/ℤ` such that every character of `Y` is `P(x, -)` for some `x`, an element
`y` with `P(x, y) = 0` for all `x` is zero, since some character is nonzero at `y ≠ 0`. -/
-- blueprint: thm:finite-double-dual
theorem injective_flip_of_surjective (P : X →+ Y →+ QModZ) (h : Function.Surjective P) :
    Function.Injective P.flip := by
  refine (injective_iff_map_eq_zero P.flip).2 fun y hy => ?_
  by_contra hy0
  obtain ⟨χ, hχ⟩ := exists_apply_ne_zero hy0
  obtain ⟨x, rfl⟩ := h χ
  exact hχ (by simpa using DFunLike.congr_fun hy x)

/-- **A pairing of a finite group with an injective second adjoint has a surjective first
adjoint**: for a bi-additive pairing `P : X × Y → ℚ/ℤ` with `Y` finite such that `y = 0` whenever
`P(x, y) = 0` for all `x`, every character of `Y` is `P(x, -)` for some `x`. The image `R` of the
first adjoint is a group of characters of `Y` on which the points of `Y` are separated, so `Y`
embeds in the characters of `R`: `#Y ≤ #R ≤ #Hom(Y, ℚ/ℤ) = #Y`. -/
-- blueprint: thm:finite-double-dual
theorem surjective_of_injective_flip [Finite Y] (P : X →+ Y →+ QModZ)
    (h : Function.Injective P.flip) : Function.Surjective P := by
  have := finite_addMonoidHom Y
  let R := P.range
  have := finite_addMonoidHom R
  have ev_inj : Function.Injective R.subtype.flip := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    refine (injective_iff_map_eq_zero P.flip).1 h y (AddMonoidHom.ext fun x => ?_)
    have := DFunLike.congr_fun hy ⟨P x, x, rfl⟩
    simpa using this
  have h1 : Nat.card Y ≤ Nat.card R := by
    calc Nat.card Y ≤ Nat.card (R →+ QModZ) := Nat.card_le_card_of_injective _ ev_inj
      _ = Nat.card R := natCard_addMonoidHom R
  have h2 : Nat.card R = Nat.card (Y →+ QModZ) :=
    le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective)
      (by rw [natCard_addMonoidHom]; exact h1)
  exact AddMonoidHom.range_eq_top.1 ((AddSubgroup.card_eq_iff_eq_top R).1 h2)

/-- **A perfect pairing of finite groups is perfect on both sides**: for a bi-additive pairing
`P : X × Y → ℚ/ℤ` of finite abelian groups, if the adjoint `X → Hom(Y, ℚ/ℤ)` is bijective, so is
the adjoint `Y → Hom(X, ℚ/ℤ)` (`ClassFieldTheory.QModZ.injective_flip_of_surjective`,
`ClassFieldTheory.QModZ.surjective_of_injective_flip`). -/
-- blueprint: thm:finite-double-dual
theorem bijective_flip_of_bijective [Finite X] [Finite Y] (P : X →+ Y →+ QModZ)
    (h : Function.Bijective P) : Function.Bijective P.flip := by
  have hff : P.flip.flip = P := AddMonoidHom.ext fun _ => AddMonoidHom.ext fun _ => rfl
  exact ⟨injective_flip_of_surjective P h.2,
    surjective_of_injective_flip P.flip (by rw [hff]; exact h.1)⟩

/-- **A surjective adjoint between finite groups of the same order is bijective**: for a
bi-additive pairing `P : X × Y → ℚ/ℤ` of finite abelian groups with `#X = #Y`, if the adjoint
`X → Hom(Y, ℚ/ℤ)` is surjective it is bijective, as `#Hom(Y, ℚ/ℤ) = #Y`. -/
-- blueprint: thm:finite-double-dual
theorem bijective_of_surjective_of_natCard_eq [Finite X] [Finite Y] (P : X →+ Y →+ QModZ)
    (h : Function.Surjective P) (hc : Nat.card X = Nat.card Y) : Function.Bijective P :=
  h.bijective_of_nat_card_le (by rw [natCard_addMonoidHom, hc])

end ClassFieldTheory.QModZ

/-! ### Characters into the circle group -/

/-- Two characters `χ, χ'` of an abelian group `M` into the circle group, written additively, are
equal as soon as they agree at every `y ∈ M`. -/
-- blueprint: thm:finite-double-dual
theorem PontryaginDual.additive_ext {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    {χ χ' : Additive (PontryaginDual (Multiplicative M))}
    (h : ∀ y : M, χ.toMul (Multiplicative.ofAdd y) = χ'.toMul (Multiplicative.ofAdd y)) :
    χ = χ' :=
  Additive.toMul.injective (ContinuousMonoidHom.ext fun m => h (Multiplicative.toAdd m))

/-! ### The Cartier dual of a finite module -/

namespace LocalField

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **The Cartier dual of `A` is killed by `#A`**: `#A • φ = 0` for `φ ∈ A' = Hom(A, C_K)`, since
`(#A • φ)(a) = φ(#A • a) = φ(0)` (Lagrange). -/
-- blueprint: thm:finite-double-dual
theorem nsmul_cartierDual_eq_zero (A : Rep.{0} ℤ G_K) (φ : cartierDual K A) :
    Nat.card A • φ = 0 := by
  refine homRep_ext A (unitsRep K) fun a => ?_
  have hsmul (m : ℕ) : homRepApply A _ (m • φ) a = m • homRepApply A _ φ a := by
    induction m with
    | zero => rw [zero_smul, zero_smul, homRepApply_zero]
    | succ m ih => rw [succ_nsmul, succ_nsmul, homRepApply_add, ih]
  have h0 : homRepApply A (unitsRep K) φ 0 = 0 := by
    simpa using homRepApply_argZsmul A (unitsRep K) φ 0 0
  rw [hsmul, homRepApply_zero, ← natCast_zsmul, ← homRepApply_argZsmul, natCast_zsmul,
    card_nsmul_eq_zero', h0]

/-- **The Cartier dual is not larger than the module**: `#A' ≤ #A` for `A` finite of order nonzero
in `K`. The Cartier dual `A' = Hom(A, C_K)` injects into the monoid homomorphisms
`A → (Kˢᵉᵖ)ˣ`, of which there are `#A`, as `Kˢᵉᵖ` has enough roots of unity of order the exponent
of `A` (`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`). -/
-- blueprint: thm:finite-double-dual
theorem natCard_cartierDual_le (A : Rep.{0} ℤ G_K) [Finite A] [NeZero (Nat.card A : K)] :
    Nat.card (cartierDual K A) ≤ Nat.card A := by
  have hA : Nat.card (Multiplicative A) = Nat.card A := (Nat.card_congr Multiplicative.ofAdd).symm
  have : HasEnoughRootsOfUnity (SeparableClosure K) (Monoid.exponent (Multiplicative A)) :=
    HasEnoughRootsOfUnity.of_dvd (SeparableClosure K) (n := Nat.card A)
      (by rw [← hA]; exact Group.exponent_dvd_nat_card)
  have h0 (f : cartierDual K A) : homRepApply A (unitsRep K) f 0 = 0 := by
    simpa using homRepApply_argZsmul A (unitsRep K) f 0 0
  have hadd (f : cartierDual K A) (a b : A) :
      homRepApply A (unitsRep K) f (a + b) =
        homRepApply A (unitsRep K) f a + homRepApply A (unitsRep K) f b := by
    simpa using homRepApply_argSum A (unitsRep K) f Finset.univ ![a, b]
  let Ψ : cartierDual K A → (Multiplicative A →* (SeparableClosure K)ˣ) := fun f =>
    { toFun := fun m => Additive.toMul (homRepApply A (unitsRep K) f m.toAdd)
      map_one' := by rw [toAdd_one, h0]; rfl
      map_mul' := fun m m' => by rw [toAdd_mul, hadd]; rfl }
  have hΨ : Function.Injective Ψ := fun f g h => homRep_ext A (unitsRep K) fun a =>
    Additive.toMul.injective (DFunLike.congr_fun h (Multiplicative.ofAdd a))
  have hc : Nat.card (Multiplicative A →* (SeparableClosure K)ˣ) = Nat.card A := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, hA]
  have : Finite (Multiplicative A →* (SeparableClosure K)ˣ) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  exact (Nat.card_le_card_of_injective Ψ hΨ).trans hc.le

/-- **The Cartier dual of a finite module is finite**: `A' = Hom(A, C_K) ≅ Hom(A, μ_{#A})`
(`LocalField.cartierDual_eq_hom_rootsOfUnity`), and a homomorphism into the finite group
`μ_{#A}` is determined by its values. -/
-- blueprint: thm:finite-double-dual
instance finite_cartierDual (A : Rep.{0} ℤ G_K) [Finite A] : Finite (cartierDual K A) := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  have := finite_rootsOfUnityRep K (Nat.card A)
  have : Finite (homRep A (rootsOfUnityRep K (Nat.card A))) :=
    Finite.of_injective (fun f => homRepApply A _ f) fun f g h => homRep_ext A _ (congrFun h)
  have := cartierDual_eq_hom_rootsOfUnity K A
  exact Finite.of_surjective _ ((Rep.epi_iff_surjective
    ((Rep.ihom A).map (rootsOfUnityRepIncl K (Nat.card A)))).1 inferInstance)

/-- The Cartier dual of a finite discrete module is discrete
(`TateCohomology.isDiscrete_homRep`, `C_K` being discrete). -/
-- blueprint: thm:finite-double-dual
theorem isDiscrete_cartierDual (A : Rep.{0} ℤ G_K) [Finite A] (hA : IsDiscrete A) :
    IsDiscrete (cartierDual K A) :=
  have : Module.Finite ℤ A := Module.Finite.of_finite
  isDiscrete_homRep A (unitsRep K) hA (isDiscrete_unitsRep K)

/-- The order of the Cartier dual of a finite module of order nonzero in `K` is again nonzero in
`K`: `A'` is killed by `#A` (`LocalField.nsmul_cartierDual_eq_zero`). -/
-- blueprint: thm:finite-double-dual
instance neZero_natCard_cartierDual (A : Rep.{0} ℤ G_K) [Finite A] [NeZero (Nat.card A : K)] :
    NeZero (Nat.card (cartierDual K A) : K) :=
  ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero (NeZero.ne _) (nsmul_cartierDual_eq_zero K A)⟩

/-- **The evaluation map** `A ⟶ A'' = Hom(Hom(A, C_K), C_K)`, `a ↦ (φ ↦ φ(a))`: the adjoint of
the evaluation pairing `A' ⊗ A → C_K`, obtained by uncurrying the identity of `A'`, braiding and
currying back (`LocalField.homRepApply_cartierDualDual_hom`). -/
-- blueprint: thm:finite-double-dual
noncomputable def cartierDualDual (A : Rep.{0} ℤ G_K) : A ⟶ cartierDual K (cartierDual K A) :=
  MonoidalClosed.curry ((β_ (cartierDual K A) A).hom ≫ MonoidalClosed.uncurry (𝟙 _))

/-- The evaluation map sends `a` to `φ ↦ φ(a)`. -/
-- blueprint: thm:finite-double-dual
theorem homRepApply_cartierDualDual_hom (A : Rep.{0} ℤ G_K) (a : A) (φ : cartierDual K A) :
    homRepApply (cartierDual K A) (unitsRep K) ((cartierDualDual K A).hom a) φ =
      homRepApply A (unitsRep K) φ a :=
  homRepApply_curry_braiding_uncurry (𝟙 _) a φ

/-- **Double duality**: for `A` finite of order nonzero in `K`, the evaluation map `A ⟶ A''` is an
isomorphism of `G_K`-modules. It is injective because characters into `μ_{#A}` separate the points
of `A` (`SeparableClosure.exists_linearMap_rootsOfUnityRep_apply_ne_zero`), hence bijective, as
`#A'' ≤ #A' ≤ #A` (`LocalField.natCard_cartierDual_le`). -/
-- blueprint: thm:finite-double-dual
theorem isIso_cartierDualDual (A : Rep.{0} ℤ G_K) [Finite A] [NeZero (Nat.card A : K)] :
    IsIso (cartierDualDual K A) := by
  have hinj : Function.Injective (cartierDualDual K A).hom := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    by_contra ha0
    obtain ⟨χ, hχ⟩ := exists_linearMap_rootsOfUnityRep_apply_ne_zero K (M := A)
      (n := Nat.card A) (fun _ => card_nsmul_eq_zero') ha0
    let φ : cartierDual K A := (rootsOfUnityRepIncl K (Nat.card A)).hom.toLinearMap ∘ₗ χ
    have h := homRepApply_cartierDualDual_hom K A a φ
    rw [ha, homRepApply_zero] at h
    apply hχ
    apply rootsOfUnityRepIncl_hom_injective K (Nat.card A)
    rw [map_zero]
    exact h.symm
  have hcard : Nat.card (cartierDual K (cartierDual K A)) ≤ Nat.card A :=
    (natCard_cartierDual_le K (cartierDual K A)).trans (natCard_cartierDual_le K A)
  have hbij : Function.Bijective (cartierDualDual K A).hom :=
    hinj.bijective_of_nat_card_le hcard
  have : Mono (cartierDualDual K A) := (Rep.mono_iff_injective _).2 hbij.1
  have : Epi (cartierDualDual K A) := (Rep.epi_iff_surjective _).2 hbij.2
  exact isIso_of_mono_of_epi _

/-- **`A` and `A''` have Tate groups of the same order** in every degree, the evaluation map being
an isomorphism (`LocalField.isIso_cartierDualDual`). -/
-- blueprint: thm:finite-double-dual
theorem natCard_tateProfinite_cartierDual_cartierDual (A : Rep.{0} ℤ G_K) [Finite A]
    [NeZero (Nat.card A : K)] (j : ℤ) :
    Nat.card (tateProfinite (cartierDual K (cartierDual K A)) j) =
      Nat.card (tateProfinite A j) := by
  have := isIso_cartierDualDual K A
  let e := asIso (cartierDualDual K A)
  refine (Nat.card_congr ⟨(tateProfiniteMap _ _ e.inv j).hom, (tateProfiniteMap _ _ e.hom j).hom,
    fun x => ?_, fun x => ?_⟩)
  · rw [← ModuleCat.comp_apply, ← tateProfiniteMap_comp, e.inv_hom_id, tateProfiniteMap_id,
      ModuleCat.id_apply]
  · rw [← ModuleCat.comp_apply, ← tateProfiniteMap_comp, e.hom_inv_id, tateProfiniteMap_id,
      ModuleCat.id_apply]

end LocalField
