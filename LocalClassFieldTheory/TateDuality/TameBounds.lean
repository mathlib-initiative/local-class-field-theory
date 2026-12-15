/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.TateDuality.Finiteness
public import LocalClassFieldTheory.TateDuality.GroupTransport
public import LocalClassFieldTheory.TateDuality.DegreeZero
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerClassModule
public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInvariantsShortExact
public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact

/-!
# Uniform bounds for the Galois cohomology of a module of order prime to `p`

For `K` a nonarchimedean local field with residue characteristic `p` and `A` a finite discrete
`G_K`-module of order prime to `p`, the order of `Ĥ¹(G_K, A)` is bounded by a number depending
only on `#A`: the image of `G_K` in the automorphisms of `A` has at most `#A ^ #A` elements, and
for a local field `F` and `m` prime to `p`, `[Fˣ : Fˣᵐ] = m · #μ_m(F) ≤ m²`. Applied to the
finite extensions of `K`, this bound is uniform along a tower of finite extensions, which is how
it enters the tame case of the local Euler–Poincaré characteristic formula.

## Main statements

* `ModuleCat.natCard_colimit_le_of_forall_natCard_le`: a filtered colimit of modules of
  cardinality at most `N` above some object has cardinality at most `N`.
* `ContinuousCohomology.natCard_forgottenContCohomology_res_continuousMulEquiv`: continuous
  cohomology has the same order after pulling back along an isomorphism of profinite groups.
* `LocalField.natCast_ne_zero_residueField_of_valuativeExtension`: an integer prime to the
  residue characteristic of `K` is prime to that of a finite extension.
* `LocalField.natCard_quotient_range_powMonoidHom_le`: `[Fˣ : Fˣᵐ] ≤ m²` for `m` prime to the
  residue characteristic of a local field `F`.
* `LocalField.natCard_tateProfinite_one_le_of_tame`: `#Ĥ¹(G_K, A) ≤ #A ^ #A ^ #A · #A ^ (#A · #A)`
  for `A` finite, discrete and of order prime to the residue characteristic.

## Implementation notes

The bound on `Ĥ¹(G_K, A)` is the one of the finiteness theorem
(`LocalField.natCard_groupCohomology_one_quotientToInvariants_le`, on the finite layers below an
open normal subgroup `U₀` acting trivially on `A`), made explicit: `U₀` is taken to be the kernel
of the action, of index at most `#A ^ #A`, and `[F_{U₀}ˣ : F_{U₀}ˣ^{#A}] ≤ #A²` by the index
formula `LocalField.index_range_powMonoidHom`, the valuation of `#A` being `0`.

This file formalises the inputs `thm:tame-h1-bound` and `thm:tate-profinite-transport-card` of
the node `thm:local-euler-poincare-tame` of blueprint chapter `chap:poitou-tate`.

## Tags

Galois cohomology, local field, finite module, tame
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ValuativeRel

namespace ModuleCat

/-- A filtered colimit of `ℤ`-modules which, above some object `j₀`, are finite of cardinality at
most `N` has cardinality at most `N`: `N + 1` distinct elements of the colimit would be represented
on a common object above `j₀` by distinct elements. (The proof of
`ModuleCat.finite_colimit_of_forall_natCard_le`, run inside the finite colimit.) -/
-- blueprint: thm:tame-h1-bound
theorem natCard_colimit_le_of_forall_natCard_le {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ ModuleCat.{0} ℤ) (j₀ : J) (N : ℕ) (hF : ∀ j, (j₀ ⟶ j) → Finite (F.obj j))
    (hN : ∀ j, (j₀ ⟶ j) → Nat.card (F.obj j) ≤ N) : Nat.card ↥(colimit F) ≤ N := by
  classical
  have := finite_colimit_of_forall_natCard_le F j₀ N hF hN
  let := Fintype.ofFinite ↥(colimit F)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ↥(colimit F)))
    (n := N + 1) (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  have hrep (x : ↥(colimit F)) : ∃ j y, colimit.ι F j y = x := Concrete.colimit_exists_rep F x
  choose j y hy using hrep
  set O : Finset J := insert j₀ (S.image j)
  set W := IsFiltered.sup O ∅
  have hW : j₀ ⟶ W := IsFiltered.toSup O ∅ (Finset.mem_insert_self _ _)
  have hmem (x : ↥(colimit F)) (hx : x ∈ S) : j x ∈ O :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem j hx)
  -- the representatives, moved to `W`
  let z : S → F.obj W := fun x => F.map (IsFiltered.toSup O ∅ (hmem x x.property)) (y x)
  have hz (x : S) : colimit.ι F W (z x) = x := by
    simp only [z]
    rw [← ConcreteCategory.comp_apply, colimit.w]
    exact hy x
  -- by pigeonhole, two distinct elements of `S` would have the same representative on `W`
  have : Finite (F.obj W) := hF W hW
  let := Fintype.ofFinite (F.obj W)
  have hlt' : Fintype.card (F.obj W) < Fintype.card S := by
    rw [Fintype.card_eq_nat_card, Fintype.card_coe, hS]
    exact Nat.lt_succ_of_le (hN W hW)
  obtain ⟨x, x', hne, hxx'⟩ := Fintype.exists_ne_map_eq_of_card_lt z hlt'
  exact hne (Subtype.ext ((hz x).symm.trans ((congrArg (colimit.ι F W) hxx').trans (hz x'))))

end ModuleCat

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [TotallyDisconnectedSpace G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  [CompactSpace G₂] [TotallyDisconnectedSpace G₂]

/-- **Continuous cohomology is invariant under isomorphisms of profinite groups**: for
`φ : G₁ ≃ₜ* G₂`, a discrete `G₂`-module `B` and `m ≥ 0`, `Hᵐ(G₁, Rep.res φ B)` and `Hᵐ(G₂, B)`
have the same order. Pulling continuous cochains back along `φ` and along `φ⁻¹`
(`ContinuousCohomology.contCochainsMap`) are mutually inverse isomorphisms of cochain complexes,
and continuous cohomology is the cohomology of the continuous cochains
(`ContinuousCohomology.contCohomologyForgottenIso`). -/
-- blueprint: thm:tate-profinite-transport-card
theorem natCard_forgottenContCohomology_res_continuousMulEquiv (φ : G₁ ≃ₜ* G₂)
    (B : Rep.{u} k G₂) (hB : IsDiscrete B) (m : ℕ) :
    Nat.card ((forgottenContCohomologyFunctor m).obj (Rep.res φ.toMulEquiv.toMonoidHom B)) =
      Nat.card ((forgottenContCohomologyFunctor m).obj B) := by
  have hφ : Continuous φ.toMulEquiv.toMonoidHom := map_continuous φ
  have hφ' : Continuous φ.symm.toMulEquiv.toMonoidHom := map_continuous φ.symm
  have hαβ : contCochainsMap φ.toMulEquiv.toMonoidHom hφ
      (𝟙 (Rep.res φ.toMulEquiv.toMonoidHom B)) ≫
      contCochainsMap φ.symm.toMulEquiv.toMonoidHom hφ' (resSymmResHom φ B) = 𝟙 _ := by
    ext n x : 3
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp, ModuleCat.hom_id,
      LinearMap.comp_apply, LinearMap.id_apply]
    refine Subtype.ext (funext fun g => ?_)
    rw [contCochainsMap_f_hom_apply, contCochainsMap_f_hom_apply, resSymmResHom_hom_apply,
      Rep.hom_id, Representation.IntertwiningMap.id_apply]
    simp only [ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulEquiv.coe_toMulEquiv, ContinuousMulEquiv.apply_symm_apply]
  have hβα : contCochainsMap φ.symm.toMulEquiv.toMonoidHom hφ' (resSymmResHom φ B) ≫
      contCochainsMap φ.toMulEquiv.toMonoidHom hφ
        (𝟙 (Rep.res φ.toMulEquiv.toMonoidHom B)) = 𝟙 _ := by
    ext n x : 3
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp, ModuleCat.hom_id,
      LinearMap.comp_apply, LinearMap.id_apply]
    refine Subtype.ext (funext fun g => ?_)
    rw [contCochainsMap_f_hom_apply, contCochainsMap_f_hom_apply, resSymmResHom_hom_apply,
      Rep.hom_id, Representation.IntertwiningMap.id_apply]
    simp only [ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulEquiv.coe_toMulEquiv, ContinuousMulEquiv.symm_apply_apply]
  let e : contCochainComplex B ≅ contCochainComplex (Rep.res φ.toMulEquiv.toMonoidHom B) :=
    ⟨_, _, hαβ, hβα⟩
  rw [Nat.card_congr (contCohomologyForgottenIso _ (isDiscrete_res_continuousMulEquiv φ hB)
      m).toLinearEquiv.toEquiv,
    Nat.card_congr (contCohomologyForgottenIso B hB m).toLinearEquiv.toEquiv]
  exact Nat.card_congr
    ((HomologicalComplex.homologyFunctor _ _ m).mapIso e).symm.toLinearEquiv.toEquiv

end ContinuousCohomology

namespace LocalField

open IntermediateField SeparableClosure

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- An integer prime to the residue characteristic of `K` (nonzero in `𝓀[K]`) is a unit of
`𝒪[K]`. -/
-- blueprint: thm:tame-h1-bound
theorem isUnit_natCast_integer_of_ne_zero {m : ℕ} (h : (m : 𝓀[K]) ≠ 0) :
    IsUnit (m : 𝒪[K]) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
  exact h

/-- An integer prime to the residue characteristic of `K` (nonzero in `𝓀[K]`) is nonzero in `K`:
it is a unit of `𝒪[K]` (`LocalField.isUnit_natCast_integer_of_ne_zero`). -/
-- blueprint: thm:tame-h1-bound
theorem natCast_ne_zero_of_natCast_residueField_ne_zero {m : ℕ} (h : (m : 𝓀[K]) ≠ 0) :
    (m : K) ≠ 0 := fun h0 =>
  (isUnit_natCast_integer_of_ne_zero K h).ne_zero (Subtype.ext (by simpa using h0))

/-- **The residue characteristic is unchanged in a finite extension**: an integer nonzero in the
residue field of `K` is a unit of `𝒪[K]`, hence of `𝒪[L]`, hence nonzero in the residue field of
`L`. -/
-- blueprint: thm:tame-h1-bound
theorem natCast_ne_zero_residueField_of_valuativeExtension (L : Type) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {m : ℕ} (h : (m : 𝓀[K]) ≠ 0) : (m : 𝓀[L]) ≠ 0 := by
  have hu' : IsUnit (m : 𝒪[L]) := by
    simpa using (isUnit_natCast_integer_of_ne_zero K h).map (algebraMap 𝒪[K] 𝒪[L])
  rw [← map_natCast (IsLocalRing.residue 𝒪[L])]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu'

/-- **The index of the `m`-th powers, tame case**: for `m` prime to the residue characteristic of
`K`, `[Kˣ : Kˣᵐ] = m · #μ_m(K) ≤ m²` (`LocalField.index_range_powMonoidHom`, the valuation of the
unit `m` being `0`). -/
-- blueprint: thm:tame-h1-bound
theorem natCard_quotient_range_powMonoidHom_le {m : ℕ} (h : (m : 𝓀[K]) ≠ 0) :
    Nat.card (Kˣ ⧸ (powMonoidHom m : Kˣ →* Kˣ).range) ≤ m * m := by
  have hu := isUnit_natCast_integer_of_ne_zero K h
  have hm := natCast_ne_zero_of_natCast_residueField_ne_zero K h
  have he : Units.mk0 (m : K) hm =
      Units.mk0 ((m : 𝒪[K]) : K) (by rwa [Subring.coe_natCast]) :=
    Units.ext (by rw [Units.val_mk0, Units.val_mk0, Subring.coe_natCast])
  have h0 : IsDiscreteValuationRing.addVal 𝒪[K] (m : 𝒪[K]) = 0 :=
    hu.unit_spec ▸ IsDiscreteValuationRing.addVal_eq_zero_of_unit hu.unit
  have hidx := index_range_powMonoidHom K m hm
  rw [he, addVal_integer K _ hu.ne_zero, h0, ENat.toNat_zero, Nat.cast_zero, Int.toNat_zero,
    pow_zero, mul_one] at hidx
  have : NeZero m := ⟨fun h0 => hm (by rw [h0, Nat.cast_zero])⟩
  rw [← Subgroup.index_eq_card, hidx]
  exact Nat.mul_le_mul_left m (card_rootsOfUnity ..)

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **Uniform bound on `Ĥ¹` in the tame case**: for `A` a finite discrete `G_K`-module whose order
is prime to the residue characteristic (nonzero in `𝓀[K]`),
`#Ĥ¹(G_K, A) ≤ #A ^ #A ^ #A · #A ^ (#A · #A)`, a bound depending only on `#A`.

The kernel `U₀` of the action of `G_K` on `A` is open and normal, of index at most
`#(A → A) = #A ^ #A`, and the finite layers of `Ĥ¹(G_K, A)` below `U₀` have at most
`#A ^ [G_K : U₀] · #A ^ [F_{U₀}ˣ : F_{U₀}ˣ^{#A}]` elements
(`LocalField.natCard_groupCohomology_one_quotientToInvariants_le`), where
`[F_{U₀}ˣ : F_{U₀}ˣ^{#A}] ≤ #A²` (`LocalField.natCard_quotient_range_powMonoidHom_le`, `#A`
being prime to the residue characteristic of the finite extension `F_{U₀}`). -/
-- blueprint: thm:tame-h1-bound
theorem natCard_tateProfinite_one_le_of_tame (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) (h : (Nat.card A : 𝓀[K]) ≠ 0) :
    Nat.card (ContinuousCohomology.tateProfinite A 1) ≤
      Nat.card A ^ Nat.card A ^ Nat.card A * Nat.card A ^ (Nat.card A * Nat.card A) := by
  have : NeZero (Nat.card A : K) := ⟨natCast_ne_zero_of_natCast_residueField_ne_zero K h⟩
  -- `U₀`: the kernel of the action, open (it contains an open subgroup fixing `A`) and normal
  obtain ⟨U₁, hU₁⟩ := ContinuousCohomology.exists_openNormal_fixed A hA
  have hK₀ : IsOpen ((A.ρ.ker : Subgroup G_K) : Set G_K) :=
    Subgroup.isOpen_mono (H₁ := (U₁ : Subgroup G_K)) (fun u hu =>
      MonoidHom.mem_ker.2 (LinearMap.ext fun a => hU₁ a ⟨u, hu⟩)) U₁.isOpen
  let U₀ : OpenNormalSubgroup G_K :=
    { toOpenSubgroup := ⟨A.ρ.ker, hK₀⟩
      isNormal' := A.ρ.normal_ker }
  have hU₀ : ∀ u ∈ (U₀ : Subgroup G_K), ∀ a : A, A.ρ u a = a := fun u hu a => by
    have hu' : A.ρ u = 1 := MonoidHom.mem_ker.1 hu
    rw [hu', one_apply_eq_self]
  -- `[G_K : U₀] ≤ #(A → A)`
  have hidx : Nat.card (G_K ⧸ (U₀ : Subgroup G_K)) ≤ Nat.card A ^ Nat.card A := by
    have hker (g g' : G_K) : g⁻¹ * g' ∈ (U₀ : Subgroup G_K) ↔ A.ρ g = A.ρ g' := by
      refine MonoidHom.mem_ker.trans ?_
      constructor
      · intro h1
        rw [← mul_inv_cancel_left g g', map_mul A.ρ g, h1, mul_one]
      · intro h1
        rw [map_mul, ← h1, ← map_mul, inv_mul_cancel, map_one]
    rw [← Nat.card_fun]
    refine Nat.card_le_card_of_injective (fun q : G_K ⧸ (U₀ : Subgroup G_K) =>
      Quotient.liftOn' q (fun g => (A.ρ g : A → A)) fun g g' hgg' => by
        rw [(hker g g').1 (QuotientGroup.leftRel_apply.1 hgg')]) ?_
    intro q q' hqq'
    induction q using QuotientGroup.induction_on with | H g => ?_
    induction q' using QuotientGroup.induction_on with | H g' => ?_
    exact QuotientGroup.eq.2 ((hker g g').2 (LinearMap.ext (congrFun hqq')))
  -- `[F_{U₀}ˣ : F_{U₀}ˣ^{#A}] ≤ #A²`
  have hpow : Nat.card ((fixedField (U₀ : Subgroup G_K))ˣ ⧸
      (powMonoidHom (Nat.card A) : (fixedField (U₀ : Subgroup G_K))ˣ →* _).range) ≤
      Nat.card A * Nat.card A := by
    have := finiteDimensional_fixedField K U₀.toOpenSubgroup
    let := valuativeRelOfFinite K (fixedField (U₀ : Subgroup G_K))
    let := ValuativeRel.topologicalSpace (fixedField (U₀ : Subgroup G_K))
    have := isNonarchimedeanLocalField_of_finite K (fixedField (U₀ : Subgroup G_K))
    have := valuativeExtension_valuativeRelOfFinite K (fixedField (U₀ : Subgroup G_K))
    exact natCard_quotient_range_powMonoidHom_le _
      (natCast_ne_zero_residueField_of_valuativeExtension K _ h)
  rw [ContinuousCohomology.tateProfinite_of_pos A 1 (by decide)]
  refine ModuleCat.natCard_colimit_le_of_forall_natCard_le _ (.op U₀) _ (fun V _ => ?_)
    (fun V hV => (natCard_groupCohomology_one_quotientToInvariants_le K A hU₀
      (leOfHom hV.unop)).trans (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.card_pos hidx)
        (Nat.pow_le_pow_right Nat.card_pos hpow)))
  have : Finite (A.quotientToInvariants (V.unop : Subgroup G_K)) :=
    Finite.of_injective _ Subtype.val_injective
  exact TateCohomology.finite_groupCohomology _ 1

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **The invariants of `μ_ℓ` are the `ℓ`-th roots of unity of `K`**, at least in number: an
invariant `z ∈ μ_ℓ` is an invariant `ℓ`-torsion unit of `Kˢᵉᵖ`, hence (`Kˢᵉᵖ / K` being Galois,
`SeparableClosure.unitsRepInvariantsEquiv`) an `ℓ`-th root of unity of `K`. -/
-- blueprint: thm:tame-h1-bound
theorem natCard_invariants_rootsOfUnityRep_le (ℓ : ℕ) [NeZero ℓ] :
    Nat.card ((Rep.invariantsFunctor ℤ G_K).obj (rootsOfUnityRep K ℓ)) ≤
      Nat.card (rootsOfUnity ℓ K) := by
  -- an invariant of `μ_ℓ` gives an invariant of `C_K`
  let w : (Rep.invariantsFunctor ℤ G_K).obj (rootsOfUnityRep K ℓ) →
      ClassFieldTheory.classInv (unitsRep K) :=
    fun z => ⟨(rootsOfUnityRepIncl K ℓ).hom z.val, fun g => by
      rw [← Rep.hom_comm_apply, z.property g]⟩
  have hw : Function.Injective w := fun z z' h =>
    Subtype.ext (rootsOfUnityRepIncl_hom_injective K ℓ (congrArg Subtype.val h))
  have hpow (z : (Rep.invariantsFunctor ℤ G_K).obj (rootsOfUnityRep K ℓ)) :
      Additive.toMul (unitsRepInvariantsEquiv K (w z)) ∈ rootsOfUnity ℓ K := by
    rw [mem_rootsOfUnity, ← toMul_nsmul, ← map_nsmul]
    have : ℓ • w z = 0 := Subtype.ext (nsmul_rootsOfUnityRepIncl_hom_apply K ℓ z.val)
    rw [this, map_zero, toMul_zero]
  refine Nat.card_le_card_of_injective (fun z => ⟨_, hpow z⟩) fun z z' h => hw ?_
  exact (unitsRepInvariantsEquiv K).injective
    (Additive.toMul.injective (congrArg Subtype.val h))

open ContinuousCohomology in
/-- **The Kummer bound**: for `ℓ` prime to the residue characteristic, the index `[Kˣ : Kˣ^ℓ]` is at
most `#Ĥ¹(G_K, μ_ℓ)`. In the long exact sequence of continuous cohomology of the Kummer sequence
`0 → μ_ℓ → C_K →^ℓ C_K → 0`, the connecting map `H⁰(C_K) → H¹(μ_ℓ)` has kernel the image of
multiplication by `ℓ` on `H⁰(C_K) = Kˣ` (`SeparableClosure.unitsRepInvariantsEquiv`), that is
`Kˣ^ℓ`. -/
-- blueprint: thm:tame-h1-bound
theorem natCard_quotient_range_powMonoidHom_le_natCard_tateProfinite_one {ℓ : ℕ}
    [NeZero (ℓ : K)] [NeZero ℓ] :
    Nat.card (Kˣ ⧸ (powMonoidHom ℓ : Kˣ →* Kˣ).range) ≤
      Nat.card (tateProfinite (rootsOfUnityRep K ℓ) 1) := by
  have : Finite (rootsOfUnityRep K ℓ) := finite_rootsOfUnityRep K ℓ
  have hdμ := isDiscrete_rootsOfUnityRep K ℓ
  have hcard := natCard_rootsOfUnityRep K ℓ
  have : NeZero (Nat.card (rootsOfUnityRep K ℓ) : K) := by rw [hcard]; infer_instance
  -- the long exact sequence of continuous cohomology of the Kummer sequence
  have hS := kummerSequence_shortExact K ℓ
  have hE := mapShortComplex₃_exact hS (isDiscrete_unitsRep K) (i := 0) (j := 1) rfl
  set E := mapShortComplex₃ hS (isDiscrete_unitsRep K) (i := 0) (j := 1) rfl with hEdef
  -- `H⁰(C_K) ≃+ Kˣ`
  let α := forgottenContCohomologyZeroIso.app (unitsRep K)
  let e : (forgottenContCohomologyFunctor 0).obj (unitsRep K) ≃+ Additive Kˣ :=
    α.toLinearEquiv.toAddEquiv.trans (unitsRepInvariantsEquiv K)
  -- the map `H⁰(C_K) → H⁰(C_K)` of the sequence is multiplication by `ℓ`
  have hf (y : (forgottenContCohomologyFunctor 0).obj (unitsRep K)) : E.f.hom y = ℓ • y := by
    apply α.toLinearEquiv.injective
    have h := congrArg (fun φ => φ.hom y)
      (forgottenContCohomologyZeroIso.hom.naturality (nPowMap K ℓ))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [map_nsmul]
    refine h.trans (Subtype.ext ?_)
    rfl
  -- `φ : Kˣ → H¹(μ_ℓ)`, `x ↦ δ x`, has kernel `Kˣ^ℓ`
  let φ : Kˣ →* Multiplicative E.X₃ :=
    { toFun := fun x => Multiplicative.ofAdd (E.g.hom (e.symm (Additive.ofMul x)))
      map_one' := by rw [ofMul_one, map_zero, map_zero, ofAdd_zero]
      map_mul' := fun x y => by rw [ofMul_mul, map_add, map_add, ofAdd_add] }
  have hker : φ.ker = (powMonoidHom ℓ : Kˣ →* Kˣ).range := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    -- `-implicitDefEqProofs`: each rewrite enters the term as its lemma, not as a defeq cast
    simp -implicitDefEqProofs only [φ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ofAdd_eq_one, ← LinearMap.mem_ker, ← hE.moduleCat_range_eq_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Additive.toMul (e y), ?_⟩
      apply Additive.ofMul.injective
      rw [powMonoidHom_apply, ofMul_pow, ofMul_toMul, ← map_nsmul, ← hf, hy,
        AddEquiv.apply_symm_apply]
    · rintro ⟨z, rfl⟩
      refine ⟨e.symm (Additive.ofMul z), ?_⟩
      rw [hf, ← map_nsmul, ← ofMul_pow, powMonoidHom_apply]
  -- `Ĥ¹(μ_ℓ) = H¹(μ_ℓ)` is finite
  have hiso := tateProfiniteForgottenContIso (rootsOfUnityRep K ℓ) hdμ 1 le_rfl
  have : Finite E.X₃ := by
    have := finite_tateProfinite_of_finite K (rootsOfUnityRep K ℓ) hdμ 1
    exact Finite.of_equiv _ hiso.toLinearEquiv.toEquiv
  rw [← Subgroup.index_eq_card, ← hker, Subgroup.index_ker,
    Nat.card_congr hiso.toLinearEquiv.toEquiv]
  exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (Nat.card_congr
    Multiplicative.toAdd).le

open ContinuousCohomology in
/-- **`χ(G_K, μ_ℓ) ≤ 1` in the tame case**: for `ℓ` prime to the residue characteristic,
`#Ĥ⁰(G_K, μ_ℓ) · #Ĥ²(G_K, μ_ℓ) ≤ #Ĥ¹(G_K, μ_ℓ)`. Indeed `#Ĥ⁰ ≤ #μ_ℓ(K)`
(`LocalField.natCard_invariants_rootsOfUnityRep_le`), `#Ĥ² = ℓ` (`LocalField.h2CohMuIso`), and
`ℓ · #μ_ℓ(K) ≤ [Kˣ : Kˣ^ℓ] ≤ #Ĥ¹` (`LocalField.index_range_powMonoidHom`,
`LocalField.natCard_quotient_range_powMonoidHom_le_natCard_tateProfinite_one`). -/
-- blueprint: thm:tame-h1-bound
theorem natCard_tateProfinite_rootsOfUnityRep_mul_le {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : (ℓ : 𝓀[K]) ≠ 0) :
    Nat.card (tateProfinite (rootsOfUnityRep K ℓ) 0) *
        Nat.card (tateProfinite (rootsOfUnityRep K ℓ) 2) ≤
      Nat.card (tateProfinite (rootsOfUnityRep K ℓ) 1) := by
  have hℓK : (ℓ : K) ≠ 0 := natCast_ne_zero_of_natCast_residueField_ne_zero K h
  have : NeZero (ℓ : K) := ⟨hℓK⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Finite (rootsOfUnityRep K ℓ) := finite_rootsOfUnityRep K ℓ
  have h0 : Nat.card (tateProfinite (rootsOfUnityRep K ℓ) 0) ≤ Nat.card (rootsOfUnity ℓ K) :=
    (Nat.card_congr (tateProfiniteZeroIso K _
      (isDiscrete_rootsOfUnityRep K ℓ)).toLinearEquiv.toEquiv).le.trans
      (natCard_invariants_rootsOfUnityRep_le K ℓ)
  have h2 : Nat.card (tateProfinite (rootsOfUnityRep K ℓ) 2) = ℓ := by
    rw [Nat.card_congr (h2CohMuIso K ℓ).toEquiv, ClassFieldTheory.cyclicTarget,
      Nat.card_zmultiples, ClassFieldTheory.addOrderOf_cyclicGen hℓ.ne_zero]
  have hidx := index_range_powMonoidHom K ℓ hℓK
  calc Nat.card (tateProfinite (rootsOfUnityRep K ℓ) 0) *
        Nat.card (tateProfinite (rootsOfUnityRep K ℓ) 2)
      ≤ ℓ * Nat.card (rootsOfUnity ℓ K) := by rw [h2, mul_comm]; exact Nat.mul_le_mul_left ℓ h0
    _ ≤ (powMonoidHom ℓ : Kˣ →* Kˣ).range.index := by
        rw [hidx]
        exact Nat.le_mul_of_pos_right _ (pow_pos Nat.card_pos _)
    _ ≤ Nat.card (tateProfinite (rootsOfUnityRep K ℓ) 1) :=
        natCard_quotient_range_powMonoidHom_le_natCard_tateProfinite_one K

end LocalField
