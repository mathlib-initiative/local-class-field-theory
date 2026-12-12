/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.FieldTheory.Galois.Infinite
public import LocalClassFieldTheory.Unramified.MaximalUnramified
public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

/-!
# Vanishing of the negative-degree Tate cohomology of `G_K`

For a profinite group `G` and a discrete `G`-module `A`, the negative-degree profinite Tate group
`Ĥⁱ(G, A)` (`i < 0`) is the inverse limit of the finite layers `Ĥⁱ(G/V, A^V)` along the deflation
maps (`ContinuousCohomology.tateProfinite`). In degrees `i ≤ -2` the deflation
`Ĥⁱ(G/V, A^V) → Ĥⁱ(G/U, A^U)` (`V ≤ U` open normal) is coinflation on homology followed by the
coefficient norm `N_{U/V}`, and once `U` acts trivially on `A` that norm is multiplication by the
index `[U : V]`. The target is killed by `#(G/U)`, so the transition vanishes as soon as
`#(G/U) ∣ [U : V]`. If `G` has open normal subgroups of index divisible by every positive integer,
such `V` exist below every `U`, and the inverse limit is zero.

For `K` a nonarchimedean local field, `G_K = Gal(Kˢᵉᵖ/K)` has this property (the unramified
extension of degree `m` has a Galois group of order `m`), so `Ĥⁱ(G_K, A) = 0` for `i ≤ -2` whenever
an open subgroup acts trivially on `A`. With coefficients `ℤ` (trivial action) the degree `-1`
group vanishes layer by layer as well: the norm of `G/U` is multiplication by `#(G/U)` on `ℤ`,
which is injective. So `Ĥⁱ(G_K, ℤ) = 0` for all `i < 0`; by local Tate–Nakayama duality this is the
vanishing of `Ĥⁱ(G_K, C_K)` for `i ≥ 3` (`LocalField.isZero_tateProfinite_unitsRep_of_three_le`).

## Main definitions

* `ContinuousCohomology.coinvariantsToInvariantsOfTrivial`: for `Q` acting trivially on `B`, the
  identity of `B` as a morphism from the `Q`-coinvariants to the `Q`-invariants.

## Main statements

* `ContinuousCohomology.coeffNorm_eq_natCard_smul`: for `Q` finite acting trivially, the
  coefficient norm `N_Q` is `#Q` times the identity.
* `ContinuousCohomology.tateProfiniteTransition_eq_zero_of_dvd`: in degrees `i ≤ -2`, with `U`
  acting trivially on `A`, the deflation transition from `V` to `U` vanishes when
  `#(G/U) ∣ [U : V]`.
* `ContinuousCohomology.isZero_tateProfinite_of_le_neg_two`: `Ĥⁱ(G, A) = 0` for `i ≤ -2`, when an
  open normal subgroup acts trivially on `A` and the open normal subgroups of `G` have indices
  divisible by every positive integer.
* `ContinuousCohomology.isZero_tateProfinite_trivial_of_neg`: under the same index condition,
  `Ĥⁱ(G, ℤ) = 0` for all `i < 0`.
* `LocalField.exists_openNormalSubgroup_dvd_index`: `G_K` satisfies the index condition.
* `LocalField.isZero_tateProfinite_trivial_of_neg`: `Ĥⁱ(G_K, ℤ) = 0` for `i < 0`.

## Implementation notes

The transition maps are CFT_clean's `ContinuousCohomology.tateProfiniteTransition`, unfolded
through `ContinuousCohomology.tateProfiniteTransition_eq`,
`ContinuousCohomology.deflation_apply_neg` and
`ContinuousCohomology.deflationHomology_eq_coinflationHomology_map`; the only new input is the
additivity of `groupHomology.map` in the coefficient morphism (`groupHomology.map_nsmul`).

This file formalises the nodes `thm:deflation-transition-vanish` and
`thm:tate-negative-degrees-vanish` of blueprint chapter `chap:poitou-tate`, inputs of `thm:cd-two`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter I, §9, and
  Chapter VII, §1
* J.-P. Serre, *Local Fields*, Chapter XI

## Tags

Tate cohomology, profinite group, deflation, negative degrees, local field
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation

universe u

namespace groupHomology

open Rep Finsupp

variable {k G H : Type u} [CommRing k] [Group G] [Group H] {A : Rep k G} {B : Rep k H}
  (f : G →* H)

/-- The chain map `chainsMap f φ` is additive in the coefficient morphism `φ`. -/
-- blueprint: thm:deflation-transition-vanish
lemma chainsMap_add (φ ψ : A ⟶ res f B) :
    chainsMap f (φ + ψ) = chainsMap f φ + chainsMap f ψ := by
  ext
  simp [chainsMap_f, Rep.add_hom, Finsupp.single_add]

/-- The map `groupHomology.map f φ n` on group homology is additive in the coefficient
morphism `φ`. -/
-- blueprint: thm:deflation-transition-vanish
lemma map_add (φ ψ : A ⟶ res f B) (n : ℕ) :
    map f (φ + ψ) n = map f φ n + map f ψ n := by
  simp [map, chainsMap_add, HomologicalComplex.homologyMap_add]

/-- The map `groupHomology.map f φ n` on group homology commutes with multiples of the
coefficient morphism `φ`. -/
-- blueprint: thm:deflation-transition-vanish
lemma map_nsmul (φ : A ⟶ res f B) (c n : ℕ) :
    map f (c • φ) n = c • map f φ n := by
  induction c with
  | zero => simp [map]
  | succ c ih => rw [succ_nsmul, map_add, ih, succ_nsmul]

end groupHomology

namespace TateCohomology

variable {k Γ : Type u} [CommRing k] [Group Γ]

/-- The order of a finite group `Γ` annihilates every Tate cohomology group `Ĥⁿ(Γ, M)`, whichever
`Fintype` instance the Tate complex is built with (`TateCohomology.card_smul_tateCohomology` fixes
`Fintype.ofFinite`). -/
-- blueprint: thm:deflation-transition-vanish
lemma natCard_smul_tateCohomology [Finite Γ] [inst : Fintype Γ] (M : Rep k Γ) (n : ℤ)
    (x : (tateCohomologyFunctor n).obj M) : Nat.card Γ • x = 0 := by
  obtain rfl : inst = Fintype.ofFinite Γ := Subsingleton.elim _ _
  rw [← @Fintype.card_eq_nat_card Γ (Fintype.ofFinite Γ)]
  exact card_smul_tateCohomology M n x

/-- Over a finite group `Γ`, the degree `-1` Tate cohomology of a module with trivial action on
which `#Γ` acts injectively vanishes: the norm is multiplication by `#Γ`, so its kernel is zero
(`ContinuousCohomology.modifiedHomologyZeroIsoTateNegOne`). -/
-- blueprint: thm:tate-negative-degrees-vanish
lemma isZero_tateCohomology_negOne_of_isTrivial [Fintype Γ] (M : Rep k Γ)
    (hM : ∀ (g : Γ) (m : M), M.ρ g m = m) (htf : ∀ m : M, Fintype.card Γ • m = 0 → m = 0) :
    IsZero ((tateCohomologyFunctor (-1)).obj M) := by
  refine IsZero.of_iso ?_ (ContinuousCohomology.modifiedHomologyZeroIsoTateNegOne M).symm
  have hker : ∀ x : ContinuousCohomology.normKer M, x = 0 := by
    rintro ⟨m, hm⟩
    have hm' : Representation.norm M.ρ m = 0 := LinearMap.mem_ker.1 hm
    rw [Representation.norm, LinearMap.sum_apply] at hm'
    simp only [hM, Finset.sum_const, Finset.card_univ] at hm'
    exact Subtype.ext (htf m hm')
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  rw [hker x, hker y]

end TateCohomology

namespace ContinuousCohomology

section CoeffNorm

variable {k Γ : Type u} [CommRing k] [Group Γ] (B : Rep k Γ) (Q : Subgroup Γ) [Q.Normal]

/-- For `Q` acting trivially on `B`, the identity of `B` descends to a morphism of
`Γ/Q`-representations from the `Q`-coinvariants `B_Q` to the `Q`-invariants `B^Q` (both are `B`
itself). -/
-- blueprint: thm:deflation-transition-vanish
noncomputable def coinvariantsToInvariantsOfTrivial (hQ : ∀ q ∈ Q, ∀ b : B, B.ρ q b = b) :
    Rep.quotientToCoinvariants B Q ⟶ Rep.quotientToInvariants B Q :=
  Rep.ofHom
    { toLinearMap :=
        Coinvariants.lift (B.ρ.comp Q.subtype)
          (LinearMap.codRestrict _ LinearMap.id fun b =>
            (mem_invariants _ _).2 fun q => hQ q q.property b)
          fun q => LinearMap.ext fun b => Subtype.ext (hQ q q.property b)
      isIntertwining' := fun g => by
        refine QuotientGroup.induction_on g fun g => LinearMap.ext fun z => ?_
        refine Coinvariants.induction_on z fun x => ?_
        apply Subtype.ext
        simp only [LinearMap.comp_apply, Representation.ofQuotient_coe_apply,
          Representation.toCoinvariants_mk, Representation.Coinvariants.lift_mk,
          Representation.subrepresentation_apply, LinearMap.coe_restrict_apply,
          LinearMap.codRestrict_apply, LinearMap.id_apply] }

/-- `ContinuousCohomology.coinvariantsToInvariantsOfTrivial` is the identity on representatives. -/
-- blueprint: thm:deflation-transition-vanish
@[simp]
lemma coinvariantsToInvariantsOfTrivial_hom_apply_mk (hQ : ∀ q ∈ Q, ∀ b : B, B.ρ q b = b)
    (x : B) :
    ((coinvariantsToInvariantsOfTrivial B Q hQ).hom (Coinvariants.mk _ x) : B) = x :=
  rfl

/-- For `Q` finite acting trivially on `B`, the coefficient norm `N_Q : B_Q → B^Q`
(`ContinuousCohomology.coeffNorm`) is `#Q` times the identity of `B`. -/
-- blueprint: thm:deflation-transition-vanish
lemma coeffNorm_eq_natCard_smul [Finite Q] (hQ : ∀ q ∈ Q, ∀ b : B, B.ρ q b = b) :
    coeffNorm B Q = Nat.card Q • coinvariantsToInvariantsOfTrivial B Q hQ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine Coinvariants.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, Rep.nsmul_hom,
    Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.coe_nsmul,
    Pi.smul_apply, Submodule.coe_smul_of_tower]
  rw [← Representation.IntertwiningMap.toLinearMap_apply, coeffNorm_hom_apply_mk, normEndo_apply,
    coinvariantsToInvariantsOfTrivial_hom_apply_mk]
  simp only [hQ _ (Subtype.prop _), Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card]

end CoeffNorm

section Transition

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- In degrees `i ≤ -2`, if `U` acts trivially on `A`, the deflation transition
`Ĥⁱ(G/V, A^V) → Ĥⁱ(G/U, A^U)` is `[U : V] = #(U/V)` times a map: its coefficient norm `N_{U/V}` is
multiplication by `#(U/V)` (`ContinuousCohomology.coeffNorm_eq_natCard_smul`). -/
-- blueprint: thm:deflation-transition-vanish
theorem exists_tateProfiniteTransition_eq_natCard_smul (A : Rep k G) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ U) (hU : ∀ g ∈ (U : Subgroup G), ∀ a : A, A.ρ g a = a)
    (i : ℤ) (hi : i ≤ -2) :
    ∃ f, tateProfiniteTransition A hVU i (by omega) =
      Nat.card (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) • f := by
  have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hmn : i = -(((-i - 1).toNat : ℕ) + 1) := by push_cast [hcast]; omega
  have : NeZero ((-i - 1).toNat) := ⟨by omega⟩
  have hQ : ∀ q ∈ TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G),
      ∀ b : Rep.quotientToInvariants A (V : Subgroup G),
        (Rep.quotientToInvariants A (V : Subgroup G)).ρ q b = b := by
    rintro q ⟨u, hu, rfl⟩ b
    exact Subtype.ext (hU u hu b)
  rw [tateProfiniteTransition_eq, deflation_apply_neg _ _ i _ _ hmn, deflationTateNeg_eq,
    deflationHomology_eq_coinflationHomology_map, coeffNorm_eq_natCard_smul _ _ hQ,
    groupHomology.map_nsmul]
  simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp]
  exact ⟨_, rfl⟩

/-- In degrees `i ≤ -2`, if `U` acts trivially on `A` and `#(G/U)` divides `[U : V]`, the
deflation transition `Ĥⁱ(G/V, A^V) → Ĥⁱ(G/U, A^U)` is zero: it is `[U : V]` times a map into a
group killed by `#(G/U)`. -/
-- blueprint: thm:deflation-transition-vanish
theorem tateProfiniteTransition_eq_zero_of_dvd (A : Rep k G) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ U) (hU : ∀ g ∈ (U : Subgroup G), ∀ a : A, A.ρ g a = a)
    (i : ℤ) (hi : i ≤ -2)
    (hdvd : Nat.card (G ⧸ (U : Subgroup G)) ∣ ((V : Subgroup G).subgroupOf U).index) :
    tateProfiniteTransition A hVU i (by omega) = 0 := by
  obtain ⟨f, hf⟩ := exists_tateProfiniteTransition_eq_natCard_smul A hVU hU i hi
  have hcard : Nat.card (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) =
      ((V : Subgroup G).subgroupOf U).index :=
    (Nat.card_congr
      (TateCohomology.quotEquivQuotOfQuot (V : Subgroup G) (U : Subgroup G)).toEquiv).symm
  obtain ⟨c, hc⟩ := hdvd
  rw [hf, hcard, hc]
  ext x
  rw [ModuleCat.hom_nsmul, LinearMap.smul_apply, mul_comm, mul_nsmul,
    TateCohomology.natCard_smul_tateCohomology, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- **Negative Tate cohomology vanishes in degrees `≤ -2`** for a profinite group `G` whose open
normal subgroups have indices divisible by every positive integer, when an open normal subgroup
`U₀` acts trivially on `A`.

Every projection `Ĥⁱ(G, A) → Ĥⁱ(G/U, A^U)` of the inverse limit factors through a deeper layer
`V ≤ U`; for `U ≤ U₀` and `V = U ∩ W` with `#(G/U)² ∣ [G : W]` the transition vanishes
(`ContinuousCohomology.tateProfiniteTransition_eq_zero_of_dvd`), and a general `U` factors through
`U ∩ U₀`. -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_of_le_neg_two (A : Rep k G) (U₀ : OpenNormalSubgroup G)
    (hU₀ : ∀ g ∈ (U₀ : Subgroup G), ∀ a : A, A.ρ g a = a)
    (hG : ∀ m : ℕ, 0 < m → ∃ W : OpenNormalSubgroup G, m ∣ (W : Subgroup G).index)
    {i : ℤ} (hi : i ≤ -2) : IsZero (tateProfinite A i) := by
  have hi0 : i ≤ 0 := by omega
  rw [tateProfinite_of_nonpos A i hi0, IsZero.iff_id_eq_zero]
  -- every projection to a layer below `U₀` vanishes
  have key (U : OpenNormalSubgroup G) (hU : U ≤ U₀) :
      limit.π (tateProfiniteDiagram A i hi0) U = 0 := by
    have hpos : 0 < (U : Subgroup G).index := Nat.card_pos
    obtain ⟨W, hW⟩ := hG ((U : Subgroup G).index * (U : Subgroup G).index) (by positivity)
    have hVU : U ⊓ W ≤ U := inf_le_left
    have hdvd : Nat.card (G ⧸ (U : Subgroup G)) ∣
        (((U ⊓ W : OpenNormalSubgroup G) : Subgroup G).subgroupOf U).index := by
      have h1 : ((U ⊓ W : OpenNormalSubgroup G) : Subgroup G).relIndex U *
          (U : Subgroup G).index = ((U ⊓ W : OpenNormalSubgroup G) : Subgroup G).index :=
        Subgroup.relIndex_mul_index hVU
      have h2 : (W : Subgroup G).index ∣ ((U ⊓ W : OpenNormalSubgroup G) : Subgroup G).index :=
        Subgroup.index_dvd_of_le (inf_le_right : U ⊓ W ≤ W)
      rw [← h1] at h2
      exact Nat.dvd_of_mul_dvd_mul_right hpos (hW.trans h2)
    rw [← limit.w (tateProfiniteDiagram A i hi0) (homOfLE hVU)]
    have hmap : (tateProfiniteDiagram A i hi0).map (homOfLE hVU) =
        tateProfiniteTransition A hVU i hi0 := rfl
    rw [hmap, tateProfiniteTransition_eq_zero_of_dvd A hVU (fun g hg a => hU₀ g (hU hg) a) i hi
      hdvd, comp_zero]
  apply limit.hom_ext
  intro U
  rw [Category.id_comp, zero_comp,
    ← limit.w (tateProfiniteDiagram A i hi0) (homOfLE (inf_le_left : U ⊓ U₀ ≤ U)),
    key _ inf_le_right, zero_comp]

end Transition

section Integers

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The degree `-1` Tate cohomology `Ĥ⁻¹(G, ℤ)` of a profinite group `G` with coefficients `ℤ`
(trivial action) vanishes: so does each finite layer `Ĥ⁻¹(G/U, ℤ)`, the norm of `G/U` being
multiplication by `#(G/U)` on `ℤ` (`TateCohomology.isZero_tateCohomology_negOne_of_isTrivial`). -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_trivial_negOne :
    IsZero (tateProfinite (Rep.trivial ℤ G ℤ) (-1)) := by
  rw [tateProfinite_of_nonpos _ (-1) (by decide), IsZero.iff_id_eq_zero]
  apply limit.hom_ext
  intro U
  refine (TateCohomology.isZero_tateCohomology_negOne_of_isTrivial _ (fun g m => ?_)
    (fun m hm => ?_)).eq_of_tgt _ _
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact Subtype.ext rfl
  · apply Subtype.ext
    have h := congrArg Subtype.val hm
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_zero, nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-- **The negative-degree Tate cohomology `Ĥⁱ(G, ℤ)` vanishes** (trivial action, `i < 0`) for a
profinite group `G` whose open normal subgroups have indices divisible by every positive integer:
degree `-1` by `ContinuousCohomology.isZero_tateProfinite_trivial_negOne`, degrees `≤ -2` by
`ContinuousCohomology.isZero_tateProfinite_of_le_neg_two`. -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_trivial_of_neg
    (hG : ∀ m : ℕ, 0 < m → ∃ W : OpenNormalSubgroup G, m ∣ (W : Subgroup G).index)
    {i : ℤ} (hi : i < 0) : IsZero (tateProfinite (Rep.trivial ℤ G ℤ) i) := by
  rcases (show i = -1 ∨ i ≤ -2 by omega) with rfl | hi2
  · exact isZero_tateProfinite_trivial_negOne
  · obtain ⟨U₀, -⟩ := hG 1 one_pos
    exact isZero_tateProfinite_of_le_neg_two _ U₀ (fun _ _ _ => rfl) hG hi2

end Integers

end ContinuousCohomology

namespace LocalField

open ContinuousCohomology

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- `G_K` has open normal subgroups of index divisible by any given `m > 0`: the fixing subgroup
of the unramified extension of degree `m` (`LocalField.unramifiedOfDegree`) has index `m`. -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem exists_openNormalSubgroup_dvd_index (m : ℕ) (hm : 0 < m) :
    ∃ W : OpenNormalSubgroup G_K, m ∣ (W : Subgroup G_K).index := by
  obtain ⟨W, hW⟩ := SeparableClosure.exists_openNormalSubgroup_coe_eq K
    (unramifiedOfDegree K (SeparableClosure K) m)
  refine ⟨W, ?_⟩
  rw [hW, ← IntermediateField.finrank_eq_fixingSubgroup_index,
    finrank_unramifiedOfDegree K _ hm.ne']

/-- **The negative-degree Tate cohomology of `G_K` with coefficients `ℤ` vanishes**: for `K` a
nonarchimedean local field and `i < 0`, `Ĥⁱ(G_K, ℤ) = 0` (trivial action). -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_trivial_of_neg {i : ℤ} (hi : i < 0) :
    Limits.IsZero (tateProfinite (Rep.trivial ℤ G_K ℤ) i) :=
  ContinuousCohomology.isZero_tateProfinite_trivial_of_neg
    (exists_openNormalSubgroup_dvd_index K) hi

end LocalField
