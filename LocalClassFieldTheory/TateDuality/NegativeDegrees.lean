/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.FieldTheory.Galois.Infinite
public import LocalClassFieldTheory.Unramified.MaximalUnramified
public import CFT.RepresentationTheory.Homological.ContCohomology.Tate
public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteNormMult

/-!
# Vanishing of the negative-degree Tate cohomology of `G_K`

For a profinite group `G` and a discrete `G`-module `A`, the negative-degree profinite Tate group
`Ĥⁱ(G, A)` (`i < 0`) is the inverse limit of the finite layers `Ĥⁱ(G/V, A^V)` along the deflation
maps (`ContinuousCohomology.tateProfinite`). In degrees `i ≤ -2` the deflation
`Ĥⁱ(G/V, A^V) → Ĥⁱ(G/U, A^U)` (`V ≤ U` open normal) is coinflation on homology followed by the
coefficient norm `N_{U/V}`, and once `U` acts trivially on `A` that norm is multiplication by the
index `[U : V]`. The target is killed by `#(G/U)`, so the transition vanishes as soon as
`#(G/U) ∣ [U : V]`. If every positive integer divides the index of some open normal subgroup of
`G` (the index condition), such `V` exist below every `U`, and the inverse limit is zero.

In degree `-1` the deflation is induced by the coefficient norm on norm kernels modulo
augmentation. For `x` in the norm kernel of `G/V` and `U` acting trivially, `N_{U/V} x = [U : V] x`,
and the norm of `x` over `G/U` is torsion; if the torsion of `A` is killed by `c`, then
`#(G/U) · c · x` lies in the augmentation submodule (`#(G/U) • w = ∑_γ (w - γ w) + N w`), so the
transition vanishes as soon as `#(G/U) · c ∣ [U : V]`. This covers `A` finite and `A` torsion-free.

For `K` a nonarchimedean local field, `G_K = Gal(Kˢᵉᵖ/K)` satisfies the index condition (the
unramified extension of degree `m` has a Galois group of order `m`), so `Ĥⁱ(G_K, A) = 0` for
`i < 0` when `A` is finite and discrete, or finitely generated, `ℤ`-free and discrete, and in
particular `Ĥⁱ(G_K, ℤ) = 0`. By local Tate–Nakayama duality the last statement is the vanishing of
`Ĥⁱ(G_K, C_K)` for `i ≥ 3` (`LocalField.isZero_tateProfinite_unitsRep_of_three_le`).

## Main definitions

* `ContinuousCohomology.coinvariantsToInvariantsOfTrivial`: for `Q` acting trivially on `B`, the
  identity of `B` as a morphism from the `Q`-coinvariants to the `Q`-invariants.

## Main statements

* `ContinuousCohomology.coeffNorm_eq_natCard_smul`: for `Q` finite acting trivially, the
  coefficient norm `N_Q` is `#Q` times the identity.
* `ContinuousCohomology.tateProfiniteTransition_eq_zero_of_dvd`: in degrees `i ≤ -2`, with `U`
  acting trivially on `A`, the deflation transition from `V` to `U` vanishes when
  `#(G/U) ∣ [U : V]`.
* `ContinuousCohomology.tateProfiniteTransition_negOne_eq_zero_of_dvd`: in degree `-1`, the same
  when the torsion of `A` is killed by `c` and `#(G/U) · c ∣ [U : V]`.
* `ContinuousCohomology.isZero_tateProfinite_of_neg`: `Ĥⁱ(G, A) = 0` for `i < 0`, when an open
  normal subgroup acts trivially on `A`, the torsion of `A` is killed by some `c > 0`, and every
  positive integer divides the index of some open normal subgroup of `G` (degrees `≤ -2`:
  `ContinuousCohomology.isZero_tateProfinite_of_le_neg_two`, which needs no torsion condition;
  degree `-1`: `ContinuousCohomology.isZero_tateProfinite_negOne`).
* `ContinuousCohomology.isZero_tateProfinite_trivial_of_neg`: under the index condition,
  `Ĥⁱ(G, ℤ) = 0` for all `i < 0`.
* `LocalField.exists_openNormalSubgroup_dvd_index`: `G_K` satisfies the index condition.
* `LocalField.isZero_tateProfinite_trivial_of_neg`,
  `LocalField.isZero_tateProfinite_of_neg_of_finite`,
  `LocalField.isZero_tateProfinite_of_neg_of_free`: `Ĥⁱ(G_K, A) = 0` for `i < 0` and `A = ℤ`, `A`
  finite discrete, or `A` finitely generated `ℤ`-free discrete.

## Implementation notes

The transition maps are CFT_clean's `ContinuousCohomology.tateProfiniteTransition`, unfolded
through `ContinuousCohomology.tateProfiniteTransition_eq`; in degrees `≤ -2` through
`ContinuousCohomology.deflation_apply_neg` and
`ContinuousCohomology.deflationHomology_eq_coinflationHomology_map`, where the only new input is
the additivity of `groupHomology.map` in the coefficient morphism (`groupHomology.map_nsmul`); in
degree `-1` through `ContinuousCohomology.deflation_apply_negOne` and the modified-homology
presentation of `ContinuousCohomology.deflationTateNegOne`. The inverse-limit and index arguments
are shared (`ContinuousCohomology.isZero_tateProfinite_of_forall_exists_transition_eq_zero`,
`ContinuousCohomology.exists_openNormalSubgroup_le_dvd_index`).

This file formalises the nodes `thm:deflation-transition-vanish` and
`thm:tate-negative-degrees-vanish` of blueprint chapter `chap:poitou-tate`. They are inputs of
`thm:cd-two` (through `ℤ`) and give the negative degrees of `thm:finite-cohomology-finite`
(`LocalField.isZero_tateProfinite_of_neg_of_finite`).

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

/-- Over a finite group `Γ`, if the norm of `w` vanishes then `#Γ • w` lies in the augmentation
submodule `I_Γ M`: `#Γ • w = ∑_γ (w - γ w) + N w`. So `#Γ` kills `Ĥ⁻¹(Γ, M) = ker N / I_Γ M`. -/
-- blueprint: thm:deflation-transition-vanish
lemma card_smul_mem_coinvariantsKer_of_norm_eq_zero [Fintype Γ] (M : Rep k Γ) (w : M)
    (hw : M.ρ.norm w = 0) : Fintype.card Γ • w ∈ Coinvariants.ker M.ρ := by
  have h : Fintype.card Γ • w = ∑ γ : Γ, (w - M.ρ γ w) := by
    rw [Representation.norm, LinearMap.sum_apply] at hw
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hw, sub_zero]
  rw [h]
  exact Submodule.sum_mem _ fun γ _ => by
    rw [← neg_sub]
    exact Submodule.neg_mem _ (Coinvariants.sub_mem_ker γ w)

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

/-- In degree `-1`, if `U` acts trivially on `A`, the torsion of `A` is killed by `c`, and
`#(G/U) · c` divides `[U : V]`, the deflation transition `Ĥ⁻¹(G/V, A^V) → Ĥ⁻¹(G/U, A^U)` is zero.

The transition is induced by the coefficient norm `N_{U/V}` on norm kernels modulo augmentation
(`ContinuousCohomology.deflationTateNegOne`). For `x` in the norm kernel of `G/V`, `N_{U/V} x` is
`[U : V] • x`; the norm of `x` over `G/U` is `[U : V]`-torsion, hence killed by `c`, so
`#(G/U) • c • x` lies in the augmentation submodule
(`TateCohomology.card_smul_mem_coinvariantsKer_of_norm_eq_zero`), and so does `[U : V] • x`. -/
-- blueprint: thm:deflation-transition-vanish
theorem tateProfiniteTransition_negOne_eq_zero_of_dvd (A : Rep k G) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ U) (hU : ∀ g ∈ (U : Subgroup G), ∀ a : A, A.ρ g a = a)
    {c : ℕ} (htor : ∀ (a : A) (m : ℕ), 0 < m → m • a = 0 → c • a = 0)
    (hdvd : Nat.card (G ⧸ (U : Subgroup G)) * c ∣ ((V : Subgroup G).subgroupOf U).index) :
    tateProfiniteTransition A hVU (-1) (by decide) = 0 := by
  have hQ : ∀ q ∈ TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G),
      ∀ b : A.quotientToInvariants (V : Subgroup G),
        (A.quotientToInvariants (V : Subgroup G)).ρ q b = b := by
    rintro q ⟨u, hu, rfl⟩ b
    exact Subtype.ext (hU u hu b)
  have hcardQ : Nat.card (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) =
      ((V : Subgroup G).subgroupOf U).index :=
    (Nat.card_congr
      (TateCohomology.quotEquivQuotOfQuot (V : Subgroup G) (U : Subgroup G)).toEquiv).symm
  have hcardΓ : Nat.card ((G ⧸ (V : Subgroup G)) ⧸
      TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) =
        Nat.card (G ⧸ (U : Subgroup G)) :=
    Nat.card_congr (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G)
      (U : Subgroup G) hVU).toEquiv
  -- the coefficient norm lands in the augmentation submodule
  have hmem : ∀ x : normKer (A.quotientToInvariants (V : Subgroup G)),
      coeffNormNormKer (A.quotientToInvariants (V : Subgroup G))
        (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) x ∈
      Submodule.comap (normKer ((A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
          (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)))).subtype
        (Coinvariants.ker ((A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
          (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G))).ρ) := by
    intro x
    rw [Submodule.mem_comap, Submodule.subtype_apply]
    -- `x` read in `(A^V)^{U/V}`: it is fixed by `U/V`
    let z : (A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
        (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) :=
      ⟨(x : A.quotientToInvariants (V : Subgroup G)),
        (mem_invariants _ _).2 fun q => hQ q q.property _⟩
    have hyz : (coeffNormNormKer (A.quotientToInvariants (V : Subgroup G))
        (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) x :
          (A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
            (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G))) =
        Nat.card (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) • z := by
      apply Subtype.ext
      rw [coeffNormNormKer_coe, normEndo_apply, Submodule.coe_smul_of_tower]
      simp only [hQ _ (Subtype.prop _), Finset.sum_const, Finset.card_univ,
        Fintype.card_eq_nat_card]
      rfl
    have hpos : 0 < Nat.card (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) :=
      Nat.card_pos
    -- the norm of `z` is `#(U/V)`-torsion, hence killed by `c`
    have hnz : ((A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
        (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G))).ρ.norm (c • z) = 0 := by
      have h1 := LinearMap.mem_ker.1 (coeffNormNormKer (A.quotientToInvariants (V : Subgroup G))
        (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) x).property
      rw [hyz, map_nsmul] at h1
      rw [map_nsmul]
      apply Subtype.ext
      apply Subtype.ext
      have h2 := congrArg (fun w => w.val.val) h1
      simp only [Submodule.coe_smul_of_tower, Submodule.coe_zero] at h2 ⊢
      exact htor _ _ hpos h2
    have hmemz := TateCohomology.card_smul_mem_coinvariantsKer_of_norm_eq_zero _ (c • z) hnz
    obtain ⟨d, hd⟩ := hdvd
    have hfinal : Nat.card (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) • z =
        d • (Fintype.card ((G ⧸ (V : Subgroup G)) ⧸
          TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) • (c • z)) := by
      rw [smul_smul, smul_smul, hcardQ, hd, Fintype.card_eq_nat_card, hcardΓ]
      congr 1
      ring
    rw [hyz, hfinal]
    exact Submodule.smul_of_tower_mem _ d hmemz
  rw [tateProfiniteTransition_eq, deflation_apply_negOne, deflationTateNegOne]
  ext y
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _
    ((modifiedHomologyZeroIsoTateNegOne (A.quotientToInvariants (V : Subgroup G))).inv.hom y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ← hx, ModuleCat.hom_ofHom,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [Submodule.mapQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (hmem x), map_zero, map_zero]

/-- If every positive integer divides the index of some open normal subgroup of `G`, then below
every open normal `U` and for every `m > 0` there is an open normal `V ≤ U` with `m ∣ [U : V]`:
take `V = U ∩ W` with `m · [G : U] ∣ [G : W]`. -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem exists_openNormalSubgroup_le_dvd_index
    (hG : ∀ m : ℕ, 0 < m → ∃ W : OpenNormalSubgroup G, m ∣ (W : Subgroup G).index)
    (U : OpenNormalSubgroup G) {m : ℕ} (hm : 0 < m) :
    ∃ V : OpenNormalSubgroup G, V ≤ U ∧ m ∣ ((V : Subgroup G).subgroupOf U).index := by
  have hpos : 0 < (U : Subgroup G).index := Nat.card_pos
  obtain ⟨W, hW⟩ := hG (m * (U : Subgroup G).index) (by positivity)
  refine ⟨U ⊓ W, inf_le_left, ?_⟩
  have h1 : ((U ⊓ W : OpenNormalSubgroup G) : Subgroup G).relIndex U *
      (U : Subgroup G).index = ((U ⊓ W : OpenNormalSubgroup G) : Subgroup G).index :=
    Subgroup.relIndex_mul_index (inf_le_left : U ⊓ W ≤ U)
  have h2 : (W : Subgroup G).index ∣ ((U ⊓ W : OpenNormalSubgroup G) : Subgroup G).index :=
    Subgroup.index_dvd_of_le (inf_le_right : U ⊓ W ≤ W)
  rw [← h1] at h2
  exact Nat.dvd_of_mul_dvd_mul_right hpos (hW.trans h2)

/-- A non-positive degree profinite Tate group `Ĥⁱ(G, A)` vanishes when every layer below an open
normal `U₀` has a deeper layer whose deflation transition to it is zero: every projection of the
inverse limit factors through such a transition (through `U ∩ U₀` first). -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_of_forall_exists_transition_eq_zero (A : Rep k G) {i : ℤ}
    (hi : i ≤ 0) (U₀ : OpenNormalSubgroup G)
    (h : ∀ U : OpenNormalSubgroup G, U ≤ U₀ → ∃ (V : OpenNormalSubgroup G)
      (hVU : (V : Subgroup G) ≤ U), tateProfiniteTransition A hVU i hi = 0) :
    IsZero (tateProfinite A i) := by
  rw [tateProfinite_of_nonpos A i hi, IsZero.iff_id_eq_zero]
  have key (U : OpenNormalSubgroup G) (hU : U ≤ U₀) :
      limit.π (tateProfiniteDiagram A i hi) U = 0 := by
    obtain ⟨V, hVU, hV⟩ := h U hU
    rw [← limit.w (tateProfiniteDiagram A i hi) (homOfLE (show V ≤ U from hVU))]
    have hmap : (tateProfiniteDiagram A i hi).map (homOfLE (show V ≤ U from hVU)) =
        tateProfiniteTransition A hVU i hi := rfl
    rw [hmap, hV, comp_zero]
  apply limit.hom_ext
  intro U
  rw [Category.id_comp, zero_comp,
    ← limit.w (tateProfiniteDiagram A i hi) (homOfLE (inf_le_left : U ⊓ U₀ ≤ U)),
    key _ inf_le_right, zero_comp]

/-- **Negative Tate cohomology vanishes in degrees `≤ -2`** for a profinite group `G` such that
every positive integer divides the index of some open normal subgroup, when an open normal
subgroup `U₀` acts trivially on `A`: below `U ≤ U₀` take `V` with `#(G/U) ∣ [U : V]`
(`ContinuousCohomology.tateProfiniteTransition_eq_zero_of_dvd`). -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_of_le_neg_two (A : Rep k G) (U₀ : OpenNormalSubgroup G)
    (hU₀ : ∀ g ∈ (U₀ : Subgroup G), ∀ a : A, A.ρ g a = a)
    (hG : ∀ m : ℕ, 0 < m → ∃ W : OpenNormalSubgroup G, m ∣ (W : Subgroup G).index)
    {i : ℤ} (hi : i ≤ -2) : IsZero (tateProfinite A i) := by
  refine isZero_tateProfinite_of_forall_exists_transition_eq_zero A (by omega) U₀ fun U hU => ?_
  obtain ⟨V, hVU, hdvd⟩ := exists_openNormalSubgroup_le_dvd_index hG U
    (m := Nat.card (G ⧸ (U : Subgroup G))) Nat.card_pos
  exact ⟨V, hVU, tateProfiniteTransition_eq_zero_of_dvd A hVU (fun g hg a => hU₀ g (hU hg) a) i hi
    hdvd⟩

/-- **Negative Tate cohomology vanishes in degree `-1`** for a profinite group `G` such that every
positive integer divides the index of some open normal subgroup, when an open normal subgroup
`U₀` acts trivially on `A` and the torsion of `A` is killed by some `c > 0` (for instance `A`
finite, or torsion-free): below `U ≤ U₀` take `V` with `#(G/U) · c ∣ [U : V]`
(`ContinuousCohomology.tateProfiniteTransition_negOne_eq_zero_of_dvd`). -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_negOne (A : Rep k G) (U₀ : OpenNormalSubgroup G)
    (hU₀ : ∀ g ∈ (U₀ : Subgroup G), ∀ a : A, A.ρ g a = a)
    {c : ℕ} (hc : 0 < c) (htor : ∀ (a : A) (m : ℕ), 0 < m → m • a = 0 → c • a = 0)
    (hG : ∀ m : ℕ, 0 < m → ∃ W : OpenNormalSubgroup G, m ∣ (W : Subgroup G).index) :
    IsZero (tateProfinite A (-1)) := by
  refine isZero_tateProfinite_of_forall_exists_transition_eq_zero A (by decide) U₀ fun U hU => ?_
  obtain ⟨V, hVU, hdvd⟩ := exists_openNormalSubgroup_le_dvd_index hG U
    (m := Nat.card (G ⧸ (U : Subgroup G)) * c) (Nat.mul_pos Nat.card_pos hc)
  exact ⟨V, hVU, tateProfiniteTransition_negOne_eq_zero_of_dvd A hVU
    (fun g hg a => hU₀ g (hU hg) a) htor hdvd⟩

/-- **The negative-degree Tate cohomology `Ĥⁱ(G, A)` vanishes** (`i < 0`) for a profinite group
`G` such that every positive integer divides the index of some open normal subgroup, when an open
normal subgroup acts trivially on `A` and the torsion of `A` is killed by some `c > 0`. -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_of_neg (A : Rep k G) (U₀ : OpenNormalSubgroup G)
    (hU₀ : ∀ g ∈ (U₀ : Subgroup G), ∀ a : A, A.ρ g a = a)
    {c : ℕ} (hc : 0 < c) (htor : ∀ (a : A) (m : ℕ), 0 < m → m • a = 0 → c • a = 0)
    (hG : ∀ m : ℕ, 0 < m → ∃ W : OpenNormalSubgroup G, m ∣ (W : Subgroup G).index)
    {i : ℤ} (hi : i < 0) : IsZero (tateProfinite A i) := by
  rcases (show i = -1 ∨ i ≤ -2 by omega) with rfl | hi2
  · exact isZero_tateProfinite_negOne A U₀ hU₀ hc htor hG
  · exact isZero_tateProfinite_of_le_neg_two A U₀ hU₀ hG hi2

end Transition

section Integers

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The negative-degree Tate cohomology `Ĥⁱ(G, ℤ)` vanishes** (trivial action, `i < 0`) for a
profinite group `G` such that every positive integer divides the index of some open normal
subgroup: `ℤ` is torsion-free and fixed by every subgroup
(`ContinuousCohomology.isZero_tateProfinite_of_neg` with `c = 1`). -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_trivial_of_neg
    (hG : ∀ m : ℕ, 0 < m → ∃ W : OpenNormalSubgroup G, m ∣ (W : Subgroup G).index)
    {i : ℤ} (hi : i < 0) : IsZero (tateProfinite (Rep.trivial ℤ G ℤ) i) := by
  obtain ⟨U₀, -⟩ := hG 1 one_pos
  refine isZero_tateProfinite_of_neg _ U₀ (fun _ _ _ => rfl) one_pos (fun a m hm h => ?_) hG hi
  rw [one_smul]
  exact (smul_eq_zero.1 h).resolve_left hm.ne'

end Integers

end ContinuousCohomology

namespace LocalField

open ContinuousCohomology

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- `G_K` satisfies the index condition: every `m > 0` divides the index of some open normal
subgroup, namely the fixing subgroup of the unramified extension of degree `m`
(`LocalField.unramifiedOfDegree`, Galois over `K`), which has index `m`. -/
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
    IsZero (tateProfinite (Rep.trivial ℤ G_K ℤ) i) :=
  ContinuousCohomology.isZero_tateProfinite_trivial_of_neg
    (exists_openNormalSubgroup_dvd_index K) hi

/-- **The negative-degree Tate cohomology of a finite discrete `G_K`-module vanishes**: for `K` a
nonarchimedean local field, `A` finite and discrete and `i < 0`, `Ĥⁱ(G_K, A) = 0`. An open normal
subgroup acts trivially on `A` (`ContinuousCohomology.exists_openNormal_fixed`) and `#A` kills
`A`. -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_of_neg_of_finite (A : Rep ℤ G_K) [Finite A] (hA : IsDiscrete A)
    {i : ℤ} (hi : i < 0) : IsZero (tateProfinite A i) := by
  obtain ⟨U₀, hU₀⟩ := exists_openNormal_fixed A hA
  exact isZero_tateProfinite_of_neg A U₀ (fun g hg a => hU₀ a ⟨g, hg⟩) Nat.card_pos
    (fun a _ _ _ => card_nsmul_eq_zero') (exists_openNormalSubgroup_dvd_index K) hi

/-- **The negative-degree Tate cohomology of a finitely generated `ℤ`-free discrete
`G_K`-module vanishes**: for `K` a nonarchimedean local field, `A` finitely generated, `ℤ`-free and
discrete, and `i < 0`, `Ĥⁱ(G_K, A) = 0`. By local Tate–Nakayama duality this is the vanishing of
`Ĥ²⁻ⁱ(G_K, Hom(A, C_K))`, the input the Cartier-dual and Shapiro dimension shifts need. -/
-- blueprint: thm:tate-negative-degrees-vanish
theorem isZero_tateProfinite_of_neg_of_free (A : Rep ℤ G_K) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {i : ℤ} (hi : i < 0) :
    IsZero (tateProfinite A i) := by
  obtain ⟨U₀, hU₀⟩ := exists_openNormal_fixed A hA
  refine isZero_tateProfinite_of_neg A U₀ (fun g hg a => hU₀ a ⟨g, hg⟩) one_pos
    (fun a m hm h => ?_) (exists_openNormalSubgroup_dvd_index K) hi
  rw [one_smul]
  have h' := (Nat.cast_smul_eq_nsmul ℤ m a).trans h
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  exact ((smul_eq_zero (R := ℤ) (M := A)).1 h').resolve_left hm'

end LocalField
