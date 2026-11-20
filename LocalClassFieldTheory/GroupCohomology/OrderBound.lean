/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.AxiomsSubstrate
public import CFT.RepresentationTheory.Homological.TateCohomology.HMinusTwo
public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestriction
public import CFT.RepresentationTheory.Homological.TateCohomology.Sylow

/-!
# Two facts about the cohomology of finite groups

* `H²(G, ℤ) ≅ Hom(G, ℚ/ℤ)` for a finite group `G` (via the connecting map of
  `0 → ℤ → ℚ → ℚ/ℤ → 0`).
* An order bound: if `H¹` vanishes on all subgroups and the cyclic layers satisfy
  `|H²(H/N, A^N)| ∣ [H : N]`, then `|H²(G, A)| ∣ |G|`.

## Main definitions

* `groupCohomology.H2TrivialIntAddEquiv`: `H²(G, ℤ) ≃+ Hom(G, ℚ/ℤ)` for a finite group `G`.

## Main statements

* `groupCohomology.natCard_H2_dvd_of_cyclic_layers`: if `H¹(N, A) = 0` for every subgroup `N`
  and `|H²(H/N, A^N)|` divides `[H : N]` for all subgroups `N ⊴ H ≤ G` with `H/N` cyclic, then
  `|H²(G, A)|` divides `|G|`.

## Implementation notes

`groupCohomology.H2TrivialIntAddEquiv` is built from `TateCohomology.hTwoZIsoHOneQModZ`, so its
connecting map `δ` is the one in the characterising identity
`ClassFieldTheory.finrec_nakayama_map_spec` of the Nakayama map.

This file formalises the blueprint nodes `thm:h2-int-hom` of chapter `chap:inv-unramified` and
`thm:card-h2-dvd-abstract` of chapter `chap:inv-general`.

## Tags

group cohomology, finite group, cyclic group, connecting map
-/

@[expose] public section

open CategoryTheory

namespace groupCohomology

/-- For a finite group `G`, the connecting map `δ` of `0 → ℤ → ℚ → ℚ/ℤ → 0` gives an isomorphism
`Hom(G, ℚ/ℤ) = H¹(G, ℚ/ℤ) ≅ H²(G, ℤ)`; this is its inverse `H²(G, ℤ) ≃+ Hom(G, ℚ/ℤ)`. It is
CFT_clean's `TateCohomology.hTwoZIsoHOneQModZ` (`δ⁻¹`, the same `δ` as in the characterising
identity `ClassFieldTheory.finrec_nakayama_map_spec` of the Nakayama map) followed by Mathlib's
`groupCohomology.H1IsoOfIsTrivial` and `ℚ ⧸ span ℤ {1} = ℚ/ℤ`. -/
-- blueprint: thm:h2-int-hom
noncomputable def H2TrivialIntAddEquiv (G : Type) [Group G] [Finite G] :
    groupCohomology (Rep.trivial ℤ G ℤ) 2 ≃+ (Additive G →+ ClassFieldTheory.QModZ) :=
  (TateCohomology.hTwoZIsoHOneQModZ G ≪≫
      groupCohomology.H1IsoOfIsTrivial TateCohomology.QZMod).toLinearEquiv.toAddEquiv.trans
    (AddEquiv.addMonoidHomCongrRight
      (QuotientAddGroup.quotientAddEquivOfEq
        (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))))

/-- If `0 → X → Y → Z` is exact (as abelian groups), then `|Y|` divides `|X| * |Z|`. -/
private theorem natCard_dvd_of_exact {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (f : X →+ Y) (g : Y →+ Z) (hf : Function.Injective f)
    (hfg : f.range = g.ker) : Nat.card Y ∣ Nat.card X * Nat.card Z := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv, ← hfg,
    ← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv, mul_comm]
  exact mul_dvd_mul_left _ (AddSubgroup.card_addSubgroup_dvd_card _)

/-- For `N ≤ P ≤ G`, cohomology of `N` viewed as the subgroup `N.subgroupOf P` of `P` agrees
with cohomology of `N` as a subgroup of `G`. -/
private noncomputable def resSubgroupOfIso {G : Type} [Group G] (A : Rep ℤ G) {N P : Subgroup G}
    (h : N ≤ P) (n : ℕ) :
    groupCohomology (Rep.res (N.subgroupOf P).subtype (Rep.res P.subtype A)) n ≅
      groupCohomology (Rep.res N.subtype A) n :=
  groupCohomology.mapIso (Subgroup.subgroupOfEquivOfLe h) (LinearEquiv.refl ℤ _) (fun _ => rfl) n


/-- The `p`-group case of `natCard_H2_dvd_of_cyclic_layers`: for a `p`-subgroup `P ≤ G`,
`|H²(P, A)| ∣ |P|`, by induction on `|P|` using a normal subgroup `N` of index `p` and the
degree-2 inflation–restriction sequence `0 → H²(P/N, Aᴺ) → H²(P, A) → H²(N, A)`. -/
private theorem natCard_H2_dvd_of_isPGroup {G : Type} [Group G] [Finite G] (A : Rep ℤ G)
    (h1 : ∀ N : Subgroup G, Limits.IsZero (groupCohomology (Rep.res N.subtype A) 1))
    (h2 : ∀ (H N : Subgroup G) (_ : N ≤ H) [(N.subgroupOf H).Normal],
      IsCyclic (H ⧸ N.subgroupOf H) →
        Nat.card (groupCohomology
          (Rep.quotientToInvariants (Rep.res H.subtype A) (N.subgroupOf H)) 2) ∣
          N.relIndex H)
    (p : ℕ) [hp : Fact p.Prime] (P : Subgroup G) (hP : IsPGroup p P) :
    Nat.card (groupCohomology (Rep.res P.subtype A) 2) ∣ Nat.card P := by
  induction hm : Nat.card P using Nat.strong_induction_on generalizing P with
  | _ m ih =>
  subst hm
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  rcases k with _ | k
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (by simpa using hk)).1
    have hz := isZero_groupCohomology_succ_of_subsingleton (Rep.res P.subtype A) 1
    rw [Nat.card_eq_one_iff_unique.mpr ⟨(ModuleCat.isZero_iff_subsingleton.mp hz), ⟨0⟩⟩]
    exact one_dvd _
  obtain ⟨N₀, hN₀card⟩ := Sylow.exists_subgroup_card_pow_prime (G := P) p (n := k)
    (by rw [hk]; exact pow_dvd_pow p k.le_succ)
  have hnorm : Subgroup.normalizer (N₀ : Set P) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    refine Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _) ?_
    rw [hk]
    exact Sylow.prime_pow_dvd_card_normalizer (by rw [hk]) hN₀card
  have : N₀.Normal := Subgroup.normalizer_eq_top_iff.mp hnorm
  have hN₀ : N₀.index = p := by
    have := Subgroup.card_mul_index N₀
    rw [hN₀card, hk, pow_succ] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k) this
  obtain ⟨N, hNP, rfl⟩ : ∃ N : Subgroup G, N ≤ P ∧ N.subgroupOf P = N₀ :=
    ⟨N₀.map P.subtype, Subgroup.map_subtype_le N₀,
      Subgroup.comap_map_eq_self_of_injective P.subtype_injective N₀⟩
  have e := resSubgroupOfIso A hNP
  have hcardN : Nat.card N * p = Nat.card P := by
    rw [← hN₀, ← Subgroup.card_mul_index (N.subgroupOf P),
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNP).toEquiv]
  have hlt : Nat.card N < Nat.card P := by
    rw [← hcardN]
    exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt
  have hIH := ih (Nat.card N) hlt N (IsPGroup.to_le hP hNP) rfl
  have hcyc : IsCyclic (P ⧸ N.subgroupOf P) :=
    isCyclic_of_prime_card (p := p) (by rw [← Subgroup.index_eq_card, hN₀])
  have hq := h2 P N hNP hcyc
  have hvanish : ∀ i, 1 ≤ i → i ≤ 2 - 1 → Limits.IsZero (groupCohomology
      (Rep.res (N.subgroupOf P).subtype (Rep.res P.subtype A)) i) := by
    intro i hi1 hi2
    obtain rfl : i = 1 := by omega
    exact (h1 N).of_iso (e 1)
  have hmono := TateCohomology.infResComplexHigher_mono (Rep.res P.subtype A) (N.subgroupOf P) 2
    (by norm_num) hvanish
  have hex := TateCohomology.infResComplexHigher_exact (Rep.res P.subtype A) (N.subgroupOf P) 2
    (by norm_num) hvanish
  let f : groupCohomology (Rep.quotientToInvariants (Rep.res P.subtype A) (N.subgroupOf P)) 2 →+
      groupCohomology (Rep.res P.subtype A) 2 :=
    (TateCohomology.inf (Rep.res P.subtype A) (N.subgroupOf P) 2).hom.toAddMonoidHom
  let g : groupCohomology (Rep.res P.subtype A) 2 →+
      groupCohomology (Rep.res (N.subgroupOf P).subtype (Rep.res P.subtype A)) 2 :=
    (TateCohomology.res (Rep.res P.subtype A) (N.subgroupOf P) 2).hom.toAddMonoidHom
  have hf : Function.Injective f := (ModuleCat.mono_iff_injective _).mp hmono
  have hfg : f.range = g.ker := by
    have := hex.moduleCat_range_eq_ker
    ext x
    have hx := congrArg (x ∈ ·) this
    simp only [LinearMap.mem_range, LinearMap.mem_ker, eq_iff_iff] at hx
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    exact hx.trans Subtype.ext_iff
  have key := natCard_dvd_of_exact f g hf hfg
  rw [Nat.card_congr (e 2).toLinearEquiv.toEquiv] at key
  refine key.trans ?_
  rw [← hcardN, mul_comm (Nat.card N)]
  exact mul_dvd_mul (hq.trans (by rw [Subgroup.relIndex, hN₀])) hIH

/-- **An order bound from cyclic layers.** Let `G` be finite and `A` a `G`-module such that
(i) `H¹(N, A) = 0` for every subgroup `N ≤ G`, and (ii) for all subgroups `N ⊴ H ≤ G` with `H/N`
cyclic, `|H²(H/N, A^N)|` divides `[H : N]`. Then `|H²(G, A)|` divides `|G|` (in particular
`H²(G, A)` is finite). -/
-- blueprint: thm:card-h2-dvd-abstract
theorem natCard_H2_dvd_of_cyclic_layers {G : Type} [Group G] [Finite G] (A : Rep ℤ G)
    (h1 : ∀ N : Subgroup G, Limits.IsZero (groupCohomology (Rep.res N.subtype A) 1))
    (h2 : ∀ (H N : Subgroup G) (_ : N ≤ H) [(N.subgroupOf H).Normal],
      IsCyclic (H ⧸ N.subgroupOf H) →
        Nat.card (groupCohomology
          (Rep.quotientToInvariants (Rep.res H.subtype A) (N.subgroupOf H)) 2) ∣
          N.relIndex H) :
    Nat.card (groupCohomology A 2) ∣ Nat.card G := by
  classical
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  -- `|G|` kills `H²(G, A)`: `cor ∘ res = [G : 1]` and `H²(1, A) = 0`.
  have htors : ∀ x : groupCohomology A 2, Nat.card G • x = 0 := by
    intro x
    have hcr := TateCohomology.cor_res_apply_of_open A (⊥ : Subgroup G) 2 x
    have hz : (TateCohomology.res A (⊥ : Subgroup G) 2).hom x = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp
        (isZero_groupCohomology_succ_of_subsingleton (Rep.res (⊥ : Subgroup G).subtype A) 1)).elim
        _ _
    rw [hz, map_zero, Subgroup.index_bot] at hcr
    exact hcr.symm
  -- For each prime `p`, a Sylow `p`-subgroup `P`: `|H²(P, A)| ∣ |P|` and `res` is injective on
  -- the `p`-primary part (`cor ∘ res = [G : P]` is prime to `p`).
  have key : ∀ p : ℕ, p.Prime → ∃ P : Subgroup G,
      Nat.card (groupCohomology (Rep.res P.subtype A) 2) ∣ p ^ (Nat.card G).factorization p ∧
      ∀ x ∈ AddCommGroup.primaryComponent (groupCohomology A 2) p,
        (TateCohomology.res A P 2).hom x = 0 → x = 0 := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    refine ⟨P, ?_, TateCohomology.res_injOn_primaryComponent_of_open A p P P.not_dvd_index 2⟩
    rw [← P.card_eq_multiplicity]
    exact natCard_H2_dvd_of_isPGroup A h1 h2 p P P.isPGroup
  choose P hPcard hPinj using key
  have hfinC : ∀ p (hp : p.Prime), Finite (groupCohomology (Rep.res (P p hp).subtype A) 2) :=
    fun p hp => Nat.finite_of_card_ne_zero
      (ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp.ne_zero) (hPcard p hp))
  -- `H²(G, A)` embeds into `∏_{p ∣ |G|} H²(P_p, A)`, hence is finite.
  have hfin : Finite (groupCohomology A 2) := by
    let φ : groupCohomology A 2 → ∀ q : (Nat.card G).primeFactors,
        groupCohomology (Rep.res (P q (Nat.prime_of_mem_primeFactors q.property)).subtype A) 2 :=
      fun x q => (TateCohomology.res A _ 2).hom x
    have : ∀ q : (Nat.card G).primeFactors, Finite
        (groupCohomology (Rep.res (P q (Nat.prime_of_mem_primeFactors q.property)).subtype A) 2) :=
      fun q => hfinC _ _
    refine Finite.of_injective φ fun x y hxy => ?_
    rw [← sub_eq_zero]
    let K : AddSubgroup (groupCohomology A 2) := ⨅ q : (Nat.card G).primeFactors,
      (TateCohomology.res A (P q (Nat.prime_of_mem_primeFactors q.property))
          2).hom.toAddMonoidHom.ker
    have hxy' : x - y ∈ K := by
      refine AddSubgroup.mem_iInf.mpr fun q => ?_
      simp only [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe, map_sub, sub_eq_zero]
      exact congrFun hxy q
    have := TateCohomology.eq_zero_of_smul_eq_zero_of_primaryComponent_trivial (M := K)
      (Nat.card G) hn (fun q hq hqd z hz => ?_) (x := ⟨x - y, hxy'⟩)
      (Subtype.ext (htors _))
    · exact congrArg Subtype.val this
    · have hqm : q ∈ (Nat.card G).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hn⟩
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hz
      refine Subtype.ext (hPinj q hq z ?_ ?_)
      · exact AddCommGroup.mem_primaryComponent.mpr ⟨k, congrArg Subtype.val hk⟩
      · exact AddSubgroup.mem_iInf.mp z.property ⟨q, hqm⟩
  have hB0 : Nat.card (groupCohomology A 2) ≠ 0 := Nat.card_pos.ne'
  refine (Nat.factorization_prime_le_iff_dvd hB0 hn).mp fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  set Bp := AddCommGroup.primaryComponent (groupCohomology A 2) p with hBp
  -- `|B(p)|` divides `|H²(P, A)|`, which divides `p ^ v_p(|G|)`.
  have hBpdvd : Nat.card Bp ∣ p ^ (Nat.card G).factorization p := by
    refine dvd_trans ?_ (hPcard p hp)
    let r : Bp →+ groupCohomology (Rep.res (P p hp).subtype A) 2 :=
      (TateCohomology.res A (P p hp) 2).hom.toAddMonoidHom.comp Bp.subtype
    have hr : Function.Injective r := by
      rw [injective_iff_map_eq_zero]
      exact fun z hz => Subtype.ext (hPinj p hp z z.property hz)
    rw [Nat.card_congr (AddMonoidHom.ofInjective hr).toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  -- `p ∤ |B / B(p)|` (Cauchy).
  have hquot : ¬ p ∣ Nat.card (groupCohomology A 2 ⧸ Bp) := by
    intro hdvd
    obtain ⟨xbar, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
    induction xbar using QuotientAddGroup.induction_on with | H x => ?_
    have hpx : p • x ∈ Bp := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, ← hx,
        addOrderOf_nsmul_eq_zero]
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hpx
    have hxB : x ∈ Bp :=
      AddCommGroup.mem_primaryComponent.mpr ⟨k + 1, by rw [pow_succ', mul_nsmul, hk]⟩
    rw [(QuotientAddGroup.eq_zero_iff x).mpr hxB, addOrderOf_zero] at hx
    exact hp.one_lt.ne hx
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Bp,
    Nat.factorization_mul (Nat.card_pos.ne') (Nat.card_pos.ne'), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hquot, zero_add]
  calc (Nat.card Bp).factorization p ≤ (p ^ (Nat.card G).factorization p).factorization p :=
        (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (pow_ne_zero _ hp.ne_zero)).mpr hBpdvd p
    _ = (Nat.card G).factorization p := by simp [hp.factorization_self]

end groupCohomology
