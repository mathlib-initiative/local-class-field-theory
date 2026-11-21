/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.UnitsCohomology.Basic
public import LocalClassFieldTheory.GroupCohomology.OrderBound

/-!
# The unramified invariant map

For `L / K` unramified of degree `n`, the invariant map is the composite
`H²(G, Lˣ) → H²(G, ℤ) ≅ Hom(G, ℚ/ℤ) → (1/n)ℤ/ℤ`, the last map being evaluation at the
Frobenius `Frob_{L/K}`. Its values are CFT_clean's cyclic targets
`ClassFieldTheory.cyclicTarget n ⊆ ℚ/ℤ`.

## Main definitions

* `LocalField.invUnramified`: the unramified invariant map
  `inv_{L/K} : H²(Gal(L/K), Lˣ) ≃+ (1/n)ℤ/ℤ`.

## Main statements

* `LocalField.coe_invUnramified_apply`: the value of `inv_{L/K}(x)` in `ℚ/ℤ` is the character
  attached to `v_L(x)`, evaluated at `Frob_{L/K}`.
* `LocalField.invUnramified_galoisUnitsMap`: for `M / K` and `N / L` unramified with `M ⊆ N`,
  `inv_{N/L}(map_{M/K → N/L} x) = [L : K] · inv_{M/K}(x)`; in particular the unramified invariant
  map is compatible with inflation.

## Implementation notes

This file formalises blueprint chapter `chap:inv-unramified`.

## References

* J.-P. Serre, *Local Fields*, Chapter XI, §3 (the normalisation of the invariant map)

## Tags

local field, invariant map, unramified extension, Frobenius, Galois cohomology
-/

@[expose] public section

open CategoryTheory ValuativeRel Module ClassFieldTheory

namespace groupCohomology

/-- For `f : G' →* G` and a short complex `X` of `G`-modules, the cochain maps
`C^•(G, Xᵢ) → C^•(G', f^* Xᵢ)` induced by `f` assemble into a morphism of short complexes of
cochain complexes. -/
-- blueprint: thm:inv-unramified-map
noncomputable def cochainsMapShortComplexHom {G G' : Type} [Group G]
    [Group G'] (f : G' →* G) (X : ShortComplex (Rep ℤ G)) :
    X.map (groupCohomology.cochainsFunctor ℤ G) ⟶
      (X.map (Rep.resFunctor f)).map (groupCohomology.cochainsFunctor ℤ G') where
  τ₁ := groupCohomology.cochainsMap f (𝟙 (Rep.res f X.X₁))
  τ₂ := groupCohomology.cochainsMap f (𝟙 (Rep.res f X.X₂))
  τ₃ := groupCohomology.cochainsMap f (𝟙 (Rep.res f X.X₃))
  comm₁₂ := by
    ext n : 1
    apply ModuleCat.hom_ext
    ext x
    rfl
  comm₂₃ := by
    ext n : 1
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- The map on cohomology induced by a group homomorphism `f : G' →* G` commutes with the
connecting maps of a short exact sequence of `G`-modules and of its pullback along `f`. -/
-- blueprint: thm:inv-unramified-map
theorem map_comp_δ {G G' : Type} [Group G] [Group G']
    {X : ShortComplex (Rep ℤ G)} (hX : X.ShortExact) (f : G' →* G) (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.map f (𝟙 (Rep.res f X.X₃)) i ≫
        groupCohomology.δ ((Rep.shortExact_res f).2 hX) i j hij =
      groupCohomology.δ hX i j hij ≫ groupCohomology.map f (𝟙 (Rep.res f X.X₁)) j :=
  (HomologicalComplex.HomologySequence.δ_naturality
    (groupCohomology.cochainsMapShortComplexHom f X)
    (groupCohomology.map_cochainsFunctor_shortExact hX)
    (groupCohomology.map_cochainsFunctor_shortExact ((Rep.shortExact_res f).2 hX))
      i j hij).symm

/-- Naturality of `H²(G, ℤ) ≃+ Hom(G, ℚ/ℤ)` in the group: for `f : G' →* G`, the map
`H²(G, ℤ) → H²(G', ℤ)` induced by `f` corresponds to precomposition with `f`. -/
-- blueprint: thm:inv-unramified-map
theorem H2TrivialIntAddEquiv_map {G G' : Type} [Group G] [Finite G]
    [Group G'] [Finite G'] (f : G' →* G) (x : groupCohomology (Rep.trivial ℤ G ℤ) 2) :
    groupCohomology.H2TrivialIntAddEquiv G'
        ((groupCohomology.map f (𝟙 (Rep.trivial ℤ G' ℤ)) 2).hom x) =
      (groupCohomology.H2TrivialIntAddEquiv G x).comp f.toAdditive := by
  obtain ⟨y, rfl⟩ : ∃ y, (TateCohomology.hTwoZIsoHOneQModZ G).inv.hom y = x :=
    ⟨(TateCohomology.hTwoZIsoHOneQModZ G).hom.hom x, by simp⟩
  -- move `f` across the connecting map `δ : H¹(·, ℚ/ℤ) → H²(·, ℤ)`
  have h := congrArg (fun φ => φ.hom y)
    (groupCohomology.map_comp_δ (TateCohomology.qSES_shortExact G) f 1 2 rfl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [TateCohomology.hTwoZIsoHOneQModZ_inv]
  have h' : (groupCohomology.map f (𝟙 (Rep.trivial ℤ G' ℤ)) 2).hom
      ((groupCohomology.δ (TateCohomology.qSES_shortExact G) 1 2 rfl).hom y) =
      (groupCohomology.δ (TateCohomology.qSES_shortExact G') 1 2 rfl).hom
        ((groupCohomology.map f (𝟙 (TateCohomology.QZMod (G := G'))) 1).hom y) := h.symm
  rw [h']
  -- on `H¹(·, ℚ/ℤ) = Hom(·, ℚ/ℤ)`, the map induced by `f` is precomposition with `f`
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (groupCohomology.H1π _)).1 inferInstance y
  refine AddMonoidHom.ext fun g => ?_
  have key : ∀ (H : Type) [Group H] [Finite H]
      (z : groupCohomology (TateCohomology.QZMod (G := H)) 1) (g : Additive H),
      groupCohomology.H2TrivialIntAddEquiv H
          ((groupCohomology.δ (TateCohomology.qSES_shortExact H) 1 2 rfl).hom z) g =
        QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))
          ((groupCohomology.H1IsoOfIsTrivial TateCohomology.QZMod).hom.hom z g) := by
    intro H _ _ z g
    rw [← TateCohomology.hTwoZIsoHOneQModZ_inv]
    simp only [groupCohomology.H2TrivialIntAddEquiv, TateCohomology.qSES_X₃,
      TateCohomology.qSES_X₁, AddEquiv.trans_apply, AddEquiv.coe_mk,
      Iso.toLinearMap_toLinearEquiv, Iso.trans_hom, ModuleCat.hom_comp, AddHom.toFun_eq_coe,
      LinearMap.coe_toAddHom, LinearMap.coe_comp, LinearEquiv.invFun_eq_symm, Equiv.coe_fn_mk,
      Function.comp_apply, Iso.inv_hom_id_apply]
    rfl
  have e2 : (groupCohomology.map f (𝟙 (TateCohomology.QZMod (G := G'))) 1).hom
      ((groupCohomology.H1π _).hom c) = (groupCohomology.H1π _).hom
        (groupCohomology.mapCocycles₁ f (𝟙 (TateCohomology.QZMod (G := G'))) c) :=
    congrArg (fun φ => φ.hom c) (groupCohomology.H1π_comp_map
      (A := TateCohomology.QZMod (G := G)) f (𝟙 (TateCohomology.QZMod (G := G'))))
  have e3 : ∀ {H : Type} [Group H]
      (c' : groupCohomology.cocycles₁ (TateCohomology.QZMod (G := H))) (g : Additive H),
      (groupCohomology.H1IsoOfIsTrivial TateCohomology.QZMod).hom.hom
        ((groupCohomology.H1π _).hom c') g = c' g.toMul := fun c' g =>
    congrArg (fun φ => φ.hom c' g) (groupCohomology.H1π_comp_H1IsoOfIsTrivial_hom _)
  rw [AddMonoidHom.comp_apply, key, key, e2, e3, e3]
  rfl

/-- Multiplication by `n ∈ ℤ` on a `G`-module induces multiplication by `n` on cohomology. -/
-- blueprint: thm:inv-unramified-map
theorem map_id_zsmul_apply {G : Type} [Group G] {A : Rep ℤ G} (n : ℤ)
    (i : ℕ) (z : groupCohomology A i) :
    (groupCohomology.map (MonoidHom.id G) (n • 𝟙 A) i).hom z = n • z := by
  rw [← groupCohomology.functor_map, Functor.map_zsmul, CategoryTheory.Functor.map_id]
  rfl

end groupCohomology

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

/-- An element of `ℚ/ℤ` killed by `n ≠ 0` lies in `(1/n)ℤ/ℤ`. -/
-- blueprint: def:inv-unramified
private theorem mem_cyclicTarget_of_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) {x : QModZ}
    (hx : n • x = 0) : x ∈ cyclicTarget n := by
  induction x using QuotientAddGroup.induction_on with
  | H q =>
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rw [cyclicTarget, AddSubgroup.mem_zmultiples_iff]
  refine ⟨k, ?_⟩
  rw [cyclicGen, qmod, qmodHom, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_zsmul]
  congr 1
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
  rw [zsmul_eq_mul, hk]
  field_simp

/-- Every element of `(1/n)ℤ/ℤ` is killed by `n`. -/
-- blueprint: def:inv-unramified
private theorem nsmul_eq_zero_of_mem_cyclicTarget {n : ℕ} {x : QModZ} (hx : x ∈ cyclicTarget n) :
    n • x = 0 := by
  obtain ⟨k, rfl⟩ := hx
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [smul_comm, cyclicGen, qmod, qmodHom, QuotientAddGroup.mk'_apply,
      ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn),
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples 1), smul_zero]

/-- A homomorphism out of a cyclic group is determined by its value on a generator. -/
-- blueprint: def:inv-unramified
private theorem eq_of_apply_generator {G A : Type*} [Group G] [AddGroup A] {g : G}
    (hg : Subgroup.zpowers g = ⊤) {χ ψ : Additive G →+ A}
    (h : χ (Additive.ofMul g) = ψ (Additive.ofMul g)) : χ = ψ := by
  refine AddMonoidHom.ext fun σ => ?_
  obtain ⟨k, hk⟩ : σ.toMul ∈ Subgroup.zpowers g := hg ▸ Subgroup.mem_top _
  rw [← ofMul_toMul σ, ← hk]
  simp only [ofMul_zpow, map_zsmul, h]

/-- On a cyclic group of order `n` generated by `g`, any value `y` with `n • y = 0` is the value
at `g` of some homomorphism. -/
-- blueprint: def:inv-unramified
private theorem exists_apply_generator_eq {G A : Type*} [Group G] [AddCommGroup A] {g : G}
    (hg : Subgroup.zpowers g = ⊤) {n : ℕ} (hn : Nat.card G = n) {y : A} (hy : n • y = 0) :
    ∃ χ : Additive G →+ A, χ (Additive.ofMul g) = y := by
  have hg' : ∀ x : Additive G, x ∈ AddSubgroup.zmultiples (Additive.ofMul g) := fun x => by
    obtain ⟨k, hk⟩ : x.toMul ∈ Subgroup.zpowers g := hg ▸ Subgroup.mem_top _
    exact ⟨k, by rw [← ofMul_toMul x, ← hk, ofMul_zpow]⟩
  have hn' : Nat.card (Additive G) = n := hn
  refine ⟨(ZMod.lift n ⟨zmultiplesHom A y, by rw [zmultiplesHom_apply, natCast_zsmul, hy]⟩).comp
    (zmodAddEquivOfGenerator hg' hn').symm.toAddMonoidHom, ?_⟩
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    zmodAddEquivOfGenerator_symm_apply_generator, ← Int.cast_one, ZMod.lift_coe]
  simp

/-- For `L / K` unramified of degree `n`, a character `χ : Gal(L/K) → ℚ/ℤ` takes a value in
`(1/n)ℤ/ℤ` at `Frob_{L/K}` (which has order `n`). -/
-- blueprint: def:inv-unramified
theorem IsUnramified.apply_frobenius_mem_cyclicTarget (h : IsUnramified K L) [IsGalois K L]
    (χ : Additive Gal(L/K) →+ QModZ) :
    χ (Additive.ofMul (frobenius K L)) ∈ cyclicTarget (finrank K L) := by
  refine mem_cyclicTarget_of_nsmul_eq_zero finrank_pos.ne' ?_
  rw [← map_nsmul, ← ofMul_pow, ← h.orderOf_frobenius, pow_orderOf_eq_one, ofMul_one, map_zero]

/-- The **unramified invariant map**: for `L / K` unramified of degree `n`,
`inv_{L/K} : H²(Gal(L/K), Lˣ) ≃+ (1/n)ℤ/ℤ`, the composite of `v_L : H²(G, Lˣ) ≅ H²(G, ℤ)`
(`LocalField.IsUnramified.groupCohomologyUnitsIso`), `H²(G, ℤ) ≅ Hom(G, ℚ/ℤ)`
(`groupCohomology.H2TrivialIntAddEquiv`) and evaluation at `Frob_{L/K}`. -/
-- blueprint: def:inv-unramified
noncomputable def invUnramified (h : IsUnramified K L) :
    groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2 ≃+ cyclicTarget (finrank K L) :=
  haveI := h.isGalois
  -- bijective because `Frob_{L/K}` generates the cyclic group `Gal(L/K)` of order `n`
  AddEquiv.ofBijective
    (AddMonoidHom.codRestrict
      ((AddMonoidHom.eval (Additive.ofMul (frobenius K L))).comp
        ((groupCohomology.H2TrivialIntAddEquiv Gal(L/K)).toAddMonoidHom.comp
          (IsUnramified.groupCohomologyUnitsIso K L h 2 two_pos).hom.hom.toAddMonoidHom))
      (cyclicTarget (finrank K L)) fun x => h.apply_frobenius_mem_cyclicTarget K L
        (groupCohomology.H2TrivialIntAddEquiv Gal(L/K)
          ((IsUnramified.groupCohomologyUnitsIso K L h 2 two_pos).hom.hom x)))
    ⟨fun x y hxy => by
      have hχ := eq_of_apply_generator h.zpowers_frobenius
        (χ := groupCohomology.H2TrivialIntAddEquiv Gal(L/K)
          ((IsUnramified.groupCohomologyUnitsIso K L h 2 two_pos).hom.hom x))
        (ψ := groupCohomology.H2TrivialIntAddEquiv Gal(L/K)
          ((IsUnramified.groupCohomologyUnitsIso K L h 2 two_pos).hom.hom y))
        (congrArg Subtype.val hxy)
      exact (IsUnramified.groupCohomologyUnitsIso K L h 2 two_pos).toLinearEquiv.injective
        ((groupCohomology.H2TrivialIntAddEquiv Gal(L/K)).injective hχ),
    fun ⟨y, hy⟩ => by
      obtain ⟨χ, hχ⟩ := exists_apply_generator_eq h.zpowers_frobenius
        (IsGalois.card_aut_eq_finrank K L) (nsmul_eq_zero_of_mem_cyclicTarget hy)
      refine ⟨(IsUnramified.groupCohomologyUnitsIso K L h 2 two_pos).toLinearEquiv.symm
        ((groupCohomology.H2TrivialIntAddEquiv Gal(L/K)).symm χ), Subtype.ext ?_⟩
      exact (congrArg (fun z => groupCohomology.H2TrivialIntAddEquiv Gal(L/K) z
          (Additive.ofMul (frobenius K L)))
        ((IsUnramified.groupCohomologyUnitsIso K L h 2 two_pos).toLinearEquiv.apply_symm_apply
          _)).trans (by rw [AddEquiv.apply_symm_apply, hχ])⟩

/-- The value of `invUnramified` in `ℚ/ℤ`: evaluate the character attached to `v_L(x)` at
`Frob_{L/K}`. -/
-- blueprint: def:inv-unramified
theorem coe_invUnramified_apply (h : IsUnramified K L) [IsGalois K L]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    (invUnramified K L h x : QModZ) = groupCohomology.H2TrivialIntAddEquiv Gal(L/K)
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (unitsShortComplex K L).g).hom x)
      (Additive.ofMul (frobenius K L)) := rfl

variable {K L}
variable (M : Type) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M] [IsGalois K M]
variable (N : Type) [Field N] [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
  [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
  [ValuativeExtension L N] [FiniteDimensional L N]

include K L in
omit [FiniteDimensional K L] [IsGalois K M] in
/-- In the situation of `LocalField.invUnramified_galoisUnitsMap` (`M / K` and `N / L`
unramified, `M ⊆ N` over `K`), `v_N(x) = e(L / K) v_M(x)` for `x ∈ Mˣ`: units of `𝒪[M]` stay
units in `𝒪[N]`, and a uniformiser `π` of `K` (a uniformiser of `M`) has
`v_N(π) = e(N / L) e(L / K) = e(L / K)`. -/
-- blueprint: thm:inv-unramified-map
theorem addVal_units_map_algebraMap_of_isUnramified (hM : IsUnramified K M)
    (hN : IsUnramified L N) (m : Additive Mˣ) :
    addVal N ((Units.map (algebraMap M N : M →* N)).toAdditive m) =
      ramificationIdx K L * addVal M m := by
  have hu : ∀ u : Additive 𝒪[M]ˣ, addVal N ((Units.map (algebraMap M N : M →* N)).toAdditive
      ((Units.map (𝒪[M].subtype : 𝒪[M] →* M)).toAdditive u)) = 0 := by
    intro u
    let w : 𝒪[N]ˣ :=
      ⟨⟨algebraMap M N (u.toMul : 𝒪[M]),
          algebraMap_mem_integer_of_mem_integer (K := K) (L := L) M N (u.toMul : 𝒪[M]).property⟩,
        ⟨algebraMap M N ((u.toMul⁻¹ : 𝒪[M]ˣ) : 𝒪[M]),
          algebraMap_mem_integer_of_mem_integer (K := K) (L := L) M N
            ((u.toMul⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).property⟩,
        Subtype.ext (by simp [← map_mul, ← MulMemClass.coe_mul, ← Units.val_mul]),
        Subtype.ext (by simp [← map_mul, ← MulMemClass.coe_mul, ← Units.val_mul])⟩
    rw [← AddMonoidHom.mem_ker, ker_addVal]
    exact ⟨w, Units.ext rfl⟩
  have hπ : addVal N ((Units.map (algebraMap M N : M →* N)).toAdditive
      (Additive.ofMul (Units.map (algebraMap K M : K →* M) (uniformizerUnit K)))) =
      ramificationIdx K L := by
    have : Units.map (algebraMap M N : M →* N)
        (Units.map (algebraMap K M : K →* M) (uniformizerUnit K)) =
        Units.map (algebraMap L N : L →* N)
          (Units.map (algebraMap K L : K →* L) (uniformizerUnit K)) := by
      ext
      simp [← IsScalarTower.algebraMap_apply]
    rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul, this, addVal_algebraMap,
      addVal_algebraMap, addVal_uniformizerUnit,
      (isUnramified_iff_ramificationIdx_eq_one L N).mp hN]
    simp
  -- `m = u π^{v_M(m)}` with `u ∈ 𝒪[M]ˣ`
  have hm : m = unitsSplitAux K M m + addVal M m •
      Additive.ofMul (Units.map (algebraMap K M : K →* M) (uniformizerUnit K)) := by
    simp [unitsSplitAux]
  obtain ⟨u, hu'⟩ := hM.unitsSplitAux_mem K M m
  rw [hm, map_add, map_add, map_zsmul, map_zsmul, ← hu', hu, hπ, map_add, map_zsmul,
    addVal_units_map_integer_subtype, hM.addVal_uniformizerUnit K M]
  simp [mul_comm]

/-- **Unramified invariants under change of layer.** Let `L / K` be finite and let `M / K`,
`N / L` be unramified with `M ⊆ N` compatibly over `K`. Then for `x ∈ H²(Gal(M/K), Mˣ)`,
`inv_{N/L}(map_{M/K → N/L} x) = [L : K] · inv_{M/K}(x)` in `ℚ/ℤ`. In particular (`L = K`) the
unramified invariant map is compatible with inflation, and (`M = N`)
`inv_{N/L} ∘ res = [L : K] · inv_{N/K}`. -/
-- blueprint: thm:inv-unramified-map
theorem invUnramified_galoisUnitsMap (hM : IsUnramified K M) (hN : IsUnramified L N)
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K M) 2) :
    (invUnramified L N hN ((groupCohomology.galoisUnitsMap K L M N 2).hom x) : QModZ) =
      finrank K L • (invUnramified K M hM x : QModZ) := by
  have := hN.isGalois
  let r := groupCohomology.galoisRestrictHom K L M N
  let e : ℤ := (ramificationIdx K L : ℤ)
  let φ : Rep.res r (Rep.ofAlgebraAutOnUnits K M) ⟶ Rep.ofAlgebraAutOnUnits L N :=
    Rep.ofHom
      { toLinearMap := (Units.map (algebraMap M N : M →* N)).toAdditive.toIntLinearMap
        isIntertwining' := fun σ => by
          ext x
          exact AlgEquiv.restrictNormal_commutes _ _ _ }
  let vM : Rep.ofAlgebraAutOnUnits K M ⟶ Rep.trivial ℤ Gal(M/K) ℤ := (unitsShortComplex K M).g
  let vN : Rep.ofAlgebraAutOnUnits L N ⟶ Rep.trivial ℤ Gal(N/L) ℤ := (unitsShortComplex L N).g
  let ψ : Rep.res r (Rep.trivial ℤ Gal(M/K) ℤ) ⟶ Rep.trivial ℤ Gal(N/L) ℤ :=
    e • 𝟙 (Rep.trivial ℤ Gal(N/L) ℤ)
  -- `v_N ∘ (Mˣ ↪ Nˣ) = e(L/K) · v_M`, so `v_N* ∘ map = e(L/K) · (res_ℤ ∘ v_M*)`
  have h1 := (groupCohomology.map_comp r (MonoidHom.id _) φ vN 2).symm
  have h2 := (groupCohomology.map_comp (A := Rep.ofAlgebraAutOnUnits K M) (MonoidHom.id _) r
    vM ψ 2).symm
  have hmor : groupCohomology.map r φ 2 ≫ groupCohomology.map (MonoidHom.id _) vN 2 =
      groupCohomology.map (MonoidHom.id _) vM 2 ≫ groupCohomology.map r ψ 2 := by
    refine h1.trans ((groupCohomology.map_congr rfl ?_ 2).trans h2.symm)
    ext m
    exact (addVal_units_map_algebraMap_of_isUnramified (K := K) (L := L) M N hM hN m).trans rfl
  have hx : ((groupCohomology.functor ℤ Gal(N/L) 2).map (unitsShortComplex L N).g).hom
      ((groupCohomology.galoisUnitsMap K L M N 2).hom x) =
      (groupCohomology.map r ψ 2).hom ((groupCohomology.map (MonoidHom.id _) vM 2).hom x) :=
    congrArg (fun f => f.hom x) hmor
  have hψ : ∀ z, (groupCohomology.map r ψ 2).hom z =
      e • (groupCohomology.map r (𝟙 (Rep.trivial ℤ Gal(N/L) ℤ)) 2).hom z := by
    intro z
    have h4 := groupCohomology.map_comp (A := Rep.trivial ℤ Gal(M/K) ℤ)
      (B := Rep.trivial ℤ Gal(N/L) ℤ) (C := Rep.trivial ℤ Gal(N/L) ℤ) r (MonoidHom.id _)
      (𝟙 (Rep.trivial ℤ Gal(N/L) ℤ)) (e • 𝟙 (Rep.trivial ℤ Gal(N/L) ℤ)) 2
    have h5 : groupCohomology.map r ψ 2 = groupCohomology.map (r.comp (MonoidHom.id _))
        ((Rep.resFunctor (MonoidHom.id _)).map (𝟙 (Rep.trivial ℤ Gal(N/L) ℤ)) ≫
          (e • 𝟙 (Rep.trivial ℤ Gal(N/L) ℤ))) 2 :=
      groupCohomology.map_congr rfl rfl 2
    exact (congrArg (fun f => f.hom z) (h5.trans h4)).trans
      (groupCohomology.map_id_zsmul_apply e 2 _)
  -- `H²(·, ℤ) ≅ Hom(·, ℚ/ℤ)` turns `res_ℤ` into precomposition with `Gal(N/L) → Gal(M/K)`, and
  -- `Frob_{N/L}|_M = Frob_{M/K} ^ f(L/K)`; finally `e(L/K) f(L/K) = [L : K]`
  rw [coe_invUnramified_apply, coe_invUnramified_apply, hx, hψ, map_zsmul,
    AddMonoidHom.smul_apply, groupCohomology.H2TrivialIntAddEquiv_map,
    AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    show r (frobenius L N) = frobenius K M ^ inertiaDeg K L from frobenius_restrict M N hM hN,
    ofMul_pow, map_nsmul, ← ramificationIdx_mul_inertiaDeg K L, mul_smul]
  exact natCast_zsmul _ _

end LocalField
