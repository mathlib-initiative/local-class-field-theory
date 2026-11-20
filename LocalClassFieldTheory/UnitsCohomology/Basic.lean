/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Unramified.Basic
public import LocalClassFieldTheory.GroupCohomology.Filtration
public import LocalClassFieldTheory.GroupCohomology.Galois

/-!
# Units are cohomologically trivial in unramified extensions

For `L / K` a finite extension of local fields, `𝒪[L]ˣ` is a `Gal(L/K)`-module and
`0 → 𝒪[L]ˣ → Lˣ → ℤ → 0` is a short exact sequence of `Gal(L/K)`-modules. For `L / K` unramified
the sequence splits, the unit filtration has graded pieces `ℓˣ` and `ℓ`, and `𝒪[L]ˣ` is
Tate-trivial. Consequently `Hⁿ(G, Lˣ) ≅ Hⁿ(G, ℤ)` for `n ≥ 1`, and every unit of `𝒪[K]` is the
norm of a unit of `𝒪[L]`.

## Main definitions

* `LocalField.integerUnitsRep`: the `Gal(L/K)`-module `𝒪[L]ˣ`, written additively.
* `LocalField.unitsShortComplex`: the valuation sequence `0 → 𝒪[L]ˣ → Lˣ → ℤ → 0`.
* `LocalField.unitsFiltration`: the unit filtration, `U_L^{(0)} = 𝒪[L]ˣ` and
  `U_L^{(i)} = 1 + 𝓂[L]ⁱ` for `i ≥ 1`.
* `LocalField.uniformizerUnit`: a chosen uniformiser `π` of `K`, as a unit of `K`.
* `LocalField.unitPart`: the unit part `y ↦ y π^{-v_K(y)}`, a homomorphism `Kˣ →* 𝒪[K]ˣ`.
* `LocalField.IsUnramified.unitsRepIsoBiprod`: for `L / K` unramified, `Lˣ ≅ 𝒪[L]ˣ ⊕ ℤ` as
  `Gal(L/K)`-modules, `x ↦ (x π^{-v_L(x)}, v_L(x))`.
* `LocalField.IsUnramified.unitsFiltrationGradedZeroIso`,
  `LocalField.IsUnramified.unitsFiltrationGradedSuccIso`: for `L / K` unramified,
  `U_L^{(0)} / U_L^{(1)} ≅ ℓˣ` and `U_L^{(i)} / U_L^{(i+1)} ≅ ℓ` for `i ≥ 1`, compatibly with
  `Gal(L/K) ≅ Gal(ℓ/k)`.
* `LocalField.IsUnramified.groupCohomologyUnitsIso`: for `L / K` unramified and `n ≥ 1`,
  `Hⁿ(Gal(L/K), Lˣ) ≅ Hⁿ(Gal(L/K), ℤ)`, induced by `v_L`.

## Main statements

* `LocalField.unitsShortComplex_shortExact`: the valuation sequence is short exact.
* `groupCohomology.tateTrivial_of_isComplete_filtration`: a module with a complete and separated
  filtration whose graded pieces are Tate-trivial is Tate-trivial.
* `LocalField.IsUnramified.tateTrivial_integerUnits`: for `L / K` unramified, `𝒪[L]ˣ` is
  Tate-trivial.
* `LocalField.IsUnramified.norm_units_surjective`: for `L / K` unramified,
  `N_{L/K}(𝒪[L]ˣ) = 𝒪[K]ˣ`.

## Implementation notes

The splitting and the graded pieces use the uniformiser `π = LocalField.uniformizerUnit K` of the
base field. For `L / K` unramified it is a uniformiser of `L`, and it is fixed by `Gal(L/K)`,
which makes `x ↦ x π^{-v_L(x)}` and `1 + πⁱ a ↦ ā` equivariant.

This file formalises blueprint chapter `chap:units`.

## References

* J.-P. Serre, *Local Fields*, Chapter XII, §3

## Tags

local field, units, unit filtration, Tate cohomology, cohomologically trivial, unramified
extension
-/

@[expose] public section

open CategoryTheory ValuativeRel Module

namespace Rep

/-- The underlying additive group of `Rep.ofAlgebraAut R S` is `S` (the identity map; compare
Mathlib's `Rep.toAdditive` for `Rep.ofMulDistribMulAction`). -/
-- blueprint: thm:units-filtration-graded
def ofAlgebraAutAddEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    Rep.ofAlgebraAut R S ≃+ S :=
  AddEquiv.refl _

/-- `S ≃ₐ[R] S` acts on `Rep.ofAlgebraAut R S` by evaluation. -/
-- blueprint: thm:units-filtration-graded
theorem ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm (R S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] (g : S ≃ₐ[R] S) (x : S) :
    (Rep.ofAlgebraAut R S).ρ g ((Rep.ofAlgebraAutAddEquiv R S).symm x) =
      (Rep.ofAlgebraAutAddEquiv R S).symm (g x) :=
  rfl

end Rep

namespace groupCohomology

/-- **Tate-triviality from a complete filtration.** Let `G` be finite and `M` a `G`-module with a
decreasing filtration `F` by subrepresentations, `F 0 = ⊤`, which is separated and complete. If
every graded piece `Fᵢ / Fᵢ₊₁` is Tate-trivial, then so is `M`: for each subgroup `H` the filtration
restricts to `H`, so `Hⁿ(H, M) = 0` for `n ≥ 1` by
`groupCohomology.isZero_of_isComplete_filtration`, and the vanishing criterion
`groupCohomology.tateTrivial_of_groupCohomology_vanishing` concludes. -/
-- blueprint: thm:exists-tateTrivial-units-subgroup
theorem tateTrivial_of_isComplete_filtration {G : Type} [Group G]
    [Finite G] (M : Rep ℤ G)
    (F : ℕ → Subrepresentation M.ρ) (hF0 : F 0 = ⊤) (hF : Antitone F)
    (hsep : ∀ x : M, (∀ i, x ∈ F i) → x = 0)
    (hcomplete : ∀ f : ℕ → M, (∀ {i j}, i ≤ j → f j - f i ∈ F i) →
      ∃ x : M, ∀ i, f i - x ∈ F i)
    (hgr : ∀ i, groupCohomology.TateTrivial ((F i).subquotientRep (F (i + 1)))) :
    groupCohomology.TateTrivial M := by
  refine groupCohomology.tateTrivial_of_groupCohomology_vanishing M fun H n hn => ?_
  let FH : ℕ → Subrepresentation (Rep.res H.subtype M).ρ := fun i =>
    ⟨(F i).toSubmodule, fun h _ hv => (F i).apply_mem_toSubmodule h hv⟩
  have : NeZero n := ⟨hn.ne'⟩
  refine groupCohomology.isZero_of_isComplete_filtration (Rep.res H.subtype M) FH ?_ ?_ hsep
    hcomplete n hn fun i => ?_
  · exact Subrepresentation.toSubmodule_injective
      ((congrArg Subrepresentation.toSubmodule hF0).trans rfl)
  · intro i j hij
    exact hF hij
  · have := hgr i H n
    exact this.of_iso (TateCohomology.tateCohomologyIsoGroupCohomology _ n).symm

/-- If `A` is Tate-trivial and `f : H →* G` is injective, then `Hⁿ(H, A) = 0` for `n ≥ 1`
(`H ≅ f(H)` is a subgroup of `G`). -/
-- blueprint: thm:units-cohomologically-trivial
theorem TateTrivial.isZero_groupCohomology_res {G : Type} [Group G]
    [Finite G] {A : Rep ℤ G} (hA : groupCohomology.TateTrivial A) {H : Type} [Group H]
    (f : H →* G) (hf : Function.Injective f) (n : ℕ) (hn : 0 < n) :
    Limits.IsZero (groupCohomology (Rep.res f A) n) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := (hA f.range n).of_iso
    (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res f.range.subtype A) n).symm
  exact h.of_iso (groupCohomology.mapIso (MonoidHom.ofInjective hf) (LinearEquiv.refl ℤ _)
    (fun _ => rfl) n)

/-- Tate-triviality is transported along an injective group homomorphism `f : G →* G'` and an
isomorphism `A ≅ f^* B`: if `B` is Tate-trivial, so is `A`. -/
-- blueprint: thm:units-cohomologically-trivial
theorem TateTrivial.of_iso_res {G G' : Type} [Group G] [Finite G]
    [Group G'] [Finite G'] {B : Rep ℤ G'} (hB : groupCohomology.TateTrivial B) (f : G →* G')
    (hf : Function.Injective f) {A : Rep ℤ G} (e : A ≅ Rep.res f B) :
    groupCohomology.TateTrivial A :=
  groupCohomology.tateTrivial_of_groupCohomology_vanishing A fun H n hn =>
    (hB.isZero_groupCohomology_res (f.comp H.subtype) (hf.comp Subtype.val_injective) n hn).of_iso
      ((groupCohomology.functor ℤ H n).mapIso ((Rep.resFunctor H.subtype).mapIso e))

end groupCohomology

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- The Galois module of units: `𝒪[L]ˣ`, written additively, with its `Gal(L/K)`-action, as an
object of `Rep ℤ Gal(L/K)`. -/
-- blueprint: def:integer-units-rep
noncomputable abbrev integerUnitsRep : Rep ℤ Gal(L/K) :=
  @Rep.ofMulDistribMulAction Gal(L/K) 𝒪[L]ˣ _ _ Units.mulDistribMulActionRight

/-- `σ ∈ Gal(L/K)` acts on a unit `x` of `LocalField.integerUnitsRep` by `x ↦ σ • x`. -/
-- blueprint: def:integer-units-rep
theorem coe_toMul_integerUnitsRep_ρ_apply (σ : Gal(L/K)) (x : integerUnitsRep K L) :
    (((@Additive.toMul 𝒪[L]ˣ) ((integerUnitsRep K L).ρ σ x) : 𝒪[L]ˣ) : 𝒪[L]) =
      σ • (((@Additive.toMul 𝒪[L]ˣ) x : 𝒪[L]ˣ) : 𝒪[L]) :=
  rfl

/-- The norm of `LocalField.integerUnitsRep`: `N_G x = ∏_{σ ∈ Gal(L/K)} σ • x`. -/
-- blueprint: def:integer-units-rep
theorem coe_toMul_integerUnitsRep_norm [Fintype Gal(L/K)] (x : integerUnitsRep K L) :
    (((@Additive.toMul 𝒪[L]ˣ) ((integerUnitsRep K L).ρ.norm x) : 𝒪[L]ˣ) : 𝒪[L]) =
      ∏ σ : Gal(L/K), σ • (((@Additive.toMul 𝒪[L]ˣ) x : 𝒪[L]ˣ) : 𝒪[L]) := by
  let : MulDistribMulAction Gal(L/K) 𝒪[L]ˣ := Units.mulDistribMulActionRight
  simp only [← Units.coe_smul, ← Units.coe_prod]
  exact congrArg Units.val
    (Representation.norm_ofMulDistribMulAction_eq (G := Gal(L/K)) (M := 𝒪[L]ˣ) x)

/-- `Gal(L/K)` preserves the powers of the maximal ideal: `x ∈ 𝓂[L]ⁱ → σ x ∈ 𝓂[L]ⁱ`. -/
-- blueprint: def:units-filtration
theorem smul_mem_maximalIdeal_pow (σ : Gal(L/K)) {x : 𝒪[L]} {i : ℕ} (hx : x ∈ 𝓂[L] ^ i) :
    σ • x ∈ 𝓂[L] ^ i := by
  have h := Ideal.mem_map_of_mem (MulSemiringAction.toRingHom Gal(L/K) 𝒪[L] σ) hx
  rwa [Ideal.map_pow, IsLocalRing.map_maximalIdeal_of_surjective _
    fun y => ⟨σ⁻¹ • y, smul_inv_smul σ y⟩] at h

/-- A unit `u` maps to `1` in `(R ⧸ I)ˣ` iff `u - 1 ∈ I`. -/
-- blueprint: def:units-filtration
theorem _root_.Ideal.Quotient.units_map_mk_eq_one_iff {R : Type*} [CommRing R] (I : Ideal R)
    (u : Rˣ) : Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) u = 1 ↔ (u : R) - 1 ∈ I := by
  rw [Units.ext_iff, Units.coe_map, Units.val_one, MonoidHom.coe_ofClass,
    ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]

/-- The unit filtration `U_L^{(i)} = ker(𝒪[L]ˣ → (𝒪[L] / 𝓂[L]ⁱ)ˣ)`, i.e. `U_L^{(0)} = 𝒪[L]ˣ`
and `U_L^{(i)} = 1 + 𝓂[L]ⁱ` for `i ≥ 1`: a decreasing filtration of `𝒪[L]ˣ` by
`Gal(L/K)`-stable subgroups. -/
-- blueprint: def:units-filtration
noncomputable def unitsFiltration (i : ℕ) : Subrepresentation (integerUnitsRep K L).ρ where
  toSubmodule := (Subgroup.toAddSubgroup
    (Units.map (Ideal.Quotient.mk (𝓂[L] ^ i) : 𝒪[L] →* 𝒪[L] ⧸ 𝓂[L] ^ i)).ker).toIntSubmodule
  apply_mem_toSubmodule σ u hu := by
    have key : ∀ v w : 𝒪[L]ˣ, (w : 𝒪[L]) = σ • (v : 𝒪[L]) →
        Units.map (Ideal.Quotient.mk (𝓂[L] ^ i) : 𝒪[L] →* 𝒪[L] ⧸ 𝓂[L] ^ i) v = 1 →
        Units.map (Ideal.Quotient.mk (𝓂[L] ^ i) : 𝒪[L] →* 𝒪[L] ⧸ 𝓂[L] ^ i) w = 1 := by
      intro v w hw hv
      rw [Ideal.Quotient.units_map_mk_eq_one_iff] at hv ⊢
      rw [hw, ← smul_one σ, ← smul_sub]
      exact smul_mem_maximalIdeal_pow K L σ hv
    exact key _ _ rfl hu

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- Every `σ ∈ Gal(L/K)` preserves the discrete valuation of `𝒪[L]`: `σ` acts on `𝒪[L]` by a ring
automorphism, which maps irreducibles to irreducibles and units to units. -/
-- blueprint: thm:valuation-ses
theorem dvrAddVal_smul (σ : Gal(L/K)) (a : 𝒪[L]) :
    IsDiscreteValuationRing.addVal 𝒪[L] (σ • a) = IsDiscreteValuationRing.addVal 𝒪[L] a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [smul_zero]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hσϖ : Irreducible (σ • ϖ) :=
    (MulEquiv.irreducible_iff (MulSemiringAction.toRingEquiv Gal(L/K) 𝒪[L] σ)).mpr hϖ
  rw [IsDiscreteValuationRing.addVal_def _ u hϖ n rfl,
    IsDiscreteValuationRing.addVal_def _ (Units.map (MulDistribMulAction.toMonoidHom 𝒪[L] σ) u)
      hσϖ n (by rw [smul_mul', smul_pow']; rfl)]

/-- The normalised valuation is `Gal(L/K)`-invariant: `v_L(σ x) = v_L(x)`. -/
-- blueprint: thm:valuation-ses
theorem addVal_algEquiv (σ : Gal(L/K)) (x : Lˣ) :
    addVal L (Additive.ofMul (Units.map (σ : L →* L) x)) = addVal L (Additive.ofMul x) := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝒪[L]) (x : L)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← hab, map_zero, zero_div])
  have hσ : ((σ • a : 𝒪[L]) : L) / ((σ • b : 𝒪[L]) : L) = Units.map (σ : L →* L) x := by
    rw [Units.coe_map, ← hab, MonoidHom.coe_ofClass, map_div₀]
    rfl
  rw [addVal_div L ha0 hb0 x hab, addVal_div L ((smul_ne_zero_iff_ne σ).mpr ha0)
    ((smul_ne_zero_iff_ne σ).mpr hb0) _ hσ, dvrAddVal_smul K L, dvrAddVal_smul K L]

/-- The valuation sequence `0 → 𝒪[L]ˣ → Lˣ → ℤ → 0` of `Gal(L/K)`-modules (`ℤ` with trivial
action): the first map is the inclusion of units, the second the normalised valuation `v_L`. -/
-- blueprint: thm:valuation-ses
noncomputable def unitsShortComplex : ShortComplex (Rep ℤ Gal(L/K)) where
  X₁ := integerUnitsRep K L
  X₂ := Rep.ofAlgebraAutOnUnits K L
  X₃ := Rep.trivial ℤ Gal(L/K) ℤ
  f := Rep.ofHom
    { toLinearMap := (Units.map (𝒪[L].subtype : 𝒪[L] →* L)).toAdditive.toIntLinearMap
      isIntertwining' := fun _ => rfl }
  g := Rep.ofHom
    { toLinearMap := (addVal L).toIntLinearMap
      isIntertwining' := fun σ => by
        ext x
        exact addVal_algEquiv K L σ x.toMul }
  zero := by
    ext x
    have hx : Additive.ofMul (Units.map (𝒪[L].subtype : 𝒪[L] →* L) x.toMul) ∈ (addVal L).ker := by
      rw [ker_addVal]
      exact ⟨x.toMul, rfl⟩
    exact hx

/-- The valuation sequence is short exact. -/
-- blueprint: thm:valuation-ses
theorem unitsShortComplex_shortExact : (unitsShortComplex K L).ShortExact where
  exact := by
    apply (forget₂ (Rep ℤ Gal(L/K)) (ModuleCat ℤ)).reflects_exact_of_faithful
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : x ∈ (addVal L).ker := hx
    rw [ker_addVal] at hx'
    obtain ⟨u, hu⟩ := hx'
    exact ⟨Additive.ofMul u, hu⟩
  mono_f := by
    rw [Rep.mono_iff_injective]
    intro a b h
    apply Additive.toMul.injective
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun y : Additive Lˣ => ((y.toMul : Lˣ) : L)) h
  epi_g := by
    rw [Rep.epi_iff_surjective]
    exact addVal_surjective L

/-- A uniformiser of `K`, as a unit of `K`: a chosen irreducible element of `𝒪[K]`. -/
-- blueprint: thm:units-split
noncomputable def uniformizerUnit (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Kˣ :=
  Units.mk0 ((IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose : K)
    (by simpa using (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec.ne_zero)

/-- The chosen uniformiser has valuation one: `v_K(π) = 1`. -/
-- blueprint: thm:units-split
theorem addVal_uniformizerUnit : addVal K (Additive.ofMul (uniformizerUnit K)) = 1 := by
  have hϖ := (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec
  have h1 := addVal_integer K _ hϖ.ne_zero
  rw [IsDiscreteValuationRing.addVal_uniformizer hϖ] at h1
  exact h1

/-- The unit part `y ↦ y π^{-v_K(y)}` of `Kˣ` (`π` the chosen uniformiser
`LocalField.uniformizerUnit`), a homomorphism `Kˣ →* 𝒪[K]ˣ`: `v_K(y π^{-v_K(y)}) = 0`, so
`y π^{-v_K(y)}` is a unit of `𝒪[K]` (`LocalField.ker_addVal`). It is the base-field analogue of
`LocalField.IsUnramified.unitsRetraction`. -/
-- blueprint: thm:units-split
noncomputable def unitPart : Kˣ →* 𝒪[K]ˣ :=
  (MonoidHom.ofInjective (f := Units.map (𝒪[K].subtype : 𝒪[K] →* K))
      (Units.map_injective Subtype.val_injective)).symm.toMonoidHom.comp <|
    (MonoidHom.mk' (fun y => y * uniformizerUnit K ^ (-addVal K (Additive.ofMul y)))
      fun a b => by simp only [ofMul_mul, map_add, neg_add, zpow_add, mul_mul_mul_comm]).codRestrict
      _ fun y => by
        have h : Additive.ofMul (y * uniformizerUnit K ^ (-addVal K (Additive.ofMul y))) ∈
            (addVal K).ker := by
          rw [AddMonoidHom.mem_ker, ofMul_mul, map_add, ofMul_zpow, map_zsmul,
            addVal_uniformizerUnit, smul_eq_mul, mul_one, add_neg_cancel]
        rwa [ker_addVal] at h

/-- `LocalField.unitPart` followed by the inclusion `𝒪[K]ˣ → Kˣ` is `y ↦ y π^{-v_K(y)}`. -/
-- blueprint: thm:units-split
theorem units_map_unitPart (y : Kˣ) :
    Units.map (𝒪[K].subtype : 𝒪[K] →* K) (unitPart K y) =
      y * uniformizerUnit K ^ (-addVal K (Additive.ofMul y)) :=
  MonoidHom.apply_ofInjective_symm (Units.map_injective Subtype.val_injective) _

/-- If `v_K(y) = 0`, then `y` is its own unit part: `y ∈ 𝒪[K]ˣ`. -/
-- blueprint: thm:units-split
theorem units_map_unitPart_of_addVal_eq_zero {y : Kˣ} (hy : addVal K (Additive.ofMul y) = 0) :
    Units.map (𝒪[K].subtype : 𝒪[K] →* K) (unitPart K y) = y := by
  rw [units_map_unitPart, hy, neg_zero, zpow_zero, mul_one]

/-- Every `y ∈ Kˣ` is its unit part times a power of the chosen uniformiser:
`y = (y π^{-v_K(y)}) π^{v_K(y)}`. -/
-- blueprint: thm:units-split
theorem units_map_unitPart_mul_zpow_addVal (y : Kˣ) :
    Units.map (𝒪[K].subtype : 𝒪[K] →* K) (unitPart K y) *
      uniformizerUnit K ^ addVal K (Additive.ofMul y) = y := by
  rw [units_map_unitPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- `LocalField.unitPart` is a retraction of the inclusion `𝒪[K]ˣ → Kˣ`. -/
-- blueprint: thm:units-split
theorem unitPart_units_map (u : 𝒪[K]ˣ) :
    unitPart K (Units.map (𝒪[K].subtype : 𝒪[K] →* K) u) = u :=
  Units.map_injective (f := (𝒪[K].subtype : 𝒪[K] →* K)) Subtype.val_injective <|
    units_map_unitPart_of_addVal_eq_zero K <| AddMonoidHom.mem_ker.1 <| (ker_addVal K).ge ⟨u, rfl⟩

/-- `v(x) = v(π) ^ v_K(x)` for `x ∈ Kˣ`: `x π^{-v_K(x)}` is a unit of `𝒪_K`. -/
-- blueprint: def:artin-schreier-filtrations
theorem valuation_eq_zpow_addVal (x : Kˣ) :
    valuation K (x : K) = valuation K (uniformizerUnit K : K) ^ addVal K (Additive.ofMul x) := by
  have hu : valuation K ((Units.map (𝒪[K].subtype : 𝒪[K] →* K) (unitPart K x) : Kˣ) : K) = 1 :=
    (Valuation.integer.integers _).valuation_unit (unitPart K x)
  conv_lhs => rw [← units_map_unitPart_mul_zpow_addVal K x]
  rw [Units.val_mul, map_mul, hu, one_mul, Units.val_zpow_eq_zpow_val, map_zpow₀]

/-- For `L / K` unramified, a uniformiser of `K` stays a uniformiser of `L`: `v_L(π) = 1`. -/
-- blueprint: thm:units-split
theorem IsUnramified.addVal_uniformizerUnit (h : IsUnramified K L) :
    addVal L (Additive.ofMul (Units.map (algebraMap K L : K →* L) (uniformizerUnit K))) = 1 := by
  rw [addVal_algebraMap, LocalField.addVal_uniformizerUnit,
    (isUnramified_iff_ramificationIdx_eq_one K L).mp h]
  rfl

omit [ValuativeRel L] [ValuativeExtension K L] [FiniteDimensional K L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] in
/-- The uniformiser `π ∈ K` is fixed by `Gal(L/K)`. -/
-- blueprint: thm:units-split
theorem units_map_algEquiv_uniformizerUnit (σ : Gal(L/K)) :
    Units.map (σ : L →* L) (Units.map (algebraMap K L : K →* L) (uniformizerUnit K)) =
      Units.map (algebraMap K L : K →* L) (uniformizerUnit K) :=
  Units.ext (σ.commutes _)

/-- The endomorphism `x ↦ x π^{-v_L(x)}` of `Lˣ` (written additively), `π ∈ K` the chosen
uniformiser. For `L / K` unramified it takes values in `𝒪[L]ˣ`. -/
-- blueprint: thm:units-split
noncomputable def unitsSplitAux : Additive Lˣ →+ Additive Lˣ :=
  AddMonoidHom.id _ - (zmultiplesHom (Additive Lˣ)
    (Additive.ofMul (Units.map (algebraMap K L : K →* L) (uniformizerUnit K)))).comp (addVal L)

/-- For `L / K` unramified, `v_L(x π^{-v_L(x)}) = 0`, i.e. `x π^{-v_L(x)} ∈ 𝒪[L]ˣ`. -/
-- blueprint: thm:units-split
theorem IsUnramified.unitsSplitAux_mem (h : IsUnramified K L) (x : Additive Lˣ) :
    unitsSplitAux K L x ∈ (Units.map (𝒪[L].subtype : 𝒪[L] →* L)).toAdditive.range := by
  rw [MonoidHom.coe_toAdditive_range, ← ker_addVal, AddMonoidHom.mem_ker, unitsSplitAux,
    AddMonoidHom.sub_apply, map_sub, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
    zmultiplesHom_apply, map_zsmul, h.addVal_uniformizerUnit K L, smul_eq_mul, mul_one, sub_self]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The inclusion `𝒪[L]ˣ → Lˣ` is injective. -/
-- blueprint: thm:units-split
theorem units_map_integer_subtype_injective :
    Function.Injective (Units.map (𝒪[L].subtype : 𝒪[L] →* L)).toAdditive :=
  fun _ _ hab => Additive.toMul.injective <| Units.ext <| Subtype.ext <|
    congrArg (fun y : Additive Lˣ => ((y.toMul : Lˣ) : L)) hab

/-- For `L / K` unramified, the retraction `Lˣ → 𝒪[L]ˣ`, `x ↦ x π^{-v_L(x)}` (`π ∈ K` the
chosen uniformiser), written additively. -/
-- blueprint: thm:units-split
noncomputable def IsUnramified.unitsRetraction (h : IsUnramified K L) :
    Additive Lˣ →+ Additive 𝒪[L]ˣ :=
  ((AddMonoidHom.ofInjective (units_map_integer_subtype_injective L)).symm.toAddMonoidHom).comp
    ((unitsSplitAux K L).codRestrict _ (h.unitsSplitAux_mem K L))

/-- `x ↦ x π^{-v_L(x)}` followed by the inclusion `𝒪[L]ˣ → Lˣ`. -/
-- blueprint: thm:units-split
theorem IsUnramified.units_map_unitsRetraction (h : IsUnramified K L) (x : Additive Lˣ) :
    (Units.map (𝒪[L].subtype : 𝒪[L] →* L)).toAdditive (h.unitsRetraction K L x) =
      unitsSplitAux K L x :=
  AddMonoidHom.apply_ofInjective_symm (units_map_integer_subtype_injective L) _

/-- `x ↦ x π^{-v_L(x)}` commutes with the `Gal(L/K)`-action, as `v_L` is Galois-invariant and
`π ∈ K` is fixed. -/
-- blueprint: thm:units-split
theorem unitsSplitAux_algEquiv (σ : Gal(L/K)) (x : Additive Lˣ) :
    unitsSplitAux K L (Additive.ofMul (Units.map (σ : L →* L) x.toMul)) =
      Additive.ofMul (Units.map (σ : L →* L) (unitsSplitAux K L x).toMul) := by
  simp only [unitsSplitAux, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
    AddMonoidHom.comp_apply, zmultiplesHom_apply, addVal_algEquiv K L σ x.toMul, toMul_sub,
    toMul_zsmul, map_div, map_zpow, toMul_ofMul, units_map_algEquiv_uniformizerUnit, ofMul_div,
    ofMul_zpow, ofMul_toMul]

/-- The retraction `x ↦ x π^{-v_L(x)}` is `Gal(L/K)`-equivariant. -/
-- blueprint: thm:units-split
theorem IsUnramified.unitsRetraction_algEquiv (h : IsUnramified K L) (σ : Gal(L/K))
    (x : Additive Lˣ) :
    h.unitsRetraction K L (Additive.ofMul (Units.map (σ : L →* L) x.toMul)) =
      (integerUnitsRep K L).ρ σ (h.unitsRetraction K L x) := by
  apply units_map_integer_subtype_injective L
  rw [h.units_map_unitsRetraction K L, unitsSplitAux_algEquiv, ← h.units_map_unitsRetraction K L]
  rfl

/-- The units of `𝒪[L]` have valuation zero. -/
-- blueprint: thm:units-split
theorem addVal_units_map_integer_subtype (u : Additive 𝒪[L]ˣ) :
    addVal L ((Units.map (𝒪[L].subtype : 𝒪[L] →* L)).toAdditive u) = 0 := by
  rw [← AddMonoidHom.mem_ker, ker_addVal]
  exact ⟨u.toMul, rfl⟩

/-- For `L / K` unramified, the additive isomorphism `Lˣ ≅ 𝒪[L]ˣ × ℤ`,
`x ↦ (x π^{-v_L(x)}, v_L(x))`, with inverse `(u, n) ↦ u πⁿ` (`π ∈ K` the chosen uniformiser). -/
-- blueprint: thm:units-split
noncomputable def IsUnramified.unitsAddEquivProd (h : IsUnramified K L) :
    Additive Lˣ ≃+ Additive 𝒪[L]ˣ × ℤ where
  toFun x := (h.unitsRetraction K L x, addVal L x)
  invFun p := (Units.map (𝒪[L].subtype : 𝒪[L] →* L)).toAdditive p.1 +
    p.2 • Additive.ofMul (Units.map (algebraMap K L : K →* L) (uniformizerUnit K))
  left_inv x := by
    simp only [h.units_map_unitsRetraction K L, unitsSplitAux, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply, sub_add_cancel]
  right_inv p := by
    have hv : addVal L ((Units.map (𝒪[L].subtype : 𝒪[L] →* L)).toAdditive p.1 +
        p.2 • Additive.ofMul (Units.map (algebraMap K L : K →* L) (uniformizerUnit K))) = p.2 := by
      rw [map_add, map_zsmul, addVal_units_map_integer_subtype, h.addVal_uniformizerUnit K L,
        smul_eq_mul, mul_one, zero_add]
    refine Prod.ext (units_map_integer_subtype_injective L ?_) hv
    rw [h.units_map_unitsRetraction K L, unitsSplitAux, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply, hv, add_sub_cancel_right]
  map_add' x y := by
    simp only [map_add, Prod.mk_add_mk]

/-- For `L / K` unramified, `x ↦ (x π^{-v_L(x)}, v_L(x))` is an isomorphism of
`Gal(L/K)`-representations from `Lˣ` to the concrete product `𝒪[L]ˣ × ℤ`. -/
-- blueprint: thm:units-split
noncomputable def IsUnramified.unitsRepEquivProd (h : IsUnramified K L) :
    (Rep.ofAlgebraAutOnUnits K L).ρ.Equiv
      ((integerUnitsRep K L).ρ.prod (Rep.trivial ℤ Gal(L/K) ℤ).ρ) :=
  .mk (h.unitsAddEquivProd K L).toIntLinearEquiv fun σ => LinearMap.ext fun x =>
    Prod.ext (h.unitsRetraction_algEquiv K L σ x) (addVal_algEquiv K L σ x.toMul)

/-- For `L / K` unramified, `x ↦ (x π^{-v_L(x)}, v_L(x))` (`π ∈ K` a uniformiser) is an
isomorphism of `Gal(L/K)`-modules `Lˣ ≅ 𝒪[L]ˣ ⊕ ℤ`, with inverse `(u, n) ↦ u πⁿ`: the explicit
isomorphism `LocalField.IsUnramified.unitsRepEquivProd` onto the concrete product, followed by
the canonical identification of the concrete product with the biproduct. -/
-- blueprint: thm:units-split
noncomputable def IsUnramified.unitsRepIsoBiprod (h : IsUnramified K L) :
    Rep.ofAlgebraAutOnUnits K L ≅ integerUnitsRep K L ⊞ Rep.trivial ℤ Gal(L/K) ℤ :=
  Rep.mkIso (h.unitsRepEquivProd K L) ≪≫
    Limits.biprod.uniqueUpToIso _ _ (Rep.binaryBiconeIsBilimit _ _)

/-- The second component of `LocalField.IsUnramified.unitsRepIsoBiprod` is the valuation
`v_L : Lˣ → ℤ`. -/
-- blueprint: thm:units-split
theorem IsUnramified.unitsRepIsoBiprod_hom_snd (h : IsUnramified K L) :
    (h.unitsRepIsoBiprod K L).hom ≫ Limits.biprod.snd = (unitsShortComplex K L).g :=
  (Category.assoc _ _ _).trans <| (congrArg _ (Limits.biprod.lift_snd _ _)).trans <|
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ => rfl

/-- The first component of `LocalField.IsUnramified.unitsRepIsoBiprod` is the retraction
`x ↦ x π^{-v_L(x)}` (`π ∈ K` the chosen uniformiser). -/
-- blueprint: thm:units-split
theorem IsUnramified.unitsRepIsoBiprod_hom_fst_apply (h : IsUnramified K L) (x : Additive Lˣ) :
    ((h.unitsRepIsoBiprod K L).hom ≫ Limits.biprod.fst).hom x = h.unitsRetraction K L x := by
  have e : (h.unitsRepIsoBiprod K L).hom ≫ Limits.biprod.fst =
      (Rep.mkIso (h.unitsRepEquivProd K L)).hom ≫
        (Rep.binaryBicone (integerUnitsRep K L) (Rep.trivial ℤ Gal(L/K) ℤ)).fst :=
    (Category.assoc _ _ _).trans (congrArg _ (Limits.biprod.lift_fst _ _))
  exact congrArg (fun f => Rep.Hom.hom f x) e

/-- An equivariant surjection `φ : F₁ → W` whose kernel is `F₂ ∩ F₁` identifies the subquotient
`F₁ / F₂` with `W`, as representations. -/
-- blueprint: thm:units-filtration-graded
noncomputable def _root_.Subrepresentation.subquotientEquivOfSurjective {A G W W' : Type*}
    [CommRing A] [Monoid G] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
    {ρ : Representation A G W} {ρ' : Representation A G W'} (F₁ F₂ : Subrepresentation ρ)
    (φ : F₁.toSubmodule →ₗ[A] W') (hφ : Function.Surjective φ)
    (hker : ∀ x : F₁.toSubmodule, φ x = 0 ↔ (x : W) ∈ F₂)
    (hequiv : ∀ g x, φ (F₁.toRepresentation g x) = ρ' g (φ x)) :
    (F₁.subquotient F₂).Equiv ρ' :=
  .mk ((Submodule.quotEquivOfEq _ _ (by ext x; exact (hker x).symm)).trans
      (φ.quotKerEquivOfSurjective hφ)) fun g => by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact hequiv g x

/-- `u ∈ U_L^{(i)}` iff `u ≡ 1 (mod 𝓂[L]ⁱ)`. -/
-- blueprint: thm:units-filtration-graded
theorem mem_unitsFiltration_iff (i : ℕ) (u : Additive 𝒪[L]ˣ) :
    u ∈ unitsFiltration K L i ↔ ((u.toMul : 𝒪[L]ˣ) : 𝒪[L]) - 1 ∈ 𝓂[L] ^ i :=
  Ideal.Quotient.units_map_mk_eq_one_iff _ u.toMul

/-- Every unit of the residue ring `𝒪[L] ⧸ 𝓂[L]` lifts to a unit of `𝒪[L]`. -/
-- blueprint: thm:units-filtration-graded
theorem units_map_residue_surjective :
    Function.Surjective (Units.map (Ideal.Quotient.mk 𝓂[L] : 𝒪[L] →* 𝒪[L] ⧸ 𝓂[L])) :=
  IsLocalRing.surjective_units_map_of_local_ringHom _ Ideal.Quotient.mk_surjective
    (IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective)

/-- Reduction of units `U_L^{(0)} = 𝒪[L]ˣ → ℓˣ`, `u ↦ ū`, written additively. -/
-- blueprint: thm:units-filtration-graded
noncomputable def unitsFiltrationResidueHom :
    (unitsFiltration K L 0).toSubmodule →ₗ[ℤ]
      Rep.ofAlgebraAutOnUnits (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L]) :=
  (Units.map (Ideal.Quotient.mk 𝓂[L] : 𝒪[L] →* 𝒪[L] ⧸ 𝓂[L])).toAdditive.toIntLinearMap ∘ₗ
    (unitsFiltration K L 0).toSubmodule.subtype

/-- For `L / K` unramified, `U_L^{(0)} / U_L^{(1)} ≅ ℓˣ` compatibly with
`Gal(L/K) ≅ Gal(ℓ/k)` (`LocalField.galResidueHom`). -/
-- blueprint: thm:units-filtration-graded
noncomputable def IsUnramified.unitsFiltrationGradedZeroIso (_h : IsUnramified K L) :
    (unitsFiltration K L 0).subquotientRep (unitsFiltration K L 1) ≅
      Rep.res (galResidueHom K L) (Rep.ofAlgebraAutOnUnits (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L])) :=
  -- induced by reduction `u ↦ ū`, surjective with kernel `U_L^{(1)}`
  Rep.mkIso <| Subrepresentation.subquotientEquivOfSurjective _ _ (unitsFiltrationResidueHom K L)
    (fun w => by
      obtain ⟨u, hu⟩ := units_map_residue_surjective L w.toMul
      exact ⟨⟨Additive.ofMul u, (mem_unitsFiltration_iff K L 0 _).2 (by simp)⟩,
        congrArg Additive.ofMul hu⟩)
    (fun x => (Ideal.Quotient.units_map_mk_eq_one_iff _ ((@Additive.toMul 𝒪[L]ˣ) x.val)).trans
      (by rw [← pow_one 𝓂[L]]; exact (mem_unitsFiltration_iff K L 1 x.val).symm))
    (fun _ _ => rfl)

/-- The chosen uniformiser `π` of `K` (the one of `LocalField.uniformizerUnit`), as an element
of `𝒪[L]`. -/
-- blueprint: thm:units-filtration-graded
noncomputable def uniformizerInteger : 𝒪[L] :=
  algebraMap 𝒪[K] 𝒪[L] (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The uniformiser `π ∈ 𝒪[L]` is nonzero. -/
-- blueprint: thm:units-filtration-graded
theorem uniformizerInteger_ne_zero : uniformizerInteger K L ≠ 0 :=
  (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝒪[K] 𝒪[L])).mpr
    (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec.ne_zero

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The uniformiser `π ∈ K` is fixed by `Gal(L/K)`. -/
-- blueprint: thm:units-filtration-graded
theorem smul_uniformizerInteger (σ : Gal(L/K)) :
    σ • uniformizerInteger K L = uniformizerInteger K L :=
  Subtype.ext (σ.commutes _)

/-- For `L / K` unramified, `π ∈ K` is a uniformiser of `L`: `𝓂[L] = (π)`. -/
-- blueprint: thm:units-filtration-graded
theorem IsUnramified.maximalIdeal_eq_span_uniformizerInteger (h : IsUnramified K L) :
    𝓂[L] = Ideal.span {uniformizerInteger K L} := by
  have he := map_maximalIdeal_eq_pow K L
  rw [(isUnramified_iff_ramificationIdx_eq_one K L).mp h, pow_one,
    (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec.maximalIdeal_eq, Ideal.map_span,
    Set.image_singleton] at he
  exact he.symm

/-- For `L / K` unramified, `𝓂[L]ⁱ = (πⁱ)`. -/
-- blueprint: thm:units-filtration-graded
theorem IsUnramified.maximalIdeal_pow_eq_span (h : IsUnramified K L) (i : ℕ) :
    𝓂[L] ^ i = Ideal.span {uniformizerInteger K L ^ i} := by
  rw [h.maximalIdeal_eq_span_uniformizerInteger, Ideal.span_singleton_pow]

/-- For `L / K` unramified, every `u ∈ U_L^{(i)}` is of the form `1 + πⁱ a` with `a ∈ 𝒪[L]`. -/
-- blueprint: thm:units-filtration-graded
theorem IsUnramified.exists_sub_one_eq_uniformizerInteger_pow_mul (h : IsUnramified K L) {i : ℕ}
    (x : (unitsFiltration K L i).toSubmodule) :
    ∃ a : 𝒪[L], (((@Additive.toMul 𝒪[L]ˣ) x.val) : 𝒪[L]) - 1 =
      uniformizerInteger K L ^ i * a := by
  have hx := (mem_unitsFiltration_iff K L i x.val).1 x.property
  rw [h.maximalIdeal_pow_eq_span, Ideal.mem_span_singleton'] at hx
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, by rw [← ha, mul_comm]⟩

/-- For `L / K` unramified, the map `U_L^{(i)} → ℓ`, `1 + πⁱ a ↦ ā` (`a` is unique, as `𝒪[L]` is
a domain). -/
-- blueprint: thm:units-filtration-graded
noncomputable def IsUnramified.unitsFiltrationGradedSuccFun (h : IsUnramified K L) (i : ℕ)
    (x : (unitsFiltration K L i).toSubmodule) : 𝒪[L] ⧸ 𝓂[L] :=
  Ideal.Quotient.mk 𝓂[L] (h.exists_sub_one_eq_uniformizerInteger_pow_mul K L x).choose

/-- The defining property of `LocalField.IsUnramified.unitsFiltrationGradedSuccFun`:
`1 + πⁱ a ↦ ā`. -/
-- blueprint: thm:units-filtration-graded
theorem IsUnramified.unitsFiltrationGradedSuccFun_eq (h : IsUnramified K L) {i : ℕ}
    (x : (unitsFiltration K L i).toSubmodule) (a : 𝒪[L])
    (ha : (((@Additive.toMul 𝒪[L]ˣ) x.val) : 𝒪[L]) - 1 =
      uniformizerInteger K L ^ i * a) :
    h.unitsFiltrationGradedSuccFun K L i x = Ideal.Quotient.mk 𝓂[L] a := by
  have hc := (h.exists_sub_one_eq_uniformizerInteger_pow_mul K L x).choose_spec
  rw [unitsFiltrationGradedSuccFun,
    mul_left_cancel₀ (pow_ne_zero i (uniformizerInteger_ne_zero K L)) (hc.symm.trans ha)]

/-- For `L / K` unramified and `i ≥ 1`, `1 + πⁱ a ↦ ā` is a homomorphism `U_L^{(i)} → ℓ`:
`(1 + πⁱ a)(1 + πⁱ b) = 1 + πⁱ (a + b + πⁱ a b)`. -/
-- blueprint: thm:units-filtration-graded
noncomputable def IsUnramified.unitsFiltrationGradedSuccHom (h : IsUnramified K L) (i : ℕ)
    (hi : 0 < i) :
    (unitsFiltration K L i).toSubmodule →ₗ[ℤ] Rep.ofAlgebraAut (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L]) :=
  (AddMonoidHom.mk' (h.unitsFiltrationGradedSuccFun K L i) fun x y => by
    obtain ⟨a, ha⟩ := h.exists_sub_one_eq_uniformizerInteger_pow_mul K L x
    obtain ⟨b, hb⟩ := h.exists_sub_one_eq_uniformizerInteger_pow_mul K L y
    have hϖ : uniformizerInteger K L ^ i ∈ 𝓂[L] := by
      rw [h.maximalIdeal_eq_span_uniformizerInteger, Ideal.mem_span_singleton]
      exact dvd_pow_self _ hi.ne'
    rw [h.unitsFiltrationGradedSuccFun_eq K L x a ha, h.unitsFiltrationGradedSuccFun_eq K L y b hb,
      h.unitsFiltrationGradedSuccFun_eq K L (x + y) (a + b + uniformizerInteger K L ^ i * a * b),
      map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_right _ _ hϖ)), add_zero]
    have hxy : (((@Additive.toMul 𝒪[L]ˣ) (x + y).val) : 𝒪[L]) =
        (((@Additive.toMul 𝒪[L]ˣ) x.val) : 𝒪[L]) *
          (((@Additive.toMul 𝒪[L]ˣ) y.val) : 𝒪[L]) := rfl
    rw [hxy, eq_add_of_sub_eq ha, eq_add_of_sub_eq hb]
    ring).toIntLinearMap

/-- `LocalField.IsUnramified.unitsFiltrationGradedSuccHom` is `1 + πⁱ a ↦ ā`
(`LocalField.IsUnramified.unitsFiltrationGradedSuccFun`). The coercion is taken along the
submodule's own `ℤ`-module structure `Submodule.module`, through which
`Subrepresentation.subquotientEquivOfSurjective` applies the map: instance search finds
`AddCommGroup.toIntModule` for `↥(unitsFiltration K L i).toSubmodule` instead, and the two agree
only up to unfolding. -/
-- blueprint: thm:units-filtration-graded
theorem IsUnramified.unitsFiltrationGradedSuccHom_apply (h : IsUnramified K L) (i : ℕ)
    (hi : 0 < i) (x : (unitsFiltration K L i).toSubmodule) :
    @DFunLike.coe (@LinearMap ℤ ℤ _ _ (RingHom.id ℤ) (unitsFiltration K L i).toSubmodule
        (Rep.ofAlgebraAut (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L])) _ _ (Submodule.module _) _) _ _ _
      (h.unitsFiltrationGradedSuccHom K L i hi) x =
      (Rep.ofAlgebraAutAddEquiv _ _).symm (h.unitsFiltrationGradedSuccFun K L i x) :=
  rfl

/-- The action of a subrepresentation, on the underlying vector. -/
-- blueprint: thm:units-filtration-graded
theorem _root_.Subrepresentation.coe_toRepresentation_apply {A G W : Type*} [Semiring A]
    [Monoid G] [AddCommMonoid W] [Module A W] {ρ : Representation A G W}
    (F : Subrepresentation ρ) (g : G) (v : F.toSubmodule) :
    (F.toRepresentation g v : W) = ρ g v :=
  rfl

/-- For `L / K` unramified and `i ≥ 1`, `U_L^{(i)} / U_L^{(i+1)} ≅ ℓ` (additively) via
`1 + πⁱ x ↦ x̄` (`π ∈ K` a uniformiser), compatibly with `Gal(L/K) ≅ Gal(ℓ/k)`. -/
-- blueprint: thm:units-filtration-graded
noncomputable def IsUnramified.unitsFiltrationGradedSuccIso (h : IsUnramified K L) (i : ℕ)
    (hi : 0 < i) :
    (unitsFiltration K L i).subquotientRep (unitsFiltration K L (i + 1)) ≅
      Rep.res (galResidueHom K L) (Rep.ofAlgebraAut (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L])) :=
  Rep.mkIso <| Subrepresentation.subquotientEquivOfSurjective _ _
    (h.unitsFiltrationGradedSuccHom K L i hi)
    (fun w => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := 𝓂[L]) (Rep.ofAlgebraAutAddEquiv _ _ w)
      have hm : uniformizerInteger K L ^ i * a ∈ 𝓂[L] := by
        rw [h.maximalIdeal_eq_span_uniformizerInteger, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ hi.ne') a
      let u : 𝒪[L]ˣ := (IsLocalRing.isUnit_add_of_mem_maximalIdeal isUnit_one hm).unit
      have hu : (u : 𝒪[L]) - 1 = uniformizerInteger K L ^ i * a := add_sub_cancel_left _ _
      have hmem : Additive.ofMul u ∈ unitsFiltration K L i := by
        rw [mem_unitsFiltration_iff, toMul_ofMul, hu, h.maximalIdeal_pow_eq_span,
          Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      refine ⟨⟨Additive.ofMul u, hmem⟩, ?_⟩
      rw [h.unitsFiltrationGradedSuccHom_apply, AddEquiv.symm_apply_eq, ← ha]
      exact h.unitsFiltrationGradedSuccFun_eq K L _ a hu)
    (fun x => by
      obtain ⟨a, ha⟩ := h.exists_sub_one_eq_uniformizerInteger_pow_mul K L x
      rw [h.unitsFiltrationGradedSuccHom_apply, AddEquiv.map_eq_zero_iff,
        h.unitsFiltrationGradedSuccFun_eq K L x a ha, Ideal.Quotient.eq_zero_iff_mem]
      refine Iff.trans ?_ (mem_unitsFiltration_iff K L (i + 1) x.val).symm
      rw [ha, h.maximalIdeal_pow_eq_span, h.maximalIdeal_eq_span_uniformizerInteger,
        Ideal.mem_span_singleton, Ideal.mem_span_singleton, pow_succ,
        mul_dvd_mul_iff_left (pow_ne_zero i (uniformizerInteger_ne_zero K L))])
    (fun σ x => by
      obtain ⟨a, ha⟩ := h.exists_sub_one_eq_uniformizerInteger_pow_mul K L x
      rw [h.unitsFiltrationGradedSuccHom_apply, h.unitsFiltrationGradedSuccHom_apply,
        MonoidHom.comp_apply, Rep.ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm,
        EquivLike.apply_eq_iff_eq, h.unitsFiltrationGradedSuccFun_eq K L x a ha,
        galResidueHom_apply_mk, h.unitsFiltrationGradedSuccFun_eq K L _ (σ • a)]
      rw [Subrepresentation.coe_toRepresentation_apply, coe_toMul_integerUnitsRep_ρ_apply,
        ← (smul_one σ : σ • (1 : 𝒪[L]) = 1), ← smul_sub, ha, smul_mul', smul_pow',
        smul_uniformizerInteger])

/-- `U_L^{(0)} = 𝒪[L]ˣ`. -/
-- blueprint: thm:units-cohomologically-trivial
theorem unitsFiltration_zero : unitsFiltration K L 0 = ⊤ := by
  refine eq_top_iff.2 fun u _ => (mem_unitsFiltration_iff K L 0 u).2 ?_
  rw [pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

/-- The unit filtration is decreasing. -/
-- blueprint: thm:units-cohomologically-trivial
theorem unitsFiltration_antitone : Antitone (unitsFiltration K L) := fun i j hij u hu =>
  (mem_unitsFiltration_iff K L i u).2
    (Ideal.pow_le_pow_right hij ((mem_unitsFiltration_iff K L j u).1 hu))

/-- The unit filtration is separated: `⋂ᵢ U_L^{(i)} = 1` (Krull's intersection theorem). -/
-- blueprint: thm:units-cohomologically-trivial
theorem eq_zero_of_forall_mem_unitsFiltration (u : Additive 𝒪[L]ˣ)
    (hu : ∀ i, u ∈ unitsFiltration K L i) : u = 0 := by
  by_contra h
  obtain ⟨m, hm⟩ := exists_sub_one_notMem_maximalIdeal_pow L (toMul_eq_one.not.2 h)
  exact hm ((mem_unitsFiltration_iff K L m u).1 (hu m))

/-- The unit filtration is complete: a sequence `(uᵢ)` with `uⱼ uᵢ⁻¹ ∈ U_L^{(i)}` for `i ≤ j`
converges, as `𝒪[L]` is `𝓂[L]`-adically complete. -/
-- blueprint: thm:units-cohomologically-trivial
theorem exists_forall_sub_mem_unitsFiltration (f : ℕ → Additive 𝒪[L]ˣ)
    (hf : ∀ {i j}, i ≤ j → f j - f i ∈ unitsFiltration K L i) :
    ∃ x : Additive 𝒪[L]ˣ, ∀ i, f i - x ∈ unitsFiltration K L i := by
  -- `a b⁻¹ ∈ U_L^{(i)}` iff `a ≡ b (mod 𝓂[L]ⁱ)`
  have key : ∀ (a b : Additive 𝒪[L]ˣ) (i : ℕ), a - b ∈ unitsFiltration K L i ↔
      ((a.toMul : 𝒪[L]ˣ) : 𝒪[L]) - ((b.toMul : 𝒪[L]ˣ) : 𝒪[L]) ∈ 𝓂[L] ^ i := by
    intro a b i
    rw [mem_unitsFiltration_iff, toMul_sub, ← Ideal.mul_unit_mem_iff_mem _ (b.toMul).isUnit,
      sub_mul, one_mul, div_eq_mul_inv, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := 𝓂[L]) inferInstance
    (f := fun i => (((f i).toMul : 𝒪[L]ˣ) : 𝒪[L])) fun {i j} hij => by
      rw [Ideal.smodEq_pow_smul_top_iff, ← neg_mem_iff, neg_sub]
      exact (key _ _ _).1 (hf hij)
  have h1 : x - (((f 1).toMul : 𝒪[L]ˣ) : 𝒪[L]) ∈ 𝓂[L] := by
    rw [← neg_mem_iff, neg_sub, ← pow_one 𝓂[L], ← Ideal.smodEq_pow_smul_top_iff]
    exact hx 1
  have hxu : IsUnit x := by
    simpa using IsLocalRing.isUnit_add_of_mem_maximalIdeal ((f 1).toMul).isUnit h1
  refine ⟨Additive.ofMul hxu.unit, fun i => (key _ _ _).2 ?_⟩
  rw [toMul_ofMul, IsUnit.unit_spec, ← Ideal.smodEq_pow_smul_top_iff]
  exact hx i

/-- **Units are cohomologically trivial**: for `L / K` finite unramified, `𝒪[L]ˣ` is
Tate-trivial, i.e. `Ĥ^q(H, 𝒪[L]ˣ) = 0` for every subgroup `H ≤ Gal(L/K)` and every `q ∈ ℤ`. -/
-- blueprint: thm:units-cohomologically-trivial
theorem IsUnramified.tateTrivial_integerUnits (h : IsUnramified K L) :
    groupCohomology.TateTrivial (integerUnitsRep K L) := by
  -- the graded pieces are `ℓˣ` and `ℓ` along `Gal(L/K) ≃* Gal(ℓ/k)`, both Tate-trivial
  let : Field (𝒪[K] ⧸ 𝓂[K]) := Ideal.Quotient.field _
  let : Field (𝒪[L] ⧸ 𝓂[L]) := Ideal.Quotient.field _
  have hinj := (h.galResidueHom_bijective K L).1
  refine groupCohomology.tateTrivial_of_isComplete_filtration _ (unitsFiltration K L)
    (unitsFiltration_zero K L) (unitsFiltration_antitone K L)
    (eq_zero_of_forall_mem_unitsFiltration K L) (exists_forall_sub_mem_unitsFiltration K L)
    fun i => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact (FiniteField.tateTrivial_units _ _).of_iso_res _ hinj
      (h.unitsFiltrationGradedZeroIso K L)
  · exact (IsGalois.tateTrivial_ofAlgebraAut _ _).of_iso_res _ hinj
      (h.unitsFiltrationGradedSuccIso K L i hi)

/-- For `L / K` unramified, every unit of `𝒪[K]` is the norm of a unit of `𝒪[L]`:
`N_{L/K}(𝒪[L]ˣ) = 𝒪[K]ˣ`. -/
-- blueprint: thm:norm-units-surjective
theorem IsUnramified.norm_units_surjective (h : IsUnramified K L) (u : 𝒪[K]ˣ) :
    ∃ w : 𝒪[L]ˣ, Algebra.norm K ((w : 𝒪[L]) : L) = ((u : 𝒪[K]) : K) := by
  have := h.isGalois
  let : MulDistribMulAction Gal(L/K) 𝒪[L]ˣ := Units.mulDistribMulActionRight
  -- `Ĥ⁰(Gal(L/K), 𝒪[L]ˣ) = (𝒪[L]ˣ)^G / N_G(𝒪[L]ˣ)` vanishes by Tate-triviality
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  have hZ : Limits.IsZero (tateCohomology (integerUnitsRep K L) 0) :=
    (h.tateTrivial_integerUnits K L ⊤ 0).of_iso (TateCohomology.tateCohomologyResTopIso _ 0).symm
  have hQ := ModuleCat.subsingleton_of_isZero
    (hZ.of_iso (ContinuousCohomology.tateCohomologyZeroIso _).symm)
  have key : ∀ x y : integerUnitsRep K L, (((@Additive.toMul 𝒪[L]ˣ) x : 𝒪[L]ˣ) : 𝒪[L]) =
      (((@Additive.toMul 𝒪[L]ˣ) y : 𝒪[L]ˣ) : 𝒪[L]) → x = y :=
    fun x y hxy => Additive.toMul.injective (Units.ext hxy)
  -- the image of `u` in `𝒪[L]ˣ` is `Gal(L/K)`-invariant, hence a norm
  have hv : ((@Additive.ofMul 𝒪[L]ˣ) (Units.map (algebraMap 𝒪[K] 𝒪[L] : 𝒪[K] →* 𝒪[L]) u) :
      integerUnitsRep K L) ∈ (integerUnitsRep K L).ρ.invariants := by
    intro σ
    refine key _ _ ?_
    rw [Rep.ofMulDistribMulAction_ρ_apply_apply, toMul_ofMul, toMul_ofMul, Units.coe_smul,
      Units.coe_map, MonoidHom.coe_ofClass, smul_algebraMap]
  have hmem : (⟨_, hv⟩ : (integerUnitsRep K L).ρ.invariants) ∈
      ContinuousCohomology.normSubmodule (integerUnitsRep K L) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact Subsingleton.elim _ _
  obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hmem
  refine ⟨(@Additive.toMul 𝒪[L]ˣ) w, ?_⟩
  -- `N_G w = ∏_σ σ w = N_{L/K} w`
  have hw' := congrArg (fun x : (integerUnitsRep K L).ρ.invariants =>
    ((((@Additive.toMul 𝒪[L]ˣ) (x : integerUnitsRep K L) : 𝒪[L]ˣ) : 𝒪[L]) : L)) hw
  rw [ContinuousCohomology.tateNormToInvariants_apply_coe, coe_toMul_integerUnitsRep_norm,
    Subtype.coe_mk, toMul_ofMul, Units.coe_map, MonoidHom.coe_ofClass,
    Valuation.HasExtension.val_algebraMap, SubmonoidClass.coe_finsetProd] at hw'
  -- `-implicitDefEqProofs`: the rewrite enters the term as its lemma, not as a defeq cast
  simp -implicitDefEqProofs only [coe_smul_integer] at hw'
  apply (algebraMap K L).injective
  rw [Algebra.norm_eq_prod_automorphisms, ← hw']
  -- the two products differ only in the enumeration of `Gal(L/K)`
  congr 2
  exact Subsingleton.elim _ _

/-- For `L / K` unramified and `n ≥ 1`, `v_L` induces an isomorphism on `Hⁿ`: in the long exact
sequence of `0 → 𝒪[L]ˣ → Lˣ → ℤ → 0`, the neighbouring groups `Hⁿ(𝒪[L]ˣ)` and `Hⁿ⁺¹(𝒪[L]ˣ)`
vanish by `LocalField.IsUnramified.tateTrivial_integerUnits`. -/
-- blueprint: thm:units-unramified-iso
theorem IsUnramified.isIso_map_unitsShortComplex_g (h : IsUnramified K L) (n : ℕ) (hn : 0 < n) :
    IsIso ((groupCohomology.functor ℤ Gal(L/K) n).map (unitsShortComplex K L).g) := by
  have hT := h.tateTrivial_integerUnits K L
  have hX := unitsShortComplex_shortExact K L
  have hz : ∀ m, 0 < m → Limits.IsZero (groupCohomology (unitsShortComplex K L).X₁ m) :=
    fun m hm => hT.isZero_groupCohomology_res (MonoidHom.id _) Function.injective_id m hm
  have hmono : Mono ((groupCohomology.functor ℤ Gal(L/K) n).map (unitsShortComplex K L).g) :=
    (groupCohomology.mapShortComplex₂_exact hX n).mono_g ((hz n hn).eq_of_src _ _)
  have hepi : Epi ((groupCohomology.functor ℤ Gal(L/K) n).map (unitsShortComplex K L).g) :=
    (groupCohomology.mapShortComplex₃_exact hX (rfl : n + 1 = n + 1)).epi_f
      ((hz (n + 1) n.succ_pos).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- For `L / K` unramified and `n ≥ 1`, the valuation `v_L : Lˣ → ℤ` induces an isomorphism
`Hⁿ(Gal(L/K), Lˣ) ≅ Hⁿ(Gal(L/K), ℤ)`. -/
-- blueprint: thm:units-unramified-iso
noncomputable def IsUnramified.groupCohomologyUnitsIso (h : IsUnramified K L) (n : ℕ)
    (hn : 0 < n) :
    groupCohomology (Rep.ofAlgebraAutOnUnits K L) n ≅
      groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) n :=
  -- the map is induced by `v_L`; it is an isomorphism by the long exact sequence
  @asIso _ _ _ _ ((groupCohomology.functor ℤ Gal(L/K) n).map (unitsShortComplex K L).g)
    (h.isIso_map_unitsShortComplex_g K L n hn)

end LocalField
