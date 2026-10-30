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

Blueprint chapter `chap:units`.

For `L / K` a finite extension of local fields, `𝒪[L]ˣ` is a `Gal(L/K)`-module
(`LocalField.integerUnitsRep`) and `0 → 𝒪[L]ˣ → Lˣ → ℤ → 0` is a short exact sequence of
`Gal(L/K)`-modules (`LocalField.unitsShortComplex`). For `L / K` unramified the sequence splits,
the unit filtration has graded pieces `ℓˣ` and `ℓ`, and `𝒪[L]ˣ` is Tate-trivial
(`LocalField.IsUnramified.tateTrivial_integerUnits`). Consequently `Hⁿ(G, Lˣ) ≅ Hⁿ(G, ℤ)` for
`n ≥ 1`.
-/

@[expose] public section

open CategoryTheory ValuativeRel Module

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- The Galois module of units: `𝒪[L]ˣ`, written additively, with its `Gal(L/K)`-action, as an
object of `Rep ℤ Gal(L/K)`. -/
-- blueprint: def:integer-units-rep
noncomputable abbrev integerUnitsRep : Rep ℤ Gal(L/K) :=
  @Rep.ofMulDistribMulAction Gal(L/K) 𝒪[L]ˣ _ _ Units.mulDistribMulActionRight

/-- The unit filtration `U_L^{(i)} = ker(𝒪[L]ˣ → (𝒪[L] / 𝓂[L]ⁱ)ˣ)`, i.e. `U_L^{(0)} = 𝒪[L]ˣ`
and `U_L^{(i)} = 1 + 𝓂[L]ⁱ` for `i ≥ 1`: a decreasing filtration of `𝒪[L]ˣ` by
`Gal(L/K)`-stable subgroups. -/
-- blueprint: def:units-filtration
noncomputable def unitsFiltration (i : ℕ) : Subrepresentation (integerUnitsRep K L).ρ where
  toSubmodule := (Subgroup.toAddSubgroup
    (Units.map (Ideal.Quotient.mk (𝓂[L] ^ i) : 𝒪[L] →* 𝒪[L] ⧸ 𝓂[L] ^ i)).ker).toIntSubmodule
  apply_mem_toSubmodule := sorry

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

/-- For `L / K` unramified, `U_L^{(0)} / U_L^{(1)} ≅ ℓˣ` compatibly with
`Gal(L/K) ≅ Gal(ℓ/k)` (`LocalField.galResidueHom`). -/
-- blueprint: thm:units-filtration-graded
noncomputable def IsUnramified.unitsFiltrationGradedZeroIso (h : IsUnramified K L) :
    (unitsFiltration K L 0).subquotientRep (unitsFiltration K L 1) ≅
      Rep.res (galResidueHom K L) (Rep.ofAlgebraAutOnUnits (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L])) :=
  sorry

/-- For `L / K` unramified and `i ≥ 1`, `U_L^{(i)} / U_L^{(i+1)} ≅ ℓ` (additively) via
`1 + πⁱ x ↦ x̄` (`π ∈ K` a uniformiser), compatibly with `Gal(L/K) ≅ Gal(ℓ/k)`. -/
-- blueprint: thm:units-filtration-graded
noncomputable def IsUnramified.unitsFiltrationGradedSuccIso (h : IsUnramified K L) (i : ℕ)
    (hi : 0 < i) :
    (unitsFiltration K L i).subquotientRep (unitsFiltration K L (i + 1)) ≅
      Rep.res (galResidueHom K L) (Rep.ofAlgebraAut (𝒪[K] ⧸ 𝓂[K]) (𝒪[L] ⧸ 𝓂[L])) :=
  sorry

/-- **Units are cohomologically trivial**: for `L / K` finite unramified, `𝒪[L]ˣ` is
Tate-trivial, i.e. `Ĥ^q(H, 𝒪[L]ˣ) = 0` for every subgroup `H ≤ Gal(L/K)` and every `q ∈ ℤ`. -/
-- blueprint: thm:units-cohomologically-trivial
theorem IsUnramified.tateTrivial_integerUnits (h : IsUnramified K L) :
    groupCohomology.TateTrivial (integerUnitsRep K L) :=
  sorry

/-- For `L / K` unramified, every unit of `𝒪[K]` is the norm of a unit of `𝒪[L]`:
`N_{L/K}(𝒪[L]ˣ) = 𝒪[K]ˣ`. -/
-- blueprint: thm:norm-units-surjective
theorem IsUnramified.norm_units_surjective (h : IsUnramified K L) (u : 𝒪[K]ˣ) :
    ∃ w : 𝒪[L]ˣ, Algebra.norm K ((w : 𝒪[L]) : L) = ((u : 𝒪[K]) : K) :=
  sorry

/-- For `L / K` unramified and `n ≥ 1`, the valuation `v_L : Lˣ → ℤ` induces an isomorphism
`Hⁿ(Gal(L/K), Lˣ) ≅ Hⁿ(Gal(L/K), ℤ)`. -/
-- blueprint: thm:units-unramified-iso
noncomputable def IsUnramified.groupCohomologyUnitsIso (h : IsUnramified K L) (n : ℕ)
    (hn : 0 < n) :
    groupCohomology (Rep.ofAlgebraAutOnUnits K L) n ≅
      groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) n :=
  -- the map is induced by `v_L`; that it is an isomorphism is the content of the node
  @asIso _ _ _ _ ((groupCohomology.functor ℤ Gal(L/K) n).map (unitsShortComplex K L).g) sorry

end LocalField
