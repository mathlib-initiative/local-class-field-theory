/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.UnitsCohomology.Basic
public import LocalClassFieldTheory.GroupCohomology.Galois
public import LocalClassFieldTheory.GroupCohomology.OrderBound
public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG
public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.CriterionGeneral
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Topology.Algebra.Group.Units

/-!
# The order of `H²(Gal(L/K), Lˣ)`

For `L / K` cyclic of degree `n`, the Herbrand quotients are `h(𝒪[L]ˣ) = 1` and `h(Lˣ) = n`, so
`|H²(Gal(L/K), Lˣ)| = n`; for general finite Galois `L / K`, `|H²(Gal(L/K), Lˣ)|` divides `n`.

## Main statements

* `LocalField.exists_tateTrivial_unitsSubgroup`: for `L / K` finite Galois, `𝒪[L]ˣ` has an open,
  finite-index, `Gal(L/K)`-stable subgroup which is Tate-trivial.
* `LocalField.herbrandG_integerUnits`, `LocalField.herbrandG_units`: for `L / K` cyclic of
  degree `n`, `h(𝒪[L]ˣ) = 1` and `h(Lˣ) = n`.
* `LocalField.natCard_H2_units_of_isCyclic`: for `L / K` cyclic, `|H²(Gal(L/K), Lˣ)| = [L : K]`.
* `LocalField.natCard_H2_units_dvd`: for `L / K` finite Galois, `|H²(Gal(L/K), Lˣ)|` divides
  `[L : K]`.

## Implementation notes

CFT_clean's Herbrand quotient `groupCohomology.herbrandG` is stated for a `CommGroup`. For a
cyclic Galois group the statements assume `[IsCyclic Gal(L/K)]` and take the commutative structure
`IsCyclic.commGroup` in a `letI` inside the statement. It is built from the existing `Group`
instance, so `Rep.ofAlgebraAutOnUnits K L` is accepted unchanged.

The Tate-trivial subgroup of `LocalField.exists_tateTrivial_unitsSubgroup` is `1 + ϖᴺ M` for a
uniformiser `ϖ` of `K` and `N` large, where `M` is the `𝒪[K]`-lattice spanned by a normal basis
of `L / K` (`LocalField.normalBasisLattice`, `LocalField.normalBasisUnits`). These lattices serve
only this proof.

This file formalises blueprint chapter `chap:inv-general`, section "The order of `H²`".

## Tags

local field, Herbrand quotient, cyclic extension, Galois cohomology, normal basis
-/

@[expose] public section

open CategoryTheory ValuativeRel Module

/-- In a `MulArchimedean` linearly ordered group with zero, if `r < 1` then `γ * rᵐ ≤ 1` for
all large `m`. -/
theorem exists_pow_mul_le_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    {r : Γ} (hr : r < 1) (γ : Γ) : ∃ k : ℕ, ∀ m, k ≤ m → γ * r ^ m ≤ 1 := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, fun _ _ => by simp⟩
  obtain ⟨k, hk⟩ := exists_pow_lt₀ hr (Units.mk0 γ⁻¹ (inv_ne_zero hγ))
  refine ⟨k, fun m hm => ?_⟩
  calc γ * r ^ m ≤ γ * r ^ k := mul_le_mul_right (pow_le_pow_right_of_le_one' hr.le hm) γ
    _ ≤ γ * γ⁻¹ := mul_le_mul_right (by simpa using hk.le) γ
    _ = 1 := mul_inv_cancel₀ hγ

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

section ExistsTateTrivialUnitsSubgroup

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [FiniteDimensional K L] in
/-- The valuation of `L` restricted to `K` induces the order of the valuation of `K`. -/
theorem valuation_algebraMap_le_iff (a b : K) :
    valuation L (algebraMap K L a) ≤ valuation L (algebraMap K L b) ↔
      valuation K a ≤ valuation K b := by
  rw [← (valuation L).vle_iff_le, ← (valuation K).vle_iff_le, ValuativeExtension.vle_iff_vle]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- A `K`-automorphism of `L` preserves the valuation of every element (relation form). -/
theorem algEquiv_vle_self (σ : Gal(L/K)) (x : L) : σ x ≤ᵥ x ∧ x ≤ᵥ σ x := by
  have h := valuativeRel_eq_valuativeRelOfFinite K L ‹ValuativeRel L› ‹ValuativeExtension K L›
  subst h
  rw [vle_valuativeRelOfFinite_iff, vle_valuativeRelOfFinite_iff, Algebra.norm_eq_of_algEquiv]
  exact ⟨vle_rfl, vle_rfl⟩

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- A `K`-automorphism of `L` preserves the valuation: `v(σ x) = v(x)`. -/
theorem valuation_algEquiv (σ : Gal(L/K)) (x : L) : valuation L (σ x) = valuation L x :=
  le_antisymm ((valuation L).vle_iff_le.1 (algEquiv_vle_self K L σ x).1)
    ((valuation L).vle_iff_le.1 (algEquiv_vle_self K L σ x).2)

variable [IsGalois K L]

/-- The lattice `ϖⁿ M` of `L`, where `M = ⊕_σ 𝒪[K] σ(β)` is spanned by the normal basis
`IsGalois.normalBasis K L`: the elements whose normal-basis coordinates all lie in `ϖⁿ 𝒪[K]`. -/
noncomputable def normalBasisLattice (ϖ : K) (n : ℕ) : AddSubgroup L where
  carrier := {y | ∀ τ, valuation K ((IsGalois.normalBasis K L).equivFun y τ) ≤ valuation K ϖ ^ n}
  add_mem' {x y} hx hy τ := by
    rw [map_add, Pi.add_apply]
    exact (Valuation.map_add _ _ _).trans (max_le (hx τ) (hy τ))
  zero_mem' τ := by simp
  neg_mem' {x} hx τ := by simpa using hx τ

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- Membership in the lattice `ϖⁿ M` is a bound on every normal-basis coordinate. -/
theorem mem_normalBasisLattice_iff (ϖ : K) (n : ℕ) (y : L) :
    y ∈ normalBasisLattice K L ϖ n ↔
      ∀ τ, valuation K ((IsGalois.normalBasis K L).equivFun y τ) ≤ valuation K ϖ ^ n :=
  Iff.rfl

/-- `k` compares the coordinate lattices `ϖⁿ M` with the valuation of `L`. -/
def NormalBasisLatticeBound (ϖ : K) (k : ℕ) : Prop :=
  (∀ n (y : L), y ∈ normalBasisLattice K L ϖ (n + k) →
      valuation L y ≤ valuation L (algebraMap K L ϖ) ^ n) ∧
    (∀ n (y : L), valuation L y ≤ valuation L (algebraMap K L ϖ) ^ (n + k) →
      y ∈ normalBasisLattice K L ϖ n)

omit [IsGalois K L] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [FiniteDimensional K L] in
/-- An element of `K` of valuation `< 1` keeps valuation `< 1` in `L`. -/
theorem valuation_algebraMap_lt_one {ϖ : K} (hϖ1 : valuation K ϖ < 1) :
    valuation L (algebraMap K L ϖ) < 1 := by
  have : valuation L (algebraMap K L ϖ) < valuation L (algebraMap K L 1) :=
    lt_of_not_ge fun h => hϖ1.not_ge (by simpa using (valuation_algebraMap_le_iff K L 1 ϖ).1 h)
  simpa using this

/-- The coordinate lattices `ϖⁿ M` and the balls of the valuation of `L` are cofinal in each other:
some `k` satisfies `LocalField.NormalBasisLatticeBound`. The coordinates are traces against the
trace-dual basis, and the trace does not increase the valuation. -/
theorem exists_normalBasisLatticeBound (ϖ : K) (hϖ1 : valuation K ϖ < 1) :
    ∃ k : ℕ, NormalBasisLatticeBound K L ϖ k := by
  set r := valuation L (algebraMap K L ϖ) with hr_def
  classical
  have hr1 : r < 1 := valuation_algebraMap_lt_one K L hϖ1
  set b := IsGalois.normalBasis K L
  have hB := traceForm_nondegenerate K L
  set b' := (Algebra.traceForm K L).dualBasis hB b
  have hcoord : ∀ y τ, b.equivFun y τ = Algebra.trace K L (y * b' τ) := by
    intro y τ
    rw [Basis.equivFun_apply]
    conv_lhs => rw [← LinearMap.BilinForm.dualBasis_dualBasis hB (Algebra.traceForm_isSymm K) b]
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
  have htr : ∀ z : L, valuation L (algebraMap K L (Algebra.trace K L z)) ≤ valuation L z := by
    intro z
    rw [trace_eq_sum_automorphisms]
    exact (valuation L).map_sum_le fun σ _ => (valuation_algEquiv K L σ z).le
  obtain ⟨τ₀, hτ₀⟩ := Finite.exists_max fun τ => valuation L (b' τ)
  obtain ⟨k₁, hk₁⟩ := exists_pow_mul_le_one hr1 (valuation L (b 1))
  obtain ⟨k₂, hk₂⟩ := exists_pow_mul_le_one hr1 (valuation L (b' τ₀))
  have hpow : ∀ (a : K) (m : ℕ), valuation K a ≤ valuation K ϖ ^ m ↔
      valuation L (algebraMap K L a) ≤ r ^ m := by
    intro a m
    rw [hr_def, ← map_pow, ← map_pow, ← map_pow, valuation_algebraMap_le_iff]
  refine ⟨max k₁ k₂, fun n y hy => ?_, fun n y hy τ => ?_⟩
  · rw [← b.sum_equivFun y]
    refine (valuation L).map_sum_le fun τ _ => ?_
    rw [Algebra.smul_def, map_mul, IsGalois.normalBasis_apply, valuation_algEquiv]
    have h1 := (hpow _ _).1 (hy τ)
    calc valuation L (algebraMap K L (b.equivFun y τ)) * valuation L (b 1)
        ≤ r ^ (n + max k₁ k₂) * valuation L (b 1) := by gcongr
      _ = r ^ n * (valuation L (b 1) * r ^ max k₁ k₂) := by rw [pow_add]; ac_rfl
      _ ≤ r ^ n * 1 := by gcongr; exact hk₁ _ (le_max_left _ _)
      _ = r ^ n := mul_one _
  · rw [hpow, hcoord]
    calc valuation L (algebraMap K L (Algebra.trace K L (y * b' τ)))
        ≤ valuation L y * valuation L (b' τ) := (htr _).trans (map_mul _ _ _).le
      _ ≤ r ^ (n + max k₁ k₂) * valuation L (b' τ₀) := by gcongr; exact hτ₀ τ
      _ = r ^ n * (valuation L (b' τ₀) * r ^ max k₁ k₂) := by rw [pow_add]; ac_rfl
      _ ≤ r ^ n * 1 := by gcongr; exact hk₂ _ (le_max_right _ _)
      _ = r ^ n := mul_one _

variable {K L}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Divisibility by `ϖⁿ` in `𝒪[K]` in terms of the valuation. -/
theorem integer_pow_dvd_iff (ϖ t : 𝒪[K]) (n : ℕ) :
    ϖ ^ n ∣ t ↔ valuation K (t : K) ≤ valuation K (ϖ : K) ^ n := by
  rw [(Valuation.integer.integers (valuation K)).dvd_iff_le, map_pow, map_pow]
  rfl

/-- The normal-basis coordinates of `y ∈ ϖⁿ M`, divided by `ϖⁿ`. -/
noncomputable def normalBasisLatticeCoord (ϖ : 𝒪[K]) (hϖ : (ϖ : K) ≠ 0) (n : ℕ)
    (y : normalBasisLattice K L (ϖ : K) n) (τ : Gal(L/K)) : 𝒪[K] :=
  ⟨(IsGalois.normalBasis K L).equivFun y τ / (ϖ : K) ^ n, by
    rw [Valuation.mem_integer_iff, map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 ((valuation K).ne_zero_iff.2 hϖ)) _)]
    exact y.2 τ⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- The value of `LocalField.normalBasisLatticeCoord` in `K`. -/
theorem coe_normalBasisLatticeCoord (ϖ : 𝒪[K]) (hϖ : (ϖ : K) ≠ 0) (n : ℕ)
    (y : normalBasisLattice K L (ϖ : K) n) (τ : Gal(L/K)) :
    (normalBasisLatticeCoord ϖ hϖ n y τ : K) =
      (IsGalois.normalBasis K L).equivFun y τ / (ϖ : K) ^ n := rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- `LocalField.normalBasisLatticeCoord` is additive. -/
theorem normalBasisLatticeCoord_add (ϖ : 𝒪[K]) (hϖ : (ϖ : K) ≠ 0) (n : ℕ)
    (y z : normalBasisLattice K L (ϖ : K) n) (τ : Gal(L/K)) :
    normalBasisLatticeCoord ϖ hϖ n (y + z) τ =
      normalBasisLatticeCoord ϖ hϖ n y τ + normalBasisLatticeCoord ϖ hϖ n z τ := by
  apply Subtype.ext
  simp [coe_normalBasisLatticeCoord, add_div]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- `ϖᵐ` divides a reduced coordinate of `y ∈ ϖⁿ M` iff that coordinate of `y` lies in
`ϖᵐ⁺ⁿ 𝒪[K]`. -/
theorem normalBasisLatticeCoord_dvd_iff (ϖ : 𝒪[K]) (hϖ : (ϖ : K) ≠ 0) (n m : ℕ)
    (y : normalBasisLattice K L (ϖ : K) n) (τ : Gal(L/K)) :
    ϖ ^ m ∣ normalBasisLatticeCoord ϖ hϖ n y τ ↔
      valuation K ((IsGalois.normalBasis K L).equivFun y τ) ≤ valuation K (ϖ : K) ^ (m + n) := by
  have h0 : 0 < valuation K (ϖ : K) ^ n :=
    pow_pos (zero_lt_iff.2 ((valuation K).ne_zero_iff.2 hϖ)) _
  rw [integer_pow_dvd_iff, coe_normalBasisLatticeCoord, map_div₀, map_pow, div_le_iff₀ h0,
    pow_add]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- The reduced coordinates of `σ y` are those of `y`, translated by `σ⁻¹`. -/
theorem normalBasisLatticeCoord_algEquiv (ϖ : 𝒪[K]) (hϖ : (ϖ : K) ≠ 0) (n : ℕ)
    (σ : Gal(L/K)) (y : normalBasisLattice K L (ϖ : K) n)
    (hy : σ (y : L) ∈ normalBasisLattice K L (ϖ : K) n) (τ : Gal(L/K)) :
    normalBasisLatticeCoord ϖ hϖ n ⟨σ y, hy⟩ τ = normalBasisLatticeCoord ϖ hϖ n y (σ⁻¹ * τ) := by
  apply Subtype.ext
  simp only [coe_normalBasisLatticeCoord]
  rw [← AlgEquiv.smul_def, IsGalois.normalBasis_equivFun_smul]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- The lattices `ϖⁿ M` are `Gal(L/K)`-stable. -/
theorem algEquiv_mem_normalBasisLattice (ϖ : K) (n : ℕ) (σ : Gal(L/K)) {y : L}
    (hy : y ∈ normalBasisLattice K L ϖ n) : σ y ∈ normalBasisLattice K L ϖ n := by
  intro τ
  rw [← AlgEquiv.smul_def, IsGalois.normalBasis_equivFun_smul]
  exact hy _

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- The lattices `ϖⁿ M` decrease with `n`. -/
theorem normalBasisLattice_antitone (ϖ : K) (hϖ : valuation K ϖ ≤ 1) :
    Antitone (normalBasisLattice K L ϖ) := fun _ _ hmn _ hy τ =>
  (hy τ).trans (pow_le_pow_right_of_le_one' hϖ hmn)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- An element with coordinates in `ϖⁿ 𝒪[K]` lies in `ϖⁿ M`. -/
theorem symm_mem_normalBasisLattice (ϖ : 𝒪[K]) (n : ℕ) (a : Gal(L/K) → 𝒪[K]) :
    (IsGalois.normalBasis K L).equivFun.symm (fun τ => (ϖ : K) ^ n * a τ) ∈
      normalBasisLattice K L (ϖ : K) n := by
  intro τ
  rw [LinearEquiv.apply_symm_apply, map_mul, map_pow]
  exact mul_le_of_le_one_right' (a τ).2

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
    in
/-- Completeness of the lattice filtration: a sequence which is Cauchy for the filtration `ϖⁱ⁺ᵐ M`
converges for it (`𝒪[K]` is `𝓂[K]`-adically complete). -/
theorem exists_normalBasisLattice_limit (ϖ : 𝒪[K]) (hϖ : Irreducible ϖ) (m : ℕ) (y : ℕ → L)
    (hy : ∀ i j, i ≤ j → y j - y i ∈ normalBasisLattice K L (ϖ : K) (i + m)) :
    ∃ z, ∀ i, y i - z ∈ normalBasisLattice K L (ϖ : K) (i + m) := by
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  set c := (IsGalois.normalBasis K L).equivFun
  have hy0 : ∀ j, y j - y 0 ∈ normalBasisLattice K L (ϖ : K) m := fun j => by
    simpa using hy 0 j (Nat.zero_le j)
  let a : ℕ → Gal(L/K) → 𝒪[K] := fun j => normalBasisLatticeCoord ϖ hϖ0 m ⟨_, hy0 j⟩
  have hmax : ∀ i, (𝓂[K] ^ i • ⊤ : Submodule 𝒪[K] 𝒪[K]) = Ideal.span {ϖ ^ i} := fun i => by
    rw [smul_eq_mul, Ideal.mul_top, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlim : ∀ τ, ∃ b : 𝒪[K], ∀ i, ϖ ^ i ∣ a i τ - b := by
    intro τ
    obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := 𝓂[K]) (fun j => a j τ) fun {i j} hij => by
      rw [SModEq.sub_mem, hmax, Ideal.mem_span_singleton, ← dvd_neg, neg_sub]
      have hij' : y j - y i ∈ normalBasisLattice K L (ϖ : K) m :=
        normalBasisLattice_antitone (ϖ : K) ϖ.2 (Nat.le_add_left m i) (hy i j hij)
      have : a j τ - a i τ = normalBasisLatticeCoord ϖ hϖ0 m ⟨y j - y i, hij'⟩ τ := by
        apply Subtype.ext
        simp only [AddSubgroupClass.coe_sub, coe_normalBasisLatticeCoord, a, map_sub, Pi.sub_apply]
        ring
      rw [this, normalBasisLatticeCoord_dvd_iff]
      exact hy i j hij τ
    exact ⟨b, fun i => by
      have := hb i
      rwa [SModEq.sub_mem, hmax, Ideal.mem_span_singleton] at this⟩
  choose b hb using hlim
  refine ⟨y 0 + c.symm (fun τ => (ϖ : K) ^ m * b τ), fun i τ => ?_⟩
  have hb' := (integer_pow_dvd_iff _ _ _).1 (hb τ i)
  have heq : c (y i - (y 0 + c.symm fun τ => (ϖ : K) ^ m * b τ)) τ =
      (ϖ : K) ^ m * ((a i τ - b τ : 𝒪[K]) : K) := by
    simp only [map_sub, map_add, LinearEquiv.apply_symm_apply, Pi.sub_apply, Pi.add_apply,
      AddSubgroupClass.coe_sub, a, coe_normalBasisLatticeCoord]
    field_simp
    rw [sub_add_eq_sub_sub]
  rw [heq, map_mul, map_pow, pow_add, mul_comm (_ ^ i)]
  exact mul_le_mul_right hb' _

section Units

variable {ϖ : K} {k : ℕ}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- Elements of `ϖᵃ M` have valuation at most `v(ϖ)^(a - k)`. -/
theorem NormalBasisLatticeBound.valuation_le (hk : NormalBasisLatticeBound K L ϖ k) {a : ℕ}
    (ha : k ≤ a) {x : L} (hx : x ∈ normalBasisLattice K L ϖ a) :
    valuation L x ≤ valuation L (algebraMap K L ϖ) ^ (a - k) :=
  hk.1 _ _ (by rwa [Nat.sub_add_cancel ha])

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] in
/-- Elements of valuation at most `v(ϖ)^m` lie in `ϖᶜ M` for `c + k ≤ m`. -/
theorem NormalBasisLatticeBound.mem_of_valuation_le (hk : NormalBasisLatticeBound K L ϖ k)
    (hϖ : valuation K ϖ ≤ 1) {c m : ℕ} (hcm : c + k ≤ m) {x : L}
    (hx : valuation L x ≤ valuation L (algebraMap K L ϖ) ^ m) :
    x ∈ normalBasisLattice K L ϖ c := by
  have hr : valuation L (algebraMap K L ϖ) ≤ 1 := by
    simpa using (valuation_algebraMap_le_iff K L ϖ 1).2 (by simpa using hϖ)
  exact hk.2 _ _ (hx.trans (pow_le_pow_right_of_le_one' hr hcm))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] in
/-- `(ϖᵃ M)(ϖᵇ M) 𝒪[L] ⊆ ϖᶜ M` when `c + 3k ≤ a + b`. -/
theorem NormalBasisLatticeBound.mul_mem (hk : NormalBasisLatticeBound K L ϖ k)
    (hϖ : valuation K ϖ ≤ 1) {a b c : ℕ} (ha : k ≤ a) (hb : k ≤ b) (habc : c + 3 * k ≤ a + b)
    {x y z : L} (hx : x ∈ normalBasisLattice K L ϖ a) (hy : y ∈ normalBasisLattice K L ϖ b)
    (hz : valuation L z ≤ 1) : x * y * z ∈ normalBasisLattice K L ϖ c := by
  refine hk.mem_of_valuation_le hϖ (m := a - k + (b - k)) (by omega) ?_
  rw [map_mul, map_mul, pow_add]
  calc valuation L x * valuation L y * valuation L z ≤ valuation L x * valuation L y * 1 :=
        mul_le_mul_right hz _
    _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul' (hk.valuation_le ha hx) (hk.valuation_le hb hy)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] in
/-- `(ϖᵃ M) 𝒪[L] ⊆ ϖᶜ M` when `c + 2k ≤ a`. -/
theorem NormalBasisLatticeBound.mul_mem_of_valuation_le_one
    (hk : NormalBasisLatticeBound K L ϖ k) (hϖ : valuation K ϖ ≤ 1) {a c : ℕ}
    (hac : c + 2 * k ≤ a) {x z : L} (hx : x ∈ normalBasisLattice K L ϖ a)
    (hz : valuation L z ≤ 1) : x * z ∈ normalBasisLattice K L ϖ c := by
  refine hk.mem_of_valuation_le hϖ (m := a - k) (by omega) ?_
  rw [map_mul]
  exact (mul_le_mul_right hz _).trans ((mul_one _).le.trans (hk.valuation_le (by omega) hx))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] in
/-- Elements of `ϖᵃ M` have valuation `< 1` for `a > k`. -/
theorem NormalBasisLatticeBound.valuation_lt_one (hk : NormalBasisLatticeBound K L ϖ k)
    (hϖ : valuation K ϖ < 1) {a : ℕ} (ha : k + 1 ≤ a) {x : L}
    (hx : x ∈ normalBasisLattice K L ϖ a) : valuation L x < 1 :=
  (hk.valuation_le (by omega) hx).trans_lt
    (pow_lt_one₀ zero_le (valuation_algebraMap_lt_one K L hϖ) (by omega))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The lattice filtration is separated: `⋂ₙ ϖⁿ M = 0`. -/
theorem NormalBasisLatticeBound.eq_zero (hk : NormalBasisLatticeBound K L ϖ k)
    (hϖ : valuation K ϖ < 1) {x : L} (hx : ∀ n, x ∈ normalBasisLattice K L ϖ n) : x = 0 := by
  by_contra h
  obtain ⟨n, hn⟩ := exists_pow_lt₀ (valuation_algebraMap_lt_one K L hϖ)
    (Units.mk0 (valuation L x) ((valuation L).ne_zero_iff.2 h))
  exact (hk.1 n x (hx _)).not_gt (by simpa using hn)

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- An element of `L` of valuation `1` is a unit of `𝒪[L]`. -/
theorem exists_integerUnit_val_eq_of_valuation_eq_one (x : L) (hx : valuation L x = 1) :
    ∃ u : 𝒪[L]ˣ, ((u : 𝒪[L]) : L) = x := by
  let y : 𝒪[L] := ⟨x, by rw [Valuation.mem_integer_iff, hx]⟩
  exact ⟨((Valuation.integer.integers (valuation L)).isUnit_of_one' (x := y) hx).unit, rfl⟩

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- `1 + x` is a unit of `𝒪[L]` when `v(x) < 1`. -/
theorem exists_integerUnit_coe_eq_one_add (x : L) (hx : valuation L x < 1) :
    ∃ u : 𝒪[L]ˣ, ((u : 𝒪[L]) : L) = 1 + x :=
  exists_integerUnit_val_eq_of_valuation_eq_one _ ((valuation L).map_one_add_of_lt hx)

/-- The units `u ∈ 𝒪[L]ˣ` with `u - 1 ∈ ϖⁿ M`; a subgroup for `n` large. -/
def normalBasisUnits (ϖ : K) (n : ℕ) : Set 𝒪[L]ˣ :=
  {u | ((u : 𝒪[L]) : L) - 1 ∈ normalBasisLattice K L ϖ n}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- Membership in `1 + ϖⁿ M` is membership of `u - 1` in the lattice `ϖⁿ M`. -/
theorem mem_normalBasisUnits {n : ℕ} {u : 𝒪[L]ˣ} :
    u ∈ normalBasisUnits ϖ n ↔ ((u : 𝒪[L]) : L) - 1 ∈ normalBasisLattice K L ϖ n :=
  Iff.rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- `1 ∈ 1 + ϖⁿ M`. -/
theorem one_mem_normalBasisUnits (n : ℕ) : (1 : 𝒪[L]ˣ) ∈ normalBasisUnits (L := L) ϖ n := by
  simp [normalBasisUnits, zero_mem]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] in
/-- Modulo `ϖⁿ⁺¹ M`, multiplication on `1 + ϖⁿ M` is addition of `u - 1` (for `n > 3k`). -/
theorem NormalBasisLatticeBound.mul_sub_mem (hk : NormalBasisLatticeBound K L ϖ k)
    (hϖ : valuation K ϖ ≤ 1) {n : ℕ} (hn : 3 * k + 1 ≤ n) {u w : 𝒪[L]ˣ}
    (hu : u ∈ normalBasisUnits ϖ n) (hw : w ∈ normalBasisUnits ϖ n) :
    ((u * w : 𝒪[L]ˣ) : 𝒪[L]) - 1 - ((((u : 𝒪[L]) : L) - 1) + (((w : 𝒪[L]) : L) - 1)) ∈
      normalBasisLattice K L ϖ (n + 1) := by
  have := hk.mul_mem hϖ (by omega) (by omega) (c := n + 1) (by omega) hu hw (z := 1) (by simp)
  convert this using 1
  push_cast
  ring

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] in
/-- `1 + ϖⁿ M` is closed under multiplication for `n > 3k`. -/
theorem NormalBasisLatticeBound.mul_mem_normalBasisUnits (hk : NormalBasisLatticeBound K L ϖ k)
    (hϖ : valuation K ϖ ≤ 1) {n : ℕ} (hn : 3 * k + 1 ≤ n) {u w : 𝒪[L]ˣ}
    (hu : u ∈ normalBasisUnits ϖ n) (hw : w ∈ normalBasisUnits ϖ n) :
    u * w ∈ normalBasisUnits ϖ n := by
  have h := hk.mul_sub_mem hϖ hn hu hw
  have h' := normalBasisLattice_antitone ϖ hϖ (Nat.le_succ n) h
  have := add_mem h' (add_mem hu hw)
  simpa [normalBasisUnits] using this

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- `u * u⁻¹ = 1` for a unit of `𝒪[L]`, viewed in `L`. -/
theorem integerUnit_mul_inv_val (u : 𝒪[L]ˣ) :
    ((u : 𝒪[L]) : L) * (((u⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) : L) = 1 := by
  rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] in
/-- `1 + ϖⁿ M` is closed under inversion for `n > 3k`. -/
theorem NormalBasisLatticeBound.inv_mem_normalBasisUnits (hk : NormalBasisLatticeBound K L ϖ k)
    (hϖ : valuation K ϖ ≤ 1) {n : ℕ} (hn : 3 * k + 1 ≤ n) {u : 𝒪[L]ˣ}
    (hu : u ∈ normalBasisUnits ϖ n) : u⁻¹ ∈ normalBasisUnits ϖ n := by
  have h := hk.mul_mem hϖ (by omega) (by omega) (c := n) (by omega) hu hu
    (z := ((u⁻¹ : 𝒪[L]ˣ) : 𝒪[L])) (u⁻¹ : 𝒪[L]ˣ).1.2
  have := add_mem (neg_mem hu) h
  rw [mem_normalBasisUnits]
  convert this using 1
  linear_combination (2 - ((u : 𝒪[L]) : L)) * integerUnit_mul_inv_val u

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- `1 + ϖⁿ M` is `Gal(L/K)`-stable. -/
theorem algEquiv_mem_normalBasisUnits (σ : Gal(L/K)) {n : ℕ} {u w : 𝒪[L]ˣ}
    (hu : u ∈ normalBasisUnits ϖ n) (hw : ((w : 𝒪[L]) : L) = σ ((u : 𝒪[L]) : L)) :
    w ∈ normalBasisUnits ϖ n := by
  have := algEquiv_mem_normalBasisLattice ϖ n σ hu
  rwa [map_sub, map_one, ← hw] at this

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- Completeness of the multiplicative filtration `1 + ϖᴺ⁺ⁱ M` (for `N > 3k`). -/
theorem NormalBasisLatticeBound.exists_normalBasisUnits_limit {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (hk : NormalBasisLatticeBound K L (ϖ : K) k) {N : ℕ} (hN : 3 * k + 1 ≤ N) (u : ℕ → 𝒪[L]ˣ)
    (hu : ∀ i j, i ≤ j → u j * (u i)⁻¹ ∈ normalBasisUnits (ϖ : K) (N + i)) :
    ∃ w : 𝒪[L]ˣ, ∀ i, u i * w⁻¹ ∈ normalBasisUnits (ϖ : K) (N + i) := by
  have hϖ1 : valuation K (ϖ : K) < 1 :=
    (Valuation.integer.integers (valuation K)).valuation_irreducible_lt_one hϖ
  have hϖle := hϖ1.le
  set y : ℕ → L := fun i => ((u i : 𝒪[L]) : L) with hy_def
  set m := N - 2 * k with hm
  have hy : ∀ i j, i ≤ j → y j - y i ∈ normalBasisLattice K L (ϖ : K) (i + m) := by
    intro i j hij
    have h := hk.mul_mem_of_valuation_le_one hϖle (a := N + i) (c := i + m) (by omega)
      (hu i j hij) (z := y i) (u i).1.2
    convert h using 1
    have h1 := integerUnit_mul_inv_val (u i)
    simp only [hy_def, Units.val_mul, Subring.coe_mul]
    linear_combination (-((u j : 𝒪[L]) : L)) * h1
  obtain ⟨z, hz⟩ := exists_normalBasisLattice_limit ϖ hϖ m y hy
  have hz0 : valuation L (z - y 0) < 1 := by
    rw [Valuation.map_sub_swap]
    exact hk.valuation_lt_one hϖ1 (a := 0 + m) (by omega) (hz 0)
  have hy0 : valuation L (y 0) = 1 :=
    (Valuation.integer.integers (valuation L)).valuation_unit (u 0)
  have hzv : valuation L z = 1 := by
    have := (valuation L).map_add_eq_of_lt_left (x := y 0) (y := z - y 0) (by rwa [hy0])
    rwa [add_sub_cancel, hy0] at this
  obtain ⟨w, hw⟩ := exists_integerUnit_val_eq_of_valuation_eq_one z hzv
  refine ⟨w, fun i => ?_⟩
  have key : w * (u i)⁻¹ ∈ normalBasisUnits (ϖ : K) (N + i) := by
    have h1 := hu i (i + 2 * N) (by omega)
    have h2 := hk.mul_mem_of_valuation_le_one hϖle (a := i + 2 * N + m) (c := N + i)
      (by omega) (neg_mem (hz (i + 2 * N))) (z := (((u i)⁻¹ : 𝒪[L]ˣ) : 𝒪[L])) ((u i)⁻¹).1.2
    have := add_mem h1 h2
    rw [mem_normalBasisUnits]
    convert this using 1
    simp only [hy_def, Units.val_mul, Subring.coe_mul, hw]
    ring
  have := hk.inv_mem_normalBasisUnits hϖle (by omega) key
  rwa [mul_inv_rev, inv_inv] at this

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- `LocalField.normalBasisLatticeCoord` commutes with subtraction. -/
theorem normalBasisLatticeCoord_sub (ϖ : 𝒪[K]) (hϖ : (ϖ : K) ≠ 0) (n : ℕ)
    (y z : normalBasisLattice K L (ϖ : K) n) (τ : Gal(L/K)) :
    normalBasisLatticeCoord ϖ hϖ n (y - z) τ =
      normalBasisLatticeCoord ϖ hϖ n y τ - normalBasisLatticeCoord ϖ hϖ n z τ := by
  apply Subtype.ext
  simp [coe_normalBasisLatticeCoord, sub_div]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- `LocalField.normalBasisLatticeCoord` only depends on the underlying element of `L`. -/
theorem normalBasisLatticeCoord_congr (ϖ : 𝒪[K]) (hϖ : (ϖ : K) ≠ 0) (n : ℕ) {y z : L}
    (h : y = z) (hy : y ∈ normalBasisLattice K L (ϖ : K) n)
    (hz : z ∈ normalBasisLattice K L (ϖ : K) n) (τ : Gal(L/K)) :
    normalBasisLatticeCoord ϖ hϖ n ⟨y, hy⟩ τ = normalBasisLatticeCoord ϖ hϖ n ⟨z, hz⟩ τ := by
  subst h
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- Two elements of `ϖⁿ M` have the same reduced coordinates modulo `ϖ` iff their difference has
coordinates in `ϖⁿ⁺¹ 𝒪[K]`. -/
theorem mk_normalBasisLatticeCoord_eq_iff (ϖ : 𝒪[K]) (hϖ : (ϖ : K) ≠ 0) (n : ℕ)
    (y z : normalBasisLattice K L (ϖ : K) n) (τ : Gal(L/K)) :
    Ideal.Quotient.mk (Ideal.span {ϖ}) (normalBasisLatticeCoord ϖ hϖ n y τ) =
        Ideal.Quotient.mk (Ideal.span {ϖ}) (normalBasisLatticeCoord ϖ hϖ n z τ) ↔
      valuation K ((IsGalois.normalBasis K L).equivFun ((y : L) - z) τ) ≤
        valuation K (ϖ : K) ^ (n + 1) := by
  have h := normalBasisLatticeCoord_dvd_iff ϖ hϖ n 1 (y - z) τ
  rw [pow_one, add_comm 1 n] at h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← normalBasisLatticeCoord_sub, h]
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in
/-- The reduced coordinates of `y ∈ ϖⁿ M` vanish modulo `ϖ` iff `y ∈ ϖⁿ⁺¹ M`. -/
theorem mk_normalBasisLatticeCoord_eq_zero_iff (ϖ : 𝒪[K]) (hϖ : (ϖ : K) ≠ 0) (n : ℕ)
    (y : normalBasisLattice K L (ϖ : K) n) (τ : Gal(L/K)) :
    Ideal.Quotient.mk (Ideal.span {ϖ}) (normalBasisLatticeCoord ϖ hϖ n y τ) = 0 ↔
      valuation K ((IsGalois.normalBasis K L).equivFun y τ) ≤ valuation K (ϖ : K) ^ (n + 1) := by
  have h := normalBasisLatticeCoord_dvd_iff ϖ hϖ n 1 y τ
  rw [pow_one, add_comm 1 n] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, h]

end Units

end ExistsTateTrivialUnitsSubgroup

/-- For `L / K` finite Galois there is an open, finite-index, `Gal(L/K)`-stable subgroup
`V ≤ 𝒪[L]ˣ` which is Tate-trivial: `Ĥ^q(H, V) = 0` for every subgroup `H ≤ Gal(L/K)` and every
`q ∈ ℤ`. -/
-- blueprint: thm:exists-tateTrivial-units-subgroup
theorem exists_tateTrivial_unitsSubgroup [IsGalois K L] :
    ∃ V : Subrepresentation (integerUnitsRep K L).ρ,
      IsOpen {u : 𝒪[L]ˣ | Additive.ofMul u ∈ V} ∧
        V.toSubmodule.toAddSubgroup.FiniteIndex ∧
        groupCohomology.TateTrivial (Rep.of V.toRepresentation) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ1 : valuation K (ϖ : K) < 1 :=
    (Valuation.integer.integers (valuation K)).valuation_irreducible_lt_one hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨k, hk⟩ := exists_normalBasisLatticeBound K L (ϖ : K) hϖ1
  set N := 3 * k + 1 with hN
  let S : ℕ → Subgroup 𝒪[L]ˣ := fun s =>
    { carrier := normalBasisUnits (ϖ : K) (N + s)
      mul_mem' := fun hu hw => hk.mul_mem_normalBasisUnits hϖ1.le (by omega) hu hw
      one_mem' := one_mem_normalBasisUnits _
      inv_mem' := fun hu => hk.inv_mem_normalBasisUnits hϖ1.le (by omega) hu }
  have hSanti : ∀ {s t}, s ≤ t → S t ≤ S s := fun hst _ hu =>
    normalBasisLattice_antitone (ϖ : K) hϖ1.le (by omega) hu
  have hSσ : ∀ s (σ : Gal(L/K)) (x : Additive 𝒪[L]ˣ), x.toMul ∈ S s →
      ((integerUnitsRep K L).ρ σ x).toMul ∈ S s := fun _ σ _ hx =>
    algEquiv_mem_normalBasisUnits σ hx rfl
  let V : Subrepresentation (integerUnitsRep K L).ρ :=
    ⟨(Subgroup.toAddSubgroup (S 0)).toIntSubmodule, fun σ x hx => hSσ 0 σ x hx⟩
  have hopen : IsOpen (S 0 : Set 𝒪[L]ˣ) := by
    refine Subgroup.isOpen_of_mem_nhds (S 0) (g := 1) ?_
    have hr0 : valuation L (algebraMap K L (ϖ : K)) ≠ 0 := by simp [hϖ0]
    have hcont : Continuous fun u : 𝒪[L]ˣ => ((u : 𝒪[L]) : L) :=
      continuous_subtype_val.comp Units.continuous_val
    have hmem : {x : L | valuation L (x - 1) <
        ((Units.mk0 _ (pow_ne_zero (N + k) hr0) : (ValueGroupWithZero L)ˣ) :
          ValueGroupWithZero L)} ∈ nhds ((((1 : 𝒪[L]ˣ) : 𝒪[L]) : L)) :=
      IsValuativeTopology.mem_nhds_iff'.2
        ⟨Units.mk0 _ (pow_ne_zero (N + k) hr0), fun x hx => by simpa using hx⟩
    refine Filter.mem_of_superset (hcont.continuousAt.preimage_mem_nhds hmem) fun u hu => ?_
    exact hk.2 N _ (le_of_lt (by simpa using hu))
  refine ⟨V, hopen, ?_, ?_⟩
  · have : Finite (𝒪[L]ˣ ⧸ S 0) := Subgroup.quotient_finite_of_isOpen _ hopen
    have : (S 0).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact ⟨Subgroup.index_toAddSubgroup.trans_ne Subgroup.FiniteIndex.index_ne_zero⟩
  let F : ℕ → Subrepresentation (Rep.of V.toRepresentation).ρ := fun s =>
    ⟨(Subgroup.toAddSubgroup (S s)).toIntSubmodule.comap V.toSubmodule.subtype,
      fun σ x hx => hSσ s σ x.1 hx⟩
  let toU : Rep.of V.toRepresentation → 𝒪[L]ˣ := fun x => Additive.toMul (x.1 : Additive 𝒪[L]ˣ)
  have hmemFU : ∀ s x, x ∈ (F s).toSubmodule ↔ toU x ∈ normalBasisUnits (ϖ : K) (N + s) :=
    fun _ _ => Iff.rfl
  have hsub : ∀ x y, toU (x - y) = toU x * (toU y)⁻¹ := fun x y => div_eq_mul_inv (toU x) (toU y)
  refine groupCohomology.tateTrivial_of_isComplete_filtration _ F ?_ ?_ ?_ ?_ ?_
  · apply Subrepresentation.toSubmodule_injective
    exact Submodule.eq_top_iff'.2 fun x => x.2
  · intro s t hst x hx
    exact hSanti hst hx
  · intro x hx
    have h1 : ((toU x : 𝒪[L]) : L) - 1 = 0 :=
      hk.eq_zero hϖ1 fun n =>
        normalBasisLattice_antitone (ϖ : K) hϖ1.le (by omega : n ≤ N + n) (hx n)
    have h2 : toU x = 1 := by
      apply Units.ext
      apply Subtype.ext
      simpa [sub_eq_zero] using h1
    exact Subtype.ext (Additive.toMul.injective h2)
  · intro f hf
    obtain ⟨w, hw⟩ := hk.exists_normalBasisUnits_limit hϖ (N := N) (by omega)
      (fun i => toU (f i)) fun i j hij => by
        have h : toU (f j - f i) ∈ normalBasisUnits (ϖ : K) (N + i) := hf hij
        rwa [hsub] at h
    have hw0 : w ∈ S 0 := by
      have h0 : toU (f 0) ∈ S 0 := (f 0).2
      have := (S 0).mul_mem ((S 0).inv_mem (hw 0)) h0
      rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at this
    let x : Rep.of V.toRepresentation := ⟨Additive.ofMul w, hw0⟩
    have hx : toU x = w := rfl
    refine ⟨x, fun i => ?_⟩
    have key : toU (f i - x) ∈ normalBasisUnits (ϖ : K) (N + i) := by
      rw [hsub, hx]
      exact hw i
    exact key
  · intro s
    set n := N + s with hn
    let A := 𝒪[K] ⧸ Ideal.span {ϖ}
    have hmemF : ∀ x : (F s).toSubmodule,
        ((toU x.1 : 𝒪[L]) : L) - 1 ∈ normalBasisLattice K L (ϖ : K) n := fun x => x.2
    let ψ0 : (F s).toSubmodule → (Gal(L/K) → A) := fun x τ =>
      Ideal.Quotient.mk _ (normalBasisLatticeCoord ϖ hϖ0 n ⟨_, hmemF x⟩ τ)
    have hadd : ∀ x y, ψ0 (x + y) = ψ0 x + ψ0 y := by
      intro x y
      funext τ
      simp only [Pi.add_apply, ψ0, ← map_add, ← normalBasisLatticeCoord_add]
      rw [mk_normalBasisLatticeCoord_eq_iff]
      exact hk.mul_sub_mem hϖ1.le (by omega) (hmemF x) (hmemF y) τ
    let : Module ℤ (F s).toSubmodule := (F s).toSubmodule.module
    let ψ : (F s).toSubmodule →ₗ[ℤ] (Gal(L/K) → A) :=
      { toFun := ψ0
        map_add' := hadd
        map_smul' := fun z x => (AddMonoidHom.mk' ψ0 hadd).toIntLinearMap.map_smul z x }
    have hψ : ∀ x τ, ψ x τ =
        Ideal.Quotient.mk _ (normalBasisLatticeCoord ϖ hϖ0 n ⟨_, hmemF x⟩ τ) := fun _ _ => rfl
    have hker : (F (s + 1)).toSubmodule.comap (F s).toSubmodule.subtype = LinearMap.ker ψ := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, hmemFU,
        mem_normalBasisUnits, funext_iff, mem_normalBasisLattice_iff]
      refine forall_congr' fun τ => ?_
      rw [Pi.zero_apply, hψ]
      exact (mk_normalBasisLatticeCoord_eq_zero_iff ϖ hϖ0 n ⟨_, hmemF x⟩ τ).symm
    have hsurj : Function.Surjective ψ := by
      intro g
      choose a ha using fun τ => Ideal.Quotient.mk_surjective (g τ)
      set y := (IsGalois.normalBasis K L).equivFun.symm (fun τ => (ϖ : K) ^ n * a τ) with hy_def
      have hy : y ∈ normalBasisLattice K L (ϖ : K) n := symm_mem_normalBasisLattice ϖ n a
      obtain ⟨w, hw⟩ := exists_integerUnit_coe_eq_one_add y (hk.valuation_lt_one hϖ1 (by omega) hy)
      have hwS : w ∈ S s := mem_normalBasisUnits.2 (by rwa [hw, add_sub_cancel_left])
      have hw0 : w ∈ S 0 := hSanti (Nat.zero_le s) hwS
      let x0 : Rep.of V.toRepresentation := ⟨Additive.ofMul w, hw0⟩
      let x : (F s).toSubmodule := ⟨x0, hwS⟩
      refine ⟨x, funext fun τ => ?_⟩
      have hxw : toU x.1 = w := rfl
      rw [hψ, ← ha τ]
      congr 1
      apply Subtype.ext
      rw [coe_normalBasisLatticeCoord]
      simp only [hxw]
      rw [hw, add_sub_cancel_left, hy_def, LinearEquiv.apply_symm_apply]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ hϖ0)
    refine groupCohomology.tateTrivial_of_isInduced ⟨Rep.trivial ℤ Gal(L/K) A, ⟨?_⟩⟩
    refine Rep.mkIso (.mk ((Submodule.quotEquivOfEq _ _ hker).trans
      (ψ.quotKerEquivOfSurjective hsurj)) fun σ => ?_)
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => funext fun τ => ?_)
    -- `-implicitDefEqProofs`: each rewrite enters the term as its lemma, not as a defeq cast
    simp -implicitDefEqProofs only [LinearMap.comp_apply, Submodule.mkQ_apply,
      Subrepresentation.subquotient_apply_mk, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk,
      TateCohomology.indRep_apply, Representation.trivial_apply]
    have hσx : ((toU ((F s).toRepresentation σ x).1 : 𝒪[L]) : L) - 1 =
        σ (((toU x.1 : 𝒪[L]) : L) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [hψ, hψ, ← normalBasisLatticeCoord_algEquiv ϖ hϖ0 n σ ⟨_, hmemF x⟩
      (algEquiv_mem_normalBasisLattice _ _ σ (hmemF x)),
      normalBasisLatticeCoord_congr ϖ hϖ0 n hσx]

/-- A finite `G`-module (`G` finite cyclic) has finite `Ĥ⁰` and `Ĥ⁻¹`: both are subquotients of
the module, of positive order `herbrandIndex`. -/
-- blueprint: thm:herbrand-units
theorem _root_.groupCohomology.herbrandGDefined_of_finite {G : Type} [CommGroup G] [Finite G]
    (A : Rep ℤ G) [Finite A.V] (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    groupCohomology.HerbrandGDefined A := by
  have hpos : ∀ f g : A.V →+ A.V, groupCohomology.herbrandIndex f g ≠ 0 := fun _ _ =>
    Nat.card_pos.ne'
  refine ⟨Nat.finite_of_card_ne_zero ?_, Nat.finite_of_card_ne_zero ?_⟩
  · rw [groupCohomology.natCard_tateCohomology_zero_eq A σ hσ]
    exact hpos _ _
  · rw [groupCohomology.natCard_tateCohomology_negOne_eq A σ hσ]
    exact hpos _ _

/-- A Tate-trivial `G`-module (`G` finite abelian) has `Ĥ⁰ = Ĥ⁻¹ = 0`, so its Herbrand quotient is
defined and equal to `1`. -/
-- blueprint: thm:herbrand-units
theorem _root_.groupCohomology.herbrandGDefined_and_herbrandG_eq_one_of_tateTrivial {G : Type}
    [CommGroup G] [Finite G] (A : Rep ℤ G) (hA : groupCohomology.TateTrivial A) :
    groupCohomology.HerbrandGDefined A ∧ groupCohomology.herbrandG A = 1 := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype ↥(⊤ : Subgroup G) := Fintype.ofFinite _
  have h0 := (hA ⊤ 0).of_iso (TateCohomology.tateCohomologyResTopIso A 0).symm
  have h1 := (hA ⊤ (-1)).of_iso (TateCohomology.tateCohomologyResTopIso A (-1)).symm
  have := ModuleCat.subsingleton_of_isZero h0
  have := ModuleCat.subsingleton_of_isZero h1
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [groupCohomology.herbrandG, Nat.card_unique, Nat.card_unique]
  simp

/-- For `G` finite cyclic, `Ĥ⁰(G, ℤ) = ℤ/|G|` and `Ĥ⁻¹(G, ℤ) = 0`, so `h(ℤ) = |G|`. -/
-- blueprint: thm:herbrand-units
theorem _root_.groupCohomology.herbrandGDefined_trivial_int_and_herbrandG_eq_card {G : Type}
    [CommGroup G] [Finite G] (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    groupCohomology.HerbrandGDefined (Rep.trivial ℤ G ℤ) ∧
      groupCohomology.herbrandG (Rep.trivial ℤ G ℤ) = Nat.card G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  -- `Ĥ⁰(G, ℤ) ≅ coker (N_G) ≅ ℤ/|G|`.
  let e := TateCohomology.tateCohomologyIsoNormQuotient (Rep.trivial ℤ G ℤ) ≪≫
    TateCohomology.cokernelTateH0NormTrivialIsoZMod G
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hcard0 : Nat.card (tateCohomology (Rep.trivial ℤ G ℤ) 0) = Nat.card G := by
    rw [Nat.card_congr e.toLinearEquiv.toEquiv, Nat.card_zmod]
  -- `N_G` is multiplication by `|G|` on `ℤ`, so `ker N_G = 0` and `Ĥ⁻¹(G, ℤ) = 0`.
  have hker : ∀ x : (groupCohomology.normEnd (Rep.trivial ℤ G ℤ)).ker, x = 0 := by
    rintro ⟨x, hx⟩
    rw [AddMonoidHom.mem_ker, groupCohomology.normEnd_apply] at hx
    simp only [Representation.trivial_apply, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at hx
    have hx' : (Nat.card G : ℤ) * (x : ℤ) = 0 := by rw [← nsmul_eq_mul]; exact hx
    exact Subtype.ext ((mul_eq_zero.1 hx').resolve_left (by exact_mod_cast Nat.card_pos.ne'))
  have hcard1 : Nat.card (tateCohomology (Rep.trivial ℤ G ℤ) (-1)) = 1 := by
    rw [groupCohomology.natCard_tateCohomology_negOne_eq _ σ hσ, groupCohomology.herbrandIndex,
      Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, inferInstance⟩
    induction a using QuotientAddGroup.induction_on with | H a => ?_
    induction b using QuotientAddGroup.induction_on with | H b => ?_
    rw [hker a, hker b]
  refine ⟨⟨Nat.finite_of_card_ne_zero (by rw [hcard0]; exact Nat.card_pos.ne'),
    Nat.finite_of_card_ne_zero (by rw [hcard1]; exact one_ne_zero)⟩, ?_⟩
  rw [groupCohomology.herbrandG, hcard0, hcard1]
  simp

/-- For `L / K` cyclic, the Herbrand quotient of `𝒪[L]ˣ` is defined and equal to `1`: for the
Tate-trivial finite-index subgroup `V` of `LocalField.exists_tateTrivial_unitsSubgroup`,
`h(𝒪[L]ˣ) = h(V) h(𝒪[L]ˣ / V) = 1 · 1`. -/
-- blueprint: thm:herbrand-units
theorem herbrandGDefined_and_herbrandG_eq_one_integerUnits [IsGalois K L] [IsCyclic Gal(L/K)] :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (integerUnitsRep K L) ∧
      groupCohomology.herbrandG (integerUnitsRep K L) = 1 := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨V, -, hVfin, hVtriv⟩ := exists_tateTrivial_unitsSubgroup K L
  have hle : ∀ g, V.toSubmodule ≤ V.toSubmodule.comap ((integerUnitsRep K L).ρ g) :=
    fun g _ hx => V.apply_mem_toSubmodule g hx
  -- The short exact sequence `0 → V → 𝒪[L]ˣ → 𝒪[L]ˣ / V → 0`.
  let S : ShortComplex (Rep ℤ Gal(L/K)) :=
    { X₁ := Rep.of V.toRepresentation
      X₂ := integerUnitsRep K L
      X₃ := Rep.quotient (integerUnitsRep K L) V.toSubmodule hle
      f := Rep.ofHom ⟨V.toSubmodule.subtype, fun _ => rfl⟩
      g := Rep.mkQ (integerUnitsRep K L) V.toSubmodule hle
      zero := by ext x; exact (Submodule.Quotient.mk_eq_zero _).2 x.2 }
  have hS : S.ShortExact :=
    { exact := (forget₂ (Rep ℤ Gal(L/K)) (ModuleCat ℤ)).reflects_exact_of_faithful _ <|
        (ShortComplex.moduleCat_exact_iff _).2
        fun x hx => ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).1 hx⟩, rfl⟩
      mono_f := (Rep.mono_iff_injective _).2 fun _ _ h => Subtype.ext h
      epi_g := (Rep.epi_iff_surjective _).2 <| Submodule.mkQ_surjective _ }
  have : Finite S.X₃ :=
    AddSubgroup.finite_quotient_of_finiteIndex (H := V.toSubmodule.toAddSubgroup)
  obtain ⟨h1, h1'⟩ :=
    groupCohomology.herbrandGDefined_and_herbrandG_eq_one_of_tateTrivial S.X₁ hVtriv
  obtain ⟨-, h2, -, h⟩ := groupCohomology.herbrandG_mul (groupCohomology.chi0 σ hσ) σ hσ
    (groupCohomology.span_chi0 σ hσ) hS
    (Or.inr (Or.inr ⟨h1, groupCohomology.herbrandGDefined_of_finite S.X₃ σ hσ⟩))
  refine ⟨h2, h.trans ?_⟩
  rw [h1', groupCohomology.herbrandG_eq_one_of_finite S.X₃ σ hσ, mul_one]

/-- For `L / K` cyclic, the Herbrand quotient of `𝒪[L]ˣ` is `1`. -/
-- blueprint: thm:herbrand-units
theorem herbrandG_integerUnits [IsGalois K L] [IsCyclic Gal(L/K)] :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.herbrandG (integerUnitsRep K L) = 1 :=
  (herbrandGDefined_and_herbrandG_eq_one_integerUnits K L).2

/-- For `L / K` cyclic of degree `n`, the Herbrand quotient of `Lˣ` is `n`. -/
-- blueprint: thm:herbrand-units
theorem herbrandG_units [IsGalois K L] [IsCyclic Gal(L/K)] :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.herbrandG (Rep.ofAlgebraAutOnUnits K L) = finrank K L := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨h1, h1'⟩ := herbrandGDefined_and_herbrandG_eq_one_integerUnits K L
  obtain ⟨h3, h3'⟩ := groupCohomology.herbrandGDefined_trivial_int_and_herbrandG_eq_card σ hσ
  -- The valuation sequence `0 → 𝒪[L]ˣ → Lˣ → ℤ → 0` and multiplicativity.
  obtain ⟨-, -, -, h⟩ := groupCohomology.herbrandG_mul (groupCohomology.chi0 σ hσ) σ hσ
    (groupCohomology.span_chi0 σ hσ) (unitsShortComplex_shortExact K L)
    (Or.inr (Or.inr ⟨h1, h3⟩))
  refine h.trans ?_
  rw [unitsShortComplex, h1', h3', one_mul, IsGalois.card_aut_eq_finrank]

/-- **The cyclic case**: for `L / K` cyclic, `|H²(Gal(L/K), Lˣ)| = [L : K]`. -/
-- blueprint: thm:h2-card-cyclic
theorem natCard_H2_units_of_isCyclic [IsGalois K L] [IsCyclic Gal(L/K)] :
    Nat.card (groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) = finrank K L := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  -- CFT_clean's Tate API binds `Fintype` through `Fintype.ofFinite`.
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  -- `h(Lˣ) = |Ĥ⁰| / |Ĥ⁻¹| = [L : K]`.
  have h := herbrandG_units K L
  set A := Rep.ofAlgebraAutOnUnits K L
  have hχ := groupCohomology.span_chi0 σ hσ
  -- Periodicity: `Ĥ² ≅ Ĥ⁰` and `Ĥ¹ ≅ Ĥ⁻¹`.
  obtain ⟨e2⟩ := groupCohomology.tateCohomology_periodic_iso _ σ hσ hχ A 0 1
  obtain ⟨e1⟩ := groupCohomology.tateCohomology_periodic_iso _ σ hσ hχ A (-1) 1
  -- In positive degrees Tate cohomology is group cohomology.
  have hH2 : Nat.card (groupCohomology A 2) = Nat.card (tateCohomology A 0) :=
    Nat.card_congr (e2.symm ≪≫
      TateCohomology.tateCohomologyIsoGroupCohomology A 2).toLinearEquiv.toEquiv |>.symm
  -- Hilbert 90: `Ĥ⁻¹ ≅ Ĥ¹ = H¹ = 0`.
  have hH1 : Nat.card (tateCohomology A (-1)) = 1 :=
    (Nat.card_congr (e1.symm ≪≫
      TateCohomology.tateCohomologyIsoGroupCohomology A 1).toLinearEquiv.toEquiv).trans
      (Nat.card_unique (α := groupCohomology.H1 A))
  rw [groupCohomology.herbrandG, hH1, Nat.cast_one, div_one] at h
  rw [hH2]
  exact_mod_cast h

/-- The cyclic layers of `Lˣ`: for `M / F` finite Galois over a local field `F` and `N ⊴ Gal(M/F)`
with cyclic quotient, `|H²(Gal(M/F) ⧸ N, (Mˣ)ᴺ)| = [Gal(M/F) : N]`. Along
`IsGalois.unitsRepInvariantsIso` this is `LocalField.natCard_H2_units_of_isCyclic` for the cyclic
extension `Mᴺ / F`, with `Mᴺ` carrying its local-field structure
`LocalField.valuativeRelOfFinite`. -/
-- blueprint: thm:h2-card-dvd
theorem natCard_H2_quotientToInvariants_units_of_isCyclic (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (M : Type) [Field M] [Algebra F M]
    [FiniteDimensional F M] [IsGalois F M] (N : Subgroup Gal(M/F)) [N.Normal]
    [IsCyclic (Gal(M/F) ⧸ N)] :
    Nat.card (groupCohomology (Rep.quotientToInvariants (Rep.ofAlgebraAutOnUnits F M) N) 2) =
      N.index := by
  set E := IntermediateField.fixedField N
  let e := IsGalois.normalAutEquivQuotient N
  have : IsCyclic Gal(E/F) := isCyclic_of_surjective e.toMonoidHom e.surjective
  let := valuativeRelOfFinite F E
  let := ValuativeRel.topologicalSpace E
  have := isNonarchimedeanLocalField_of_finite F E
  have := valuativeExtension_valuativeRelOfFinite F E
  let i : groupCohomology (Rep.quotientToInvariants (Rep.ofAlgebraAutOnUnits F M) N) 2 ≅
      groupCohomology (Rep.res e.toMonoidHom (Rep.ofAlgebraAutOnUnits F E)) 2 :=
    (groupCohomology.functor ℤ _ 2).mapIso (IsGalois.unitsRepInvariantsIso F M N)
  rw [Nat.card_congr (i ≪≫ groupCohomology.mapIso e (LinearEquiv.refl ℤ _) (fun _ => rfl)
    2).toLinearEquiv.toEquiv, natCard_H2_units_of_isCyclic F E, ← IsGalois.card_aut_eq_finrank,
    Subgroup.index, Nat.card_congr e.toEquiv]

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension K L] in
/-- For `L / K` finite Galois, `|H²(Gal(L/K), Lˣ)|` divides `[L : K]`. -/
-- blueprint: thm:h2-card-dvd
theorem natCard_H2_units_dvd [IsGalois K L] :
    Nat.card (groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) ∣ finrank K L := by
  open IntermediateField in
  rw [← IsGalois.card_aut_eq_finrank]
  refine groupCohomology.natCard_H2_dvd_of_cyclic_layers _ (fun N => ?_) fun H N hNH _ hcyc => ?_
  · -- Hilbert 90 for `L / Lᴺ`, along `N ≃* Gal(L/Lᴺ)`.
    refine Limits.IsZero.of_iso ?_ (groupCohomology.mapIso (subgroupEquivAlgEquiv N)
      (B := Rep.res N.subtype (Rep.ofAlgebraAutOnUnits K L))
      (A := Rep.ofAlgebraAutOnUnits (fixedField N) L) (LinearEquiv.refl ℤ _) (fun _ => rfl) 1)
    exact ModuleCat.isZero_iff_subsingleton.2
      (inferInstanceAs (Subsingleton (groupCohomology.H1 _)))
  · -- Rebase the layer `N ≤ H` over `F = Lᴴ`, along `H ≃* Gal(L/F)`, where `F` is a local field.
    set F := fixedField H
    let eH := subgroupEquivAlgEquiv H
    set N' := N.subgroupOf H
    set N'' := N'.map (eH : H →* Gal(L/F))
    have : N''.Normal := Subgroup.Normal.map inferInstance _ eH.surjective
    let eQ : H ⧸ N' ≃* Gal(L/F) ⧸ N'' := QuotientGroup.congr N' N'' eH rfl
    have : IsCyclic (Gal(L/F) ⧸ N'') := isCyclic_of_surjective eQ.toMonoidHom eQ.surjective
    let := valuativeRelOfFinite K F
    let := ValuativeRel.topologicalSpace F
    have := isNonarchimedeanLocalField_of_finite K F
    -- `(Lˣ)^{N'}` and `(Lˣ)^{N''}` are the same subgroup of `Lˣ`.
    have hinv : Representation.invariants
          ((Rep.res H.subtype (Rep.ofAlgebraAutOnUnits K L)).ρ.comp N'.subtype) =
        Representation.invariants ((Rep.ofAlgebraAutOnUnits F L).ρ.comp N''.subtype) := by
      ext x
      simp only [Representation.mem_invariants]
      constructor
      · rintro hx ⟨τ, hτ⟩
        obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hτ
        exact hx ⟨h, hh⟩
      · exact fun hx g => hx ⟨eH g.1, Subgroup.mem_map_of_mem _ g.2⟩
    let e' : (Rep.quotientToInvariants (Rep.res H.subtype (Rep.ofAlgebraAutOnUnits K L)) N').V ≃ₗ[ℤ]
        (Rep.quotientToInvariants (Rep.ofAlgebraAutOnUnits F L) N'').V :=
      LinearEquiv.ofEq _ _ hinv
    have he : ∀ g, e'.toLinearMap ∘ₗ
        (Rep.quotientToInvariants (Rep.res H.subtype (Rep.ofAlgebraAutOnUnits K L)) N').ρ g =
        (Rep.quotientToInvariants (Rep.ofAlgebraAutOnUnits F L) N'').ρ (eQ g) ∘ₗ
          e'.toLinearMap := by
      intro g
      induction g using QuotientGroup.induction_on with
      | H g =>
        ext x
        rfl
    rw [Nat.card_congr (groupCohomology.mapIso eQ e' he 2).toLinearEquiv.toEquiv,
      natCard_H2_quotientToInvariants_units_of_isCyclic F L N'', Subgroup.relIndex,
      Subgroup.index, Subgroup.index, Nat.card_congr eQ.toEquiv]

end LocalField
