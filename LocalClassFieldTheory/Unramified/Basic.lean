/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The unramified layer

Blueprint chapter `chap:unramified`.

For a finite extension `L / K` of local fields, `Gal(L/K)` acts on `𝒪[L]` (every automorphism
preserves the unique extended valuation), with invariants `𝒪[K]` when `L / K` is Galois. Reducing
modulo `𝓂[L]` gives `Gal(L/K) → Gal(ℓ/k)`, an isomorphism when `L / K` is unramified; the
Frobenius element (Mathlib's `arithFrobAt`) then generates `Gal(L/K)`.

## Main declarations

* `LocalField.galResidueHom`: reduction of automorphisms (`def:gal-residue-hom`).
* `LocalField.frobenius`: the Frobenius element (`def:frobenius`).
* `LocalField.IsUnramified.isCyclic`: unramified extensions are cyclic
  (`thm:frobenius-generator`).
-/

@[expose] public section

open ValuativeRel Module Polynomial
open scoped Pointwise

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- `Gal(L/K)` acts on `𝒪[L]` by ring automorphisms: every `K`-automorphism of `L` preserves the
extended valuation (`LocalField.algEquiv_vle_iff`). -/
-- blueprint: thm:integer-isInvariant
noncomputable instance integerMulSemiringAction : MulSemiringAction Gal(L/K) 𝒪[L] where
  smul σ x := ⟨σ x, by
    rw [Valuation.mem_integer_iff, ← (valuation L).vle_one_iff, ← map_one σ,
      algEquiv_vle_iff K L σ, (valuation L).vle_one_iff]
    exact x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ _ _ := Subtype.ext (map_add σ _ _)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ _ _ := Subtype.ext (map_mul σ _ _)

/-- The `Gal(L/K)`-action on `𝒪[L]` is `𝒪[K]`-linear. -/
-- blueprint: thm:integer-isInvariant
instance integer_smulCommClass : SMulCommClass Gal(L/K) 𝒪[K] 𝒪[L] where
  smul_comm σ r x := Subtype.ext <| map_smul σ (r : K) (x : L)

/-- For `L / K` finite Galois, the `Gal(L/K)`-invariants of `𝒪[L]` are `𝒪[K]`. -/
-- blueprint: thm:integer-isInvariant
instance isInvariant_integer [IsGalois K L] : Algebra.IsInvariant 𝒪[K] 𝒪[L] Gal(L/K) where
  isInvariant x hx := by
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp <|
      (IsGalois.mem_bot_iff_fixed (F := K) (x : L)).mpr fun σ => congrArg Subtype.val (hx σ)
    have hint : a ∈ 𝒪[K] := by
      rw [Valuation.mem_integer_iff, ← Valuation.HasExtension.val_map_le_one_iff
        (vR := valuation K) (vA := valuation L), ha]
      exact x.2
    exact ⟨⟨a, hint⟩, Subtype.ext ha⟩

/-- Every `σ ∈ Gal(L/K)` preserves the maximal ideal `𝓂[L]`. -/
-- blueprint: def:gal-residue-hom
theorem mem_stabilizer_maximalIdeal (σ : Gal(L/K)) :
    σ ∈ MulAction.stabilizer Gal(L/K) 𝓂[L] := by
  rw [MulAction.mem_stabilizer_iff, Ideal.pointwise_smul_def]
  exact IsLocalRing.map_maximalIdeal_of_surjective _ fun x => ⟨σ⁻¹ • x, smul_inv_smul σ x⟩

/-- Reduction of automorphisms `Gal(L/K) → Gal(ℓ/k)`, defined as Mathlib's
`Ideal.Quotient.stabilizerHom 𝓂[L] 𝓂[K] Gal(L/K)` precomposed with
`Gal(L/K) ≅ Stab(𝓂[L]) = ⊤` (`𝓂[L]` is the unique maximal ideal). -/
-- blueprint: def:gal-residue-hom
noncomputable def galResidueHom :
    Gal(L/K) →* ((𝒪[L] ⧸ 𝓂[L]) ≃ₐ[𝒪[K] ⧸ 𝓂[K]] (𝒪[L] ⧸ 𝓂[L])) :=
  (Ideal.Quotient.stabilizerHom 𝓂[L] 𝓂[K] Gal(L/K)).comp
    ((MonoidHom.id Gal(L/K)).codRestrict _ (mem_stabilizer_maximalIdeal K L))

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The residue ring `𝒪[L] ⧸ 𝓂[L]` of a local field is finite (it is the residue field `𝓀[L]`). -/
instance finite_integer_quotient_maximalIdeal : Finite (𝒪[L] ⧸ 𝓂[L]) :=
  inferInstanceAs (Finite 𝓀[L])

/-- The Frobenius element `Frob_{L/K} ∈ Gal(L/K)` of a finite Galois extension, defined as
Mathlib's `arithFrobAt 𝒪[K] Gal(L/K) 𝓂[L]`. It is canonical when `L / K` is unramified
(`LocalField.IsUnramified.eq_frobenius`). -/
-- blueprint: def:frobenius
noncomputable def frobenius [IsGalois K L] : Gal(L/K) :=
  arithFrobAt 𝒪[K] Gal(L/K) 𝓂[L]

/-- `Frob_{L/K}(x) ≡ x ^ q (mod 𝓂[L])` for all `x ∈ 𝒪[L]`, `q = #k`. -/
-- blueprint: def:frobenius
theorem isArithFrobAt_frobenius [IsGalois K L] : IsArithFrobAt 𝒪[K] (frobenius K L) 𝓂[L] :=
  IsArithFrobAt.arithFrobAt 𝒪[K] Gal(L/K) 𝓂[L]

/-- A finite unramified extension `L / K` of degree `n` is a splitting field of `X ^ (q ^ n) - X`
over `K`, `q = #k`. -/
-- blueprint: thm:unramified-splitting-field
theorem IsUnramified.isSplittingField (h : IsUnramified K L) :
    IsSplittingField K L (X ^ (Nat.card 𝓀[K] ^ finrank K L) - X : K[X]) :=
  sorry

/-- Conversely, a splitting field of `X ^ (q ^ n) - X` over `K` of degree `n` is unramified. -/
-- blueprint: thm:unramified-splitting-field
theorem isUnramified_of_isSplittingField
    (h : IsSplittingField K L (X ^ (Nat.card 𝓀[K] ^ finrank K L) - X : K[X])) :
    IsUnramified K L :=
  sorry

/-- A finite unramified extension is Galois. -/
-- blueprint: thm:unramified-isGalois
theorem IsUnramified.isGalois (h : IsUnramified K L) : IsGalois K L :=
  sorry

/-- For `L / K` unramified, reduction `Gal(L/K) → Gal(ℓ/k)` is an isomorphism. -/
-- blueprint: thm:gal-residue-bijective
theorem IsUnramified.galResidueHom_bijective (h : IsUnramified K L) :
    Function.Bijective (galResidueHom K L) :=
  sorry

/-- For `L / K` unramified, `Frob_{L/K}` is the unique arithmetic Frobenius at `𝓂[L]`. -/
-- blueprint: def:frobenius
theorem IsUnramified.eq_frobenius (h : IsUnramified K L) [IsGalois K L] {σ : Gal(L/K)}
    (hσ : IsArithFrobAt 𝒪[K] σ 𝓂[L]) : σ = frobenius K L :=
  sorry

/-- For `L / K` unramified, `Frob_{L/K}` generates `Gal(L/K)`. -/
-- blueprint: thm:frobenius-generator
theorem IsUnramified.zpowers_frobenius (h : IsUnramified K L) [IsGalois K L] :
    Subgroup.zpowers (frobenius K L) = ⊤ :=
  sorry

/-- For `L / K` unramified of degree `n`, `Frob_{L/K}` has order `n`. -/
-- blueprint: thm:frobenius-generator
theorem IsUnramified.orderOf_frobenius (h : IsUnramified K L) [IsGalois K L] :
    orderOf (frobenius K L) = finrank K L :=
  sorry

/-- The Galois group of a finite unramified extension is cyclic. -/
-- blueprint: thm:frobenius-generator
theorem IsUnramified.isCyclic (h : IsUnramified K L) : IsCyclic Gal(L/K) :=
  sorry

section Compositum

variable {K L}
variable (M : Type) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M]
variable (N : Type) [Field N] [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
  [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
  [ValuativeExtension L N] [FiniteDimensional L N]

/-- Unramified base change: if `L / K` is finite and `M / K` is unramified, then the compositum
`N = LM` is unramified over `L`. The compositum is encoded by the scalar towers `K → L → N`,
`K → M → N` together with the hypothesis that `N` is generated by (the images of) `L` and `M`. -/
-- blueprint: thm:unramified-compositum
theorem IsUnramified.sup (hM : IsUnramified K M)
    (hN : (IsScalarTower.toAlgHom K L N).fieldRange ⊔ (IsScalarTower.toAlgHom K M N).fieldRange =
      ⊤) :
    IsUnramified L N :=
  sorry

/-- Frobenius under base change: for `L / K` finite, `M / K` unramified and `N / L` unramified
with `M ⊆ N` (compatibly over `K`), `Frob_{N/L}|_M = Frob_{M/K} ^ f(L/K)`. -/
-- blueprint: thm:unramified-compositum
theorem frobenius_restrict (hM : IsUnramified K M) (hN : IsUnramified L N) [IsGalois K M]
    [IsGalois L N] :
    AlgEquiv.restrictNormalHom M (AlgEquiv.restrictScalarsHom K (frobenius L N)) =
      frobenius K M ^ inertiaDeg K L :=
  sorry

end Compositum

end LocalField
