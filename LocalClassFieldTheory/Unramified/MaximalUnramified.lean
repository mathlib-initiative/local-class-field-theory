/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Unramified.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Unramified extensions of given degree and the maximal unramified extension

Blueprint chapter `chap:unramified`: `def:unramified-of-degree`, `thm:unramified-of-degree`,
`def:max-unramified`, `thm:gal-max-unramified`.

Extensions live in an ambient separable closure `Ω` of `K`. For `n ≥ 1`, `Kₙ ⊆ Ω` is the
splitting field of `X ^ (q ^ n) - X` over `K` (`q = #k`); it is the unique unramified extension of
degree `n` inside `Ω`. The maximal unramified extension is `Kⁿʳ = ⋃ₙ Kₙ`.

Statements about the local-field structure of `Kₙ` quantify over an arbitrary compatible
local-field structure on `Kₙ` (which exists and is unique, `LocalField.valuativeRelOfFinite`,
`LocalField.valuativeRel_eq_valuativeRelOfFinite`).
-/

@[expose] public section

open ValuativeRel Module Polynomial

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (Ω : Type) [Field Ω] [Algebra K Ω]

/-- The unramified extension `Kₙ ⊆ Ω` of degree `n`: the splitting field of `X ^ (q ^ n) - X`
over `K` inside `Ω`, i.e. `K` adjoined all roots of that polynomial in `Ω`. -/
-- blueprint: def:unramified-of-degree
noncomputable def unramifiedOfDegree (n : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K ((X ^ (Nat.card 𝓀[K] ^ n) - X : K[X]).rootSet Ω)

/-- The maximal unramified extension `Kⁿʳ = ⋃ₙ Kₙ ⊆ Ω`. -/
-- blueprint: def:max-unramified
noncomputable def maximalUnramified : IntermediateField K Ω :=
  ⨆ n : ℕ, unramifiedOfDegree K Ω n

variable [IsSepClosure K Ω]

/-- `[Kₙ : K] = n` for `n ≥ 1`. -/
-- blueprint: thm:unramified-of-degree
theorem finrank_unramifiedOfDegree {n : ℕ} (hn : n ≠ 0) :
    finrank K (unramifiedOfDegree K Ω n) = n :=
  sorry

/-- `Kₙ / K` is unramified (for any compatible local-field structure on `Kₙ`). -/
-- blueprint: thm:unramified-of-degree
theorem isUnramified_unramifiedOfDegree {n : ℕ} (hn : n ≠ 0)
    [ValuativeRel (unramifiedOfDegree K Ω n)] [ValuativeExtension K (unramifiedOfDegree K Ω n)] :
    IsUnramified K (unramifiedOfDegree K Ω n) :=
  sorry

/-- Every unramified `L ⊆ Ω` of degree `n` over `K` is `Kₙ`. -/
-- blueprint: thm:unramified-of-degree
theorem eq_unramifiedOfDegree (L : IntermediateField K Ω) [FiniteDimensional K L]
    [ValuativeRel L] [ValuativeExtension K L] (h : IsUnramified K L) :
    L = unramifiedOfDegree K Ω (finrank K L) :=
  sorry

/-- `Kₘ ⊆ Kₙ` iff `m ∣ n` (for `m, n ≥ 1`). -/
-- blueprint: thm:unramified-of-degree
theorem unramifiedOfDegree_le_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    unramifiedOfDegree K Ω m ≤ unramifiedOfDegree K Ω n ↔ m ∣ n :=
  sorry

/-- `Kⁿʳ / K` is Galois. -/
-- blueprint: thm:gal-max-unramified
theorem isGalois_maximalUnramified : IsGalois K (maximalUnramified K Ω) :=
  sorry

/-- The Frobenius `Frob ∈ Gal(Kⁿʳ/K)`, the compatible system of the Frobenius elements
`Frob_{Kₙ/K}`. -/
-- blueprint: thm:gal-max-unramified
noncomputable def frobeniusMaximalUnramified : Gal(maximalUnramified K Ω/K) :=
  sorry

/-- `Frob` restricts to `Frob_{Kₙ/K}` on every `Kₙ`, `n ≥ 1` (for any compatible local-field
structure on `Kₙ`): `Frob(x) = Frob_{Kₙ/K}(x)` for `x ∈ Kₙ ⊆ Kⁿʳ`. Since `Kⁿʳ = ⋃ₙ Kₙ`, this
determines `Frob`. -/
-- blueprint: thm:gal-max-unramified
theorem frobeniusMaximalUnramified_apply {n : ℕ} (hn : n ≠ 0)
    [ValuativeRel (unramifiedOfDegree K Ω n)] [TopologicalSpace (unramifiedOfDegree K Ω n)]
    [IsNonarchimedeanLocalField (unramifiedOfDegree K Ω n)]
    [ValuativeExtension K (unramifiedOfDegree K Ω n)] (x : unramifiedOfDegree K Ω n) :
    haveI : FiniteDimensional K (unramifiedOfDegree K Ω n) :=
      Module.finite_of_finrank_pos <| by
        rw [finrank_unramifiedOfDegree K Ω hn]
        exact Nat.pos_of_ne_zero hn
    haveI := (isUnramified_unramifiedOfDegree K Ω hn).isGalois
    ((frobeniusMaximalUnramified K Ω
        (IntermediateField.inclusion (le_iSup (unramifiedOfDegree K Ω) n) x) :
          maximalUnramified K Ω) : Ω) =
      (frobenius K (unramifiedOfDegree K Ω n) x : Ω) :=
  sorry

/-- `Gal(Kⁿʳ/K) ≅ Ẑ` as profinite groups, where `Ẑ` is the profinite completion of `ℤ`
(written multiplicatively). -/
-- blueprint: thm:gal-max-unramified
noncomputable def galMaximalUnramifiedEquivZHat :
    Gal(maximalUnramified K Ω/K) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ)) :=
  sorry

/-- The isomorphism `Gal(Kⁿʳ/K) ≅ Ẑ` sends `Frob` to `1`. -/
-- blueprint: thm:gal-max-unramified
theorem galMaximalUnramifiedEquivZHat_frobenius :
    galMaximalUnramifiedEquivZHat K Ω (frobeniusMaximalUnramified K Ω) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))
        (Multiplicative.ofAdd 1) :=
  sorry

end LocalField
