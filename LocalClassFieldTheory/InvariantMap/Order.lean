/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.UnitsCohomology.Basic
public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG

/-!
# The order of `H²(Gal(L/K), Lˣ)`

Blueprint chapter `chap:inv-general`, section "The order of `H²`".

For `L / K` cyclic of degree `n`, the Herbrand quotients are `h(𝒪[L]ˣ) = 1` and `h(Lˣ) = n`, so
`|H²(Gal(L/K), Lˣ)| = n`; for general finite Galois `L / K`, `|H²(Gal(L/K), Lˣ)|` divides `n`.

CFT_clean's Herbrand quotient `groupCohomology.herbrandG` is stated for a `CommGroup`; for a
cyclic Galois group the commutative structure is `IsCyclic.commGroup`, built from the existing
`Group` instance (blueprint `rem:lean-conventions`).
-/

@[expose] public section

open CategoryTheory ValuativeRel Module

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

/-- For `L / K` finite Galois there is an open, finite-index, `Gal(L/K)`-stable subgroup
`V ≤ 𝒪[L]ˣ` which is Tate-trivial: `Ĥ^q(H, V) = 0` for every subgroup `H ≤ Gal(L/K)` and every
`q ∈ ℤ`. -/
-- blueprint: thm:exists-tateTrivial-units-subgroup
theorem exists_tateTrivial_unitsSubgroup [IsGalois K L] :
    ∃ V : Subrepresentation (integerUnitsRep K L).ρ,
      IsOpen {u : 𝒪[L]ˣ | Additive.ofMul u ∈ V} ∧
        V.toSubmodule.toAddSubgroup.FiniteIndex ∧
        groupCohomology.TateTrivial (Rep.of V.toRepresentation) :=
  sorry

/-- For `L / K` cyclic, the Herbrand quotient of `𝒪[L]ˣ` is `1`. -/
-- blueprint: thm:herbrand-units
theorem herbrandG_integerUnits [IsGalois K L] [IsCyclic Gal(L/K)] :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.herbrandG (integerUnitsRep K L) = 1 :=
  sorry

/-- For `L / K` cyclic of degree `n`, the Herbrand quotient of `Lˣ` is `n`. -/
-- blueprint: thm:herbrand-units
theorem herbrandG_units [IsGalois K L] [IsCyclic Gal(L/K)] :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.herbrandG (Rep.ofAlgebraAutOnUnits K L) = finrank K L :=
  sorry

/-- **The cyclic case**: for `L / K` cyclic, `|H²(Gal(L/K), Lˣ)| = [L : K]`. -/
-- blueprint: thm:h2-card-cyclic
theorem natCard_H2_units_of_isCyclic [IsGalois K L] [IsCyclic Gal(L/K)] :
    Nat.card (groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) = finrank K L :=
  sorry

/-- For `L / K` finite Galois, `|H²(Gal(L/K), Lˣ)|` divides `[L : K]`. -/
-- blueprint: thm:h2-card-dvd
theorem natCard_H2_units_dvd [IsGalois K L] :
    Nat.card (groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) ∣ finrank K L :=
  sorry

end LocalField
