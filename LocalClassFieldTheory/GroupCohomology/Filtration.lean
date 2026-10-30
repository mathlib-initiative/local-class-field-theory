/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Cohomology of complete filtered modules

Blueprint `thm:complete-filtration`.

Let `G` be a finite group and `M` a `G`-module with a decreasing filtration
`M = M⁰ ⊇ M¹ ⊇ ⋯` by subrepresentations which is complete and separated. If `Hⁿ(G, Mⁱ/Mⁱ⁺¹) = 0`
for all `i` (and a fixed `n ≥ 1`), then `Hⁿ(G, M) = 0` (Serre, *Local Fields*, XII §3).
-/

@[expose] public section

open CategoryTheory

namespace Subrepresentation

variable {A G W : Type*} [Ring A] [Monoid G] [AddCommGroup W] [Module A W]
  {ρ : Representation A G W}

/-- The subquotient representation `F₁ / (F₂ ∩ F₁)` of two subrepresentations `F₁, F₂` of `ρ`
(used for the graded pieces `Mⁱ / Mⁱ⁺¹` of a filtration). -/
-- blueprint: thm:complete-filtration
def subquotient (F₁ F₂ : Subrepresentation ρ) :
    Representation A G (F₁.toSubmodule ⧸ F₂.toSubmodule.comap F₁.toSubmodule.subtype) :=
  F₁.toRepresentation.quotient (F₂.toSubmodule.comap F₁.toSubmodule.subtype)
    fun g _ hx => F₂.apply_mem_toSubmodule g hx

/-- The subquotient `F₁ / (F₂ ∩ F₁)` as an object of `Rep A G`. -/
-- blueprint: thm:complete-filtration
abbrev subquotientRep {A G W : Type} [CommRing A] [Monoid G] [AddCommGroup W] [Module A W]
    {ρ : Representation A G W} (F₁ F₂ : Subrepresentation ρ) : Rep A G :=
  Rep.of (F₁.subquotient F₂)

end Subrepresentation

namespace groupCohomology

/-- **Vanishing for complete filtrations.** Let `G` be a finite group, `M` a `k`-linear
`G`-module and
`F : ℕ → Subrepresentation M.ρ` a decreasing filtration with `F 0 = ⊤` which is separated
(`⋂ᵢ Fᵢ = 0`) and complete (every sequence that is Cauchy for the filtration converges). If
`n ≥ 1` and `Hⁿ(G, Fᵢ / Fᵢ₊₁) = 0` for every `i`, then `Hⁿ(G, M) = 0`. -/
-- blueprint: thm:complete-filtration
theorem isZero_of_isComplete_filtration {k G : Type} [CommRing k] [Group G] [Finite G]
    (M : Rep k G)
    (F : ℕ → Subrepresentation M.ρ) (hF0 : F 0 = ⊤) (hF : Antitone F)
    (hsep : ∀ x : M, (∀ i, x ∈ F i) → x = 0)
    (hcomplete : ∀ f : ℕ → M, (∀ {i j}, i ≤ j → f j - f i ∈ F i) →
      ∃ x : M, ∀ i, f i - x ∈ F i)
    (n : ℕ) (hn : 0 < n)
    (hgr : ∀ i, Limits.IsZero (groupCohomology ((F i).subquotientRep (F (i + 1))) n)) :
    Limits.IsZero (groupCohomology M n) :=
  sorry

end groupCohomology
