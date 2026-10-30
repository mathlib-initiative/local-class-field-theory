/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.AxiomsSubstrate
public import CFT.RepresentationTheory.Homological.TateCohomology.HMinusTwo

/-!
# Two facts about the cohomology of finite groups

Blueprint `thm:h2-int-hom` and `thm:card-h2-dvd-abstract`.

* `H²(G, ℤ) ≅ Hom(G, ℚ/ℤ)` for a finite group `G` (via the connecting map of
  `0 → ℤ → ℚ → ℚ/ℤ → 0`).
* An order bound: if `H¹` vanishes on all subgroups and the cyclic layers satisfy
  `|H²(H/N, A^N)| ∣ [H : N]`, then `|H²(G, A)| ∣ |G|`.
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
    Nat.card (groupCohomology A 2) ∣ Nat.card G :=
  sorry

end groupCohomology
