/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap

/-!
# Galois cohomology of fields: generalities

Blueprint `thm:finite-field-units-trivial`, `thm:additive-trivial`, `thm:units-invariants-iso`.

* For an extension of finite fields `ℓ / k`, `ℓˣ` is Tate-trivial (`FiniteField.tateTrivial_units`).
* For `L / K` finite Galois, the additive Galois module `L` is Tate-trivial
  (`IsGalois.tateTrivial_ofAlgebraAut`), by the normal basis theorem.
* For `H ⊴ Gal(L/K)`, the `Gal(L/K)/H`-module `(Lˣ)ᴴ` is `(Lᴴ)ˣ` along
  `Gal(L/K)/H ≃* Gal(Lᴴ/K)`, compatibly with inflation (`IsGalois.unitsRepInvariantsIso`).

Tate-triviality is CFT_clean's `groupCohomology.TateTrivial`: `Ĥ^q(H, A) = 0` for every
subgroup `H` and every `q ∈ ℤ`.
-/

@[expose] public section

open CategoryTheory IntermediateField

/-- For an extension of finite fields `ℓ / k`, the Galois module `ℓˣ` is Tate-trivial:
`Ĥ^q(H, ℓˣ) = 0` for every subgroup `H ≤ Gal(ℓ/k)` and every `q ∈ ℤ`. -/
-- blueprint: thm:finite-field-units-trivial
theorem FiniteField.tateTrivial_units (k ℓ : Type) [Field k] [Field ℓ] [Finite ℓ]
    [Algebra k ℓ] :
    groupCohomology.TateTrivial (Rep.ofAlgebraAutOnUnits k ℓ) :=
  sorry

namespace IsGalois

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- For `L / K` finite Galois, the additive Galois module `L` is Tate-trivial. -/
-- blueprint: thm:additive-trivial
theorem tateTrivial_ofAlgebraAut : groupCohomology.TateTrivial (Rep.ofAlgebraAut K L) :=
  sorry

/-- For `L / K` finite Galois and `H ⊴ Gal(L/K)`, the `Gal(L/K)/H`-module `(Lˣ)ᴴ` is identified
with the `Gal(Lᴴ/K)`-module `(Lᴴ)ˣ` along `Gal(L/K)/H ≃* Gal(Lᴴ/K)`
(`IsGalois.normalAutEquivQuotient`). -/
-- blueprint: thm:units-invariants-iso
noncomputable def unitsRepInvariantsIso (H : Subgroup Gal(L/K)) [H.Normal] :
    Rep.quotientToInvariants (Rep.ofAlgebraAutOnUnits K L) H ≅
      Rep.res (normalAutEquivQuotient H).toMonoidHom
        (Rep.ofAlgebraAutOnUnits K (fixedField H)) :=
  sorry

/-- The identification `IsGalois.unitsRepInvariantsIso` carries inflation
`Hⁿ(Gal(L/K)/H, (Lˣ)ᴴ) → Hⁿ(Gal(L/K), Lˣ)` to the change-of-layer map
`map_{Lᴴ/K → L/K}`. -/
-- blueprint: thm:units-invariants-iso
theorem unitsRepInvariantsIso_inflation (H : Subgroup Gal(L/K)) [H.Normal]
    [Normal K (fixedField H)]
    (n : ℕ) :
    groupCohomology.map (normalAutEquivQuotient H).toMonoidHom
        (unitsRepInvariantsIso K L H).inv n ≫
      (groupCohomology.infNatTrans (k := ℤ) H n).app (Rep.ofAlgebraAutOnUnits K L) =
      groupCohomology.galoisUnitsMap K K (fixedField H) L n :=
  sorry

end IsGalois
