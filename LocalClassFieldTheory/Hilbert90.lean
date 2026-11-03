/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Layers
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# Hilbert 90 on the layers

Noether's Hilbert 90 (`groupCohomology.H1ofAutOnUnitsUnique`, Mathlib) transported along the layer
bridge `SeparableClosure.layerCohH1UnitsIso`: for every field `K` and open subgroups `V ⊴ U` of
`G_K`, `Ĥ¹(U/V, C_K^V) = 0`. This is axiom (I) of a formation module.

## Main statements

* `SeparableClosure.isZero_layerCohH1_unitsRep`: `Ĥ¹(U/V, C_K^V) = 0` for open `V ≤ U ≤ G_K`
  with `V` normal in `U`.

## Implementation notes

This file formalises blueprint chapter `chap:hilbert90`.

## Tags

Hilbert 90, Galois cohomology, formation module
-/

@[expose] public section

open CategoryTheory ClassFieldTheory

namespace SeparableClosure

variable (K : Type) [Field K]

/-- **Hilbert 90 on the layers**: `Ĥ¹(U/V, C_K^V) = 0` for open `V ≤ U ≤ G_K` with `V` normal
in `U` (`ClassFieldTheory.layerCohH1`; axiom (I) of a formation module). -/
-- blueprint: thm:layer-h1-zero
theorem isZero_layerCohH1_unitsRep (U V : OpenSubgroup Gal(SeparableClosure K/K)) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal] :
    Limits.IsZero (layerCohH1 (unitsRep K) U V hVU) := by
  let := fixedFieldAlgebra K (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
  have := (isGalois_fixedField_of_normal K U V hVU).1
  -- transport Noether's Hilbert 90 along the degree-one layer bridge
  refine Limits.IsZero.of_iso ?_ (layerCohH1UnitsIso K U V hVU)
  exact ModuleCat.isZero_iff_subsingleton.2 inferInstance

end SeparableClosure
