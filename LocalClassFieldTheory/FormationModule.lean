/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Compatibility
public import LocalClassFieldTheory.Hilbert90

/-!
# The local formation module

For a nonarchimedean local field `K`, `C_K = (Kˢᵉᵖ)ˣ` is a formation module for
`G_K = Gal(Kˢᵉᵖ/K)` in the sense of CFT_clean (`ClassFieldTheory.FormationModule`), with the
layer invariant maps `LocalField.layerInv`; hence `(G_K, (Kˢᵉᵖ)ˣ)` is a class formation.

## Main definitions

* `LocalField.formationModule`: the formation module `(Kˢᵉᵖ)ˣ`, with Hilbert 90 on the layers as
  axiom (I) and the inflation and restriction squares as axiom (II).

## Main statements

* `LocalField.isClassFormation`: `(G_K, (Kˢᵉᵖ)ˣ)` is a class formation.

## Implementation notes

This file formalises blueprint chapter `chap:formation`.

## Tags

local field, formation module, class formation
-/

@[expose] public section

open ClassFieldTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The local formation module**: `C_K = (Kˢᵉᵖ)ˣ` with the layer invariant maps
`inv_{U/V} = LocalField.layerInv`, Hilbert 90 on the layers as axiom (I) and the inflation and
restriction squares as axiom (II). -/
-- blueprint: def:local-formation-module
noncomputable def formationModule : FormationModule (SeparableClosure.unitsRep K) where
  inv U V hVU _ := layerInv K U V hVU
  index_ne_zero := SeparableClosure.layerIndex_ne_zero K
  h1_trivial U V hVU _ := SeparableClosure.isZero_layerCohH1_unitsRep K U V hVU
  inf_square U V W hWV hVU _ _ x := layerInv_inf K U V W hWV hVU x
  res_square U V W hWV hVU _ _ _ x := layerInv_res K U V W hWV hVU x

/-- **Local class formation**: `(G_K, (Kˢᵉᵖ)ˣ)` is a class formation. -/
-- blueprint: thm:is-class-formation
theorem isClassFormation : IsClassFormation (SeparableClosure.unitsRep K) :=
  ⟨formationModule K⟩

end LocalField
