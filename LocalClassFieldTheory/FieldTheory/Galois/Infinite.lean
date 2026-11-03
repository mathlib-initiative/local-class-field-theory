/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Open normal subgroups of `Gal(Fˢᵉᵖ/F)` and their fixed fields

Two consequences of the fundamental theorem of infinite Galois theory
(`Mathlib.FieldTheory.Galois.Infinite`) for the absolute Galois group `Gal(Fˢᵉᵖ/F)` of a field
`F`, where `Fˢᵉᵖ = SeparableClosure F` carries the Krull topology.

## Main statements

* `SeparableClosure.exists_openNormalSubgroup_coe_eq`: a finite Galois subextension `E` of
  `Fˢᵉᵖ / F` is the fixed field of an open normal subgroup of `Gal(Fˢᵉᵖ/F)`, namely of its fixing
  subgroup.
* `SeparableClosure.fixedField_inf`: for open subgroups `U, V ≤ Gal(Fˢᵉᵖ/F)`, the fixed field of
  `U ⊓ V` is the compositum of the fixed fields of `U` and `V`.

## Implementation notes

This file formalises part of blueprint node `thm:open-subgroup-fixed-field` (chapter
`chap:foundations`).

## Tags

infinite Galois theory, Krull topology, separable closure, fixed field, open subgroup
-/

@[expose] public section

open IntermediateField

namespace SeparableClosure

/-- A finite Galois `E ⊆ Fˢᵉᵖ` is the fixed field of an open normal subgroup: its fixing
subgroup. -/
-- blueprint: thm:open-subgroup-fixed-field
theorem exists_openNormalSubgroup_coe_eq (F : Type*) [Field F]
    (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E] [IsGalois F E] :
    ∃ U : OpenNormalSubgroup Gal(SeparableClosure F/F),
      (U : Subgroup Gal(SeparableClosure F/F)) = E.fixingSubgroup :=
  ⟨{ toSubgroup := E.fixingSubgroup
     isOpen' := E.fixingSubgroup_isOpen
     isNormal' := (InfiniteGalois.normal_iff_isGalois E).2 ‹_› }, rfl⟩

/-- `F_{U ⊓ V} = F_U F_V` for open subgroups `U, V ≤ G_F` (infinite Galois correspondence). -/
-- blueprint: thm:open-subgroup-fixed-field
theorem fixedField_inf (F : Type*) [Field F]
    (U V : OpenSubgroup Gal(SeparableClosure F/F)) :
    fixedField ((U : Subgroup Gal(SeparableClosure F/F)) ⊓ V) =
      fixedField (U : Subgroup Gal(SeparableClosure F/F)) ⊔ fixedField (V : Subgroup _) := by
  have h := InfiniteGalois.fixedField_fixingSubgroup
    (fixedField (U : Subgroup Gal(SeparableClosure F/F)) ⊔
      fixedField (V : Subgroup Gal(SeparableClosure F/F)))
  have hU : (fixedField (U : Subgroup Gal(SeparableClosure F/F))).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨(U : Subgroup Gal(SeparableClosure F/F)), U.isClosed⟩
  have hV : (fixedField (V : Subgroup Gal(SeparableClosure F/F))).fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨(V : Subgroup Gal(SeparableClosure F/F)), V.isClosed⟩
  rw [IntermediateField.fixingSubgroup_sup, hU, hV] at h
  exact h

end SeparableClosure
