/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.UnitsCohomology.Basic
public import LocalClassFieldTheory.GroupCohomology.OrderBound

/-!
# The unramified invariant map

Blueprint chapter `chap:inv-unramified`.

For `L / K` unramified of degree `n`, the invariant map is the composite
`H²(G, Lˣ) → H²(G, ℤ) ≅ Hom(G, ℚ/ℤ) → (1/n)ℤ/ℤ`, the last map being evaluation at the
Frobenius `Frob_{L/K}`. Its values are CFT_clean's cyclic targets
`ClassFieldTheory.cyclicTarget n ⊆ ℚ/ℤ`.
-/

@[expose] public section

open CategoryTheory ValuativeRel Module ClassFieldTheory

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

/-- The **unramified invariant map**: for `L / K` unramified of degree `n`,
`inv_{L/K} : H²(Gal(L/K), Lˣ) ≃+ (1/n)ℤ/ℤ`, the composite of `v_L : H²(G, Lˣ) ≅ H²(G, ℤ)`
(`LocalField.IsUnramified.groupCohomologyUnitsIso`), `H²(G, ℤ) ≅ Hom(G, ℚ/ℤ)`
(`groupCohomology.H2TrivialIntAddEquiv`) and evaluation at `Frob_{L/K}`. -/
-- blueprint: def:inv-unramified
noncomputable def invUnramified (h : IsUnramified K L) :
    groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2 ≃+ cyclicTarget (finrank K L) :=
  haveI := h.isGalois
  -- the composite is explicit; that its values lie in `(1/n)ℤ/ℤ` and that it is bijective onto
  -- it are the content of the node
  AddEquiv.ofBijective
    (AddMonoidHom.codRestrict
      ((AddMonoidHom.eval (Additive.ofMul (frobenius K L))).comp
        ((groupCohomology.H2TrivialIntAddEquiv Gal(L/K)).toAddMonoidHom.comp
          (IsUnramified.groupCohomologyUnitsIso K L h 2 two_pos).hom.hom.toAddMonoidHom))
      (cyclicTarget (finrank K L)) sorry)
    sorry

variable {K L}
variable (M : Type) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M] [IsGalois K M]
variable (N : Type) [Field N] [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
  [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
  [ValuativeExtension L N] [FiniteDimensional L N]

/-- **Unramified invariants under change of layer.** Let `L / K` be finite and let `M / K`,
`N / L` be unramified with `M ⊆ N` compatibly over `K`. Then for `x ∈ H²(Gal(M/K), Mˣ)`,
`inv_{N/L}(map_{M/K → N/L} x) = [L : K] · inv_{M/K}(x)` in `ℚ/ℤ`. In particular (`L = K`) the
unramified invariant map is compatible with inflation, and (`M = N`)
`inv_{N/L} ∘ res = [L : K] · inv_{N/K}`. -/
-- blueprint: thm:inv-unramified-map
theorem invUnramified_galoisUnitsMap (hM : IsUnramified K M) (hN : IsUnramified L N)
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K M) 2) :
    (invUnramified L N hN ((groupCohomology.galoisUnitsMap K L M N 2).hom x) : QModZ) =
      finrank K L • (invUnramified K M hM x : QModZ) :=
  sorry

end LocalField
