/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Existence.NormSubgroup
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.Henselian

/-!
# Kummer theory for the local existence theorem

Blueprint chapter `chap:deliverables`, section "The local existence theorem" (the Kummer step).

For `n` invertible in a local field `K`:

* `LocalField.exists_forall_exists_pow_eq`: Hensel's lemma makes the units close to `1` into
  `n`-th powers;
* `LocalField.finiteIndex_range_powMonoidHom`: hence `Kˣⁿ` has finite index in `Kˣ`.

For a field `K` containing the `n`-th roots of unity:

* `exists_isGalois_forall_exists_pow_eq`: if `Kˣ / Kˣⁿ` is finite, some finite Galois `L / K`
  contains an `n`-th root of every element of `K`;
* `IsGalois.ker_le_range_powMonoidHom`: Kummer theory in counting form — for such `L`, every
  surjection `Kˣ → Gal(L/K)ᵃᵇ` has kernel inside `Kˣⁿ`. With the norm residue isomorphism this
  gives `N_{L/K}(Lˣ) ≤ Kˣⁿ`.
-/

@[expose] public section

open ValuativeRel Module Polynomial

namespace IsGalois

/-- **Kummer theory, counting form.** Let `K` contain the `n`-th roots of unity and let `L / K`
be finite Galois such that every element of `K` has an `n`-th root in `L`. Then every surjective
homomorphism `r : Kˣ → Gal(L/K)ᵃᵇ` has kernel contained in `Kˣⁿ`. Indeed the Kummer pairing
`a ↦ (σ ↦ σ(ⁿ√a) / ⁿ√a)` embeds `Kˣ / Kˣⁿ` into the characters `Kˣ / (ker r · Kˣⁿ) → μₙ`, which
are as many as the elements of the finite group `Kˣ / (ker r · Kˣⁿ)` of exponent dividing `n`;
so `ker r · Kˣⁿ = Kˣⁿ`. -/
-- blueprint: thm:kummer-counting
theorem ker_le_range_powMonoidHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hL : ∀ a : K, ∃ α : L, α ^ n = algebraMap K L a)
    (r : Kˣ →* Abelianization Gal(L/K)) (hr : Function.Surjective r) :
    r.ker ≤ (powMonoidHom n : Kˣ →* Kˣ).range :=
  sorry

end IsGalois

/-- **Kummer extensions.** If `n ≠ 0` in `K` and `Kˣ / Kˣⁿ` is finite, there is a finite Galois
extension `L / K` in which every element of `K` has an `n`-th root: the splitting field of
`∏ (Xⁿ - a)`, over representatives `a` of `Kˣ / Kˣⁿ`. -/
-- blueprint: thm:kummer-extension
theorem exists_isGalois_forall_exists_pow_eq {K : Type} [Field K] (n : ℕ) (hn : (n : K) ≠ 0)
    [(powMonoidHom n : Kˣ →* Kˣ).range.FiniteIndex] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      ∀ a : K, ∃ α : L, α ^ n = algebraMap K L a :=
  sorry

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Hensel's lemma for `n`-th roots.** For `n ≠ 0` in `K` there is `m` such that every
`u ∈ 𝒪[K]` with `u ≡ 1 mod 𝓂[K]ᵐ` is an `n`-th power in `𝒪[K]`. (For `u = 1 + n²πt` the
polynomial `((1 + nπY)ⁿ - u) / (n²π) ≡ Y - t mod π` has a simple root mod `π`.) -/
-- blueprint: thm:units-pow-hensel
theorem exists_forall_exists_pow_eq (n : ℕ) (hn : (n : K) ≠ 0) :
    ∃ m : ℕ, ∀ u : 𝒪[K], u - 1 ∈ 𝓂[K] ^ m → ∃ x : 𝒪[K], x ^ n = u :=
  sorry

/-- For `n ≠ 0` in `K`, the subgroup `Kˣⁿ` of `n`-th powers has finite index in `Kˣ`: it contains
the kernel of `Kˣ → ℤ/n × (𝒪[K] ⧸ 𝓂[K]ᵐ)ˣ`, `y ↦ (v_K(y), y π^{-v_K(y)})`, for `m` as in
`LocalField.exists_forall_exists_pow_eq`. -/
-- blueprint: thm:pow-subgroup-finite-index
theorem finiteIndex_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
    (powMonoidHom n : Kˣ →* Kˣ).range.FiniteIndex :=
  sorry

end LocalField
