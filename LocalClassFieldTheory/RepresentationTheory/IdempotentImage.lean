/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.RepresentationTheory.Basic
public import LocalClassFieldTheory.GroupCohomology.Filtration

/-!
# Orders of images of idempotents of `ℤ[G]` modulo `p`

Let `G` be a group, `p` a natural number and `e ∈ ℤ[G]` with `e² ≡ e mod p`, i.e.
`e * e - e = p * c` for some `c ∈ ℤ[G]`. On a `G`-module killed by `p` the element `e` acts by an
idempotent, so `V ↦ #(e V)`, the order of the image of `e`, is multiplicative in short exact
sequences of `G`-modules killed by `p`; it is the "multiplicity function" through which the
local Euler–Poincaré formula is computed in the coprime case (an exact functor on
`𝔽_p[G]`-modules, without semisimplicity).

## Main definitions

* `Representation.natCardRange ρ e`: the order `#(e V)` of the image of `e ∈ ℤ[G]` acting on `V`
  through `ρ`.
* `Subrepresentation.nsmul W n`, `Subrepresentation.comapNsmul W n`: the subrepresentations
  `n W` and `{x | n x ∈ W}`.

## Main statements

* `Representation.natCardRange_eq_mul_of_exact`: `#(e V₂) = #(e V₁) · #(e V₃)` for a short exact
  sequence `0 → V₁ → V₂ → V₃ → 0` of `G`-modules killed by `p`.
* `Representation.natCardRange_eq_of_finite`: for a finite `G`-module `F`,
  `#(e (F / pF)) = #(e F[p])`.
* `Subrepresentation.natCardRange_subquotient_eq_mul`,
  `Subrepresentation.natCardRange_subquotient_eq_of_finite`: the same statements for subquotients
  `C / A ⊇ B / A` of a single `G`-module.
* `Representation.natCardRange_funLeft_eq_pow`: for `N` killed by the prime `p`, of order `pᵈ`,
  `#e(N[G]) = #e(𝔽_p[G])ᵈ`.
* `Representation.exists_equivariant_proj_of_nsmul_eq_zero`: Maschke's theorem, as an equivariant
  projection onto a subrepresentation, for a finite group of order prime to `p` acting on a module
  killed by `p`.

## Implementation notes

On a finite module, `e` itself need not be idempotent, but some power `P = eᵏ` is (the monoid
of endomorphisms is finite); `P` agrees with `e` on every module killed by `p`, and
`#(PF / p PF) = #(PF)[p]` for the finite group `PF`. This replaces the lifting of `e` to an
idempotent of `ℤ_p[G]`.

The module structures are implicit binders (`{_ : Module k V}`, and `{iV : Module ℤ V}` in the
statements over `ℤ`), not instance arguments: on carriers of representations built from function
types (coinduced modules), instance search finds `AddCommGroup.toIntModule` rather than the
module structure of the representation, and an instance-implicit argument would then fail to
unify with it. Over `ℤ` all module structures agree (`Subsingleton.elim`), which the `ℤ`-statements
use to normalise `iV`.

This file formalises the blueprint node `thm:idempotent-image-order` of chapter
`chap:poitou-tate`, an input of `thm:local-euler-poincare-wild-coprime`.

## Tags

group ring, idempotent, representation, exact sequence
-/

@[expose] public section

/-- An additive map between `ℤ`-modules is `ℤ`-linear, for any `ℤ`-module structures (all
`ℤ`-module structures agree; compare `AddMonoidHom.toIntLinearMap`, which uses the canonical
ones). -/
-- blueprint: thm:idempotent-image-order
def AddMonoidHom.toIntLinearMapOfModule {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    have h := map_intCast_smul f ℤ ℤ r x
    simpa using h

/-- `AddMonoidHom.toIntLinearMapOfModule f` is `f`. -/
-- blueprint: thm:idempotent-image-order
@[simp]
theorem AddMonoidHom.toIntLinearMapOfModule_apply {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (f : M →+ N) (x : M) : f.toIntLinearMapOfModule x = f x :=
  rfl

namespace Representation

variable {k G : Type*} [CommRing k] [Group G]

section

variable {V : Type*} [AddCommGroup V] {_ : Module k V}

/-- The order `#(e V)` of the image of `e ∈ ℤ[G]` acting on `V` through `ρ`. -/
-- blueprint: thm:idempotent-image-order
noncomputable def natCardRange (ρ : Representation k G V) (e : MonoidAlgebra k G) : ℕ :=
  Nat.card (LinearMap.range (ρ.asAlgebraHom e))

variable {ρ : Representation k G V}

/-- The left regular representation of `G` on the functions `G → N`: `(g f)(x) = f(g⁻¹ x)`. -/
-- blueprint: thm:idempotent-image-order
def funLeft (k G N : Type*) [CommRing k] [Group G] [AddCommGroup N] [Module k N] :
    Representation k G (G → N) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    simp
  map_mul' g h := by
    ext f x
    simp [mul_assoc]

/-- `(g f)(x) = f(g⁻¹ x)` in `Representation.funLeft`. -/
-- blueprint: thm:idempotent-image-order
@[simp]
theorem funLeft_apply {N : Type*} [AddCommGroup N] [Module k N] (g : G) (f : G → N) (x : G) :
    funLeft k G N g f x = f (g⁻¹ * x) :=
  rfl

/-- An equivariant linear map commutes with the action of every element of `ℤ[G]`. -/
-- blueprint: thm:idempotent-image-order
theorem asAlgebraHom_apply_comm {W : Type*} [AddCommGroup W] {_ : Module k W}
    {σ : Representation k G W} (f : V →ₗ[k] W) (hf : ∀ g v, f (ρ g v) = σ g (f v))
    (e : MonoidAlgebra k G) (v : V) : f (ρ.asAlgebraHom e v) = σ.asAlgebraHom e (f v) := by
  induction e using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single g r =>
    simp only [asAlgebraHom_single, LinearMap.smul_apply]
    rw [LinearMap.map_smul, hf]

/-- `#(e V)` is invariant under equivariant linear equivalences. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_congr {W : Type*} [AddCommGroup W] {_ : Module k W} {σ : Representation k G W}
    (f : V ≃ₗ[k] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) (e : MonoidAlgebra k G) :
    natCardRange ρ e = natCardRange σ e := by
  have h : LinearMap.range (σ.asAlgebraHom e) =
      (LinearMap.range (ρ.asAlgebraHom e)).map (f : V →ₗ[k] W) := by
    rw [← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top (σ.asAlgebraHom e)
      (f := (f : V →ₗ[k] W)) (LinearEquiv.range f)]
    congr 1
    ext v
    exact (asAlgebraHom_apply_comm (f : V →ₗ[k] W) hf e v).symm
  rw [natCardRange, natCardRange, h]
  exact Nat.card_congr (Submodule.equivMapOfInjective _ f.injective _).toEquiv

/-- `#(e V)` is invariant under equivariant additive equivalences, for representations over `ℤ`
(with any `ℤ`-module structures, all of which agree). -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_congr_addEquiv {G' V' W' : Type*} [Group G'] [AddCommGroup V']
    [AddCommGroup W'] {iV : Module ℤ V'} {iW : Module ℤ W'} {ρ' : Representation ℤ G' V'}
    {σ' : Representation ℤ G' W'} (f : V' ≃+ W') (hf : ∀ g v, f (ρ' g v) = σ' g (f v))
    (e : MonoidAlgebra ℤ G') : natCardRange ρ' e = natCardRange σ' e := by
  obtain rfl : iV = AddCommGroup.toIntModule V' := Subsingleton.elim _ _
  obtain rfl : iW = AddCommGroup.toIntModule W' := Subsingleton.elim _ _
  exact natCardRange_congr f.toIntLinearEquiv hf e

/-- **Elements of `ℤ[G]` congruent modulo `p` act equally on elements killed by `p`.** -/
-- blueprint: thm:idempotent-image-order
theorem asAlgebraHom_apply_eq_of_sub_eq_mul {p : ℕ} {e e' : MonoidAlgebra k G}
    (h : ∃ c, e' - e = (p : MonoidAlgebra k G) * c) {v : V} (hv : (p • v : V) = 0) :
    ρ.asAlgebraHom e' v = ρ.asAlgebraHom e v := by
  obtain ⟨c, hc⟩ := h
  have h := congrArg (fun x => ρ.asAlgebraHom x v) hc
  simp only [map_sub, map_mul, map_natCast, LinearMap.sub_apply, mul_apply_eq_comp,
    natCast_apply_eq_smul, ← map_nsmul, hv, map_zero] at h
  exact sub_eq_zero.1 h

/-- **`e` is idempotent on elements killed by `p`** when `e² ≡ e mod p`. -/
-- blueprint: thm:idempotent-image-order
theorem asAlgebraHom_apply_asAlgebraHom_apply {p : ℕ} {e : MonoidAlgebra k G}
    (he : ∃ c, e * e - e = (p : MonoidAlgebra k G) * c) {v : V} (hv : (p • v : V) = 0) :
    ρ.asAlgebraHom e (ρ.asAlgebraHom e v) = ρ.asAlgebraHom e v := by
  rw [← mul_apply_eq_comp, ← map_mul]
  exact asAlgebraHom_apply_eq_of_sub_eq_mul he hv

/-- If `e² ≡ e mod p`, then `eⁿ ≡ e mod p` for `n ≥ 1`. -/
-- blueprint: thm:idempotent-image-order
theorem _root_.MonoidAlgebra.exists_pow_sub_eq_mul {p : ℕ} {e : MonoidAlgebra k G}
    (he : ∃ c, e * e - e = (p : MonoidAlgebra k G) * c) {n : ℕ} (hn : 0 < n) :
    ∃ c, e ^ n - e = (p : MonoidAlgebra k G) * c := by
  obtain ⟨c, hc⟩ := he
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by rw [pow_one, sub_self, mul_zero]⟩
  | succ n _ ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d * e + c, ?_⟩
    calc e ^ (n + 1) - e = (e ^ n - e) * e + (e * e - e) := by
          rw [pow_succ, sub_mul]; abel
      _ = (p : MonoidAlgebra k G) * (d * e + c) := by rw [hd, hc, mul_add, mul_assoc]

/-- **`#(e ·)` is multiplicative in short exact sequences** of `G`-modules killed by `p`, for
`e² ≡ e mod p`: `e` acts by idempotents, so the image of `e` on `V₂` maps onto that on `V₃` with
kernel the image of `e` on `V₁`. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_eq_mul_of_exact {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] {_ : Module k V₁}
    [AddCommGroup V₂] {_ : Module k V₂} [AddCommGroup V₃] {_ : Module k V₃}
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} {ρ₃ : Representation k G V₃}
    (f : V₁ →ₗ[k] V₂) (g : V₂ →ₗ[k] V₃) (hf : ∀ σ v, f (ρ₁ σ v) = ρ₂ σ (f v))
    (hg : ∀ σ v, g (ρ₂ σ v) = ρ₃ σ (g v)) (hfi : Function.Injective f)
    (hgs : Function.Surjective g) (hfg : Function.Exact f g) {p : ℕ}
    (hp : ∀ v : V₂, (p • v : V₂) = 0)
    {e : MonoidAlgebra k G} (he : ∃ c, e * e - e = (p : MonoidAlgebra k G) * c) :
    natCardRange ρ₂ e = natCardRange ρ₁ e * natCardRange ρ₃ e := by
  have hfE (v : V₁) : f (ρ₁.asAlgebraHom e v) = ρ₂.asAlgebraHom e (f v) :=
    asAlgebraHom_apply_comm f hf e v
  have hgE (v : V₂) : g (ρ₂.asAlgebraHom e v) = ρ₃.asAlgebraHom e (g v) :=
    asAlgebraHom_apply_comm g hg e v
  -- `ψ : e V₂ → e V₃`, induced by `g`
  let ψ := g.restrict (p := LinearMap.range (ρ₂.asAlgebraHom e))
    (q := LinearMap.range (ρ₃.asAlgebraHom e)) fun x hx => by
      obtain ⟨v, rfl⟩ := hx
      exact ⟨g v, (hgE v).symm⟩
  have hψs : Function.Surjective ψ := by
    rintro ⟨_, w, rfl⟩
    obtain ⟨v, rfl⟩ := hgs w
    exact ⟨⟨_, v, rfl⟩, Subtype.ext (hgE v)⟩
  -- its kernel is `f (e V₁) ≅ e V₁`
  have hker : Nat.card (LinearMap.range (ρ₁.asAlgebraHom e)) = Nat.card (LinearMap.ker ψ) := by
    refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨⟨f x, ?_⟩, ?_⟩) ⟨fun x y h => ?_,
      fun y => ?_⟩)
    · obtain ⟨v, hv⟩ := x.property
      exact ⟨f v, by rw [← hfE, hv]⟩
    · exact LinearMap.mem_ker.2 (Subtype.ext (hfg.apply_apply_eq_zero x))
    · exact Subtype.ext (hfi (congrArg (fun z : LinearMap.ker ψ =>
        ((z : LinearMap.range (ρ₂.asAlgebraHom e)) : V₂)) h))
    · obtain ⟨⟨y, w, hw⟩, hy0⟩ := y
      have hgy : g y = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hy0)
      obtain ⟨x, rfl⟩ := (hfg y).1 hgy
      refine ⟨⟨ρ₁.asAlgebraHom e x, x, rfl⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact (by rw [hfE, ← hw, asAlgebraHom_apply_asAlgebraHom_apply he (hp w)] :
        f (ρ₁.asAlgebraHom e x) = f x)
  rw [natCardRange, natCardRange, natCardRange,
    Submodule.card_eq_card_quotient_mul_card (LinearMap.ker ψ),
    Nat.card_congr (ψ.quotKerEquivOfSurjective hψs).toEquiv, hker]

/-- In a finite monoid every element has an idempotent power `xᵏ`, `k ≥ 1`. -/
-- blueprint: thm:idempotent-image-order
theorem _root_.exists_pow_mul_pow_self_eq_pow {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ k : ℕ, 0 < k ∧ x ^ k * x ^ k = x ^ k := by
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => x ^ (n + 1)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  -- `x^m = x^(m + j (d + 1))` for `m ≥ a + 1`
  have hper (t j : ℕ) : x ^ (a + 1 + t) = x ^ (a + 1 + t + j * (d + 1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih]
      have h1 : x ^ (a + 1 + t + (j + 1) * (d + 1)) =
          x ^ (t + j * (d + 1)) * x ^ (a + d + 1 + 1) := by
        rw [← pow_add]
        congr 1
        ring
      rw [h1, ← h, ← pow_add]
      congr 1
      ring
  refine ⟨(a + 1) * (d + 1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), ?_⟩
  have h1 := hper (a * d + d) (a + 1)
  have e1 : a + 1 + (a * d + d) = (a + 1) * (d + 1) := by ring
  rw [e1] at h1
  rw [← pow_add]
  exact h1.symm

/-- **`#(e (F / pF)) = #(e F[p])` for a finite `G`-module `F`**, for `e² ≡ e mod p`, stated
through any `G`-modules `Z ≅ F / pF` (via a surjection `π` with kernel `pF`) and `Y ≅ F[p]` (via
an injection `ι` with image `F[p]`). An idempotent power `P` of `e` on `F` acts as `e` on `Z` and
on `F[p]`; the image of `e` on `Z` is `PF / p PF` and the image of `e` on `F[p]` is `(PF)[p]`,
which have the same order as `PF` is finite. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_eq_of_finite {F Z Y : Type*} [AddCommGroup F] {_ : Module k F} [Finite F]
    [AddCommGroup Z] {_ : Module k Z} [AddCommGroup Y] {_ : Module k Y} {τ : Representation k G F}
    {σ : Representation k G Z} {υ : Representation k G Y} {p : ℕ} (π : F →ₗ[k] Z)
    (hπ : ∀ g x, π (τ g x) = σ g (π x)) (hπs : Function.Surjective π)
    (hπk : ∀ x, π x = 0 ↔ ∃ y, x = (p • y : F)) (ι : Y →ₗ[k] F)
    (hι : ∀ g y, ι (υ g y) = τ g (ι y))
    (hιi : Function.Injective ι) (hιr : ∀ x, (∃ y, ι y = x) ↔ (p • x : F) = 0)
    {e : MonoidAlgebra k G} (he : ∃ c, e * e - e = (p : MonoidAlgebra k G) * c) :
    natCardRange σ e = natCardRange υ e := by
  -- an idempotent power `P = eᵏ` on `F`
  have : Finite (Module.End k F) :=
    Finite.of_injective (fun f : Module.End k F => (f : F → F)) DFunLike.coe_injective
  obtain ⟨n, hn0, hn⟩ := exists_pow_mul_pow_self_eq_pow (τ.asAlgebraHom e)
  rw [← map_pow, ← map_mul] at hn
  have hen := MonoidAlgebra.exists_pow_sub_eq_mul he hn0
  set P := τ.asAlgebraHom (e ^ n)
  have hPP (x : F) : P (P x) = P x := by
    rw [← mul_apply_eq_comp, ← map_mul, hn]
  have hPE {x : F} (hx : (p • x : F) = 0) : P x = τ.asAlgebraHom e x :=
    asAlgebraHom_apply_eq_of_sub_eq_mul hen hx
  have hZp (z : Z) : (p • z : Z) = 0 := by
    obtain ⟨w, rfl⟩ := hπs z
    rw [← map_nsmul, (hπk _).2 ⟨w, rfl⟩]
  have hYp (y : Y) : (p • y : Y) = 0 := hιi (by rw [map_nsmul, map_zero]; exact (hιr _).1 ⟨y, rfl⟩)
  -- `R = PF`, and multiplication by `p` on `R`
  set R := LinearMap.range P
  let f := (p • LinearMap.id : F →ₗ[k] F).comp R.subtype
  have hf (r : R) : f r = p • (r : F) := rfl
  have hRf : Nat.card R = Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) := by
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f),
      Nat.card_congr (f.quotKerEquivRange).toEquiv]
  -- the image of `e` on `Y` is `R[p]`
  have hY : natCardRange υ e = Nat.card (LinearMap.ker f) := by
    rw [natCardRange]
    refine Nat.card_congr (Equiv.ofBijective (fun y => ⟨⟨ι y, ?_⟩, ?_⟩) ⟨fun y y' h => ?_,
      fun x => ?_⟩)
    · obtain ⟨w, hw⟩ := y.property
      refine ⟨ι w, ?_⟩
      rw [← hw, asAlgebraHom_apply_comm ι hι, hPE ((hιr _).1 ⟨w, rfl⟩)]
    · rw [LinearMap.mem_ker (f := f), hf]
      exact (by rw [← map_nsmul, hYp, map_zero] : p • ι (y : Y) = 0)
    · exact Subtype.ext (hιi (congrArg (fun z : LinearMap.ker f => ((z : R) : F)) h))
    · obtain ⟨⟨x, w, rfl⟩, hx⟩ := x
      have hpx : (p • P w : F) = 0 := by
        have := (LinearMap.mem_ker (f := f)).1 hx
        rwa [hf] at this
      obtain ⟨y, hy⟩ := (hιr _).2 hpx
      refine ⟨⟨υ.asAlgebraHom e y, y, rfl⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact (by rw [asAlgebraHom_apply_comm ι hι, hy, ← hPE hpx, hPP] :
        ι (υ.asAlgebraHom e y) = P w)
  -- the image of `e` on `Z` is `π R ≅ R / pR`
  have hZ : Nat.card R = Nat.card (LinearMap.range f) * natCardRange σ e := by
    let g := π.comp R.subtype
    have hker : Nat.card (LinearMap.ker g) = Nat.card (LinearMap.range f) := by
      symm
      refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨⟨x, ?_⟩, ?_⟩) ⟨fun x y h => ?_,
        fun x => ?_⟩)
      · obtain ⟨r, hr⟩ := x.property
        rw [← hr, hf]
        exact R.smul_of_tower_mem p r.property
      · rw [LinearMap.mem_ker (f := g)]
        obtain ⟨r, hr⟩ := x.property
        exact (by rw [← hr, hf]; exact (hπk _).2 ⟨r, rfl⟩ : π x = 0)
      · exact Subtype.ext (congrArg (fun z : LinearMap.ker g => ((z : R) : F)) h)
      · obtain ⟨⟨x, w, rfl⟩, hx⟩ := x
        obtain ⟨y, hy⟩ := (hπk (P w)).1 ((LinearMap.mem_ker (f := g)).1 hx)
        refine ⟨⟨P w, ⟨P y, y, rfl⟩, ?_⟩, rfl⟩
        exact (by rw [← map_nsmul, ← hy, hPP] : p • P y = P w)
    have hrange : LinearMap.range g = LinearMap.range (σ.asAlgebraHom e) := by
      ext z
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨w, hw⟩ := r.property
        refine ⟨π w, ?_⟩
        exact (by rw [← hw, ← asAlgebraHom_apply_eq_of_sub_eq_mul hen (hZp _),
          ← asAlgebraHom_apply_comm π hπ] : σ.asAlgebraHom e (π w) = π (r : F))
      · rintro ⟨z, rfl⟩
        obtain ⟨w, rfl⟩ := hπs z
        refine ⟨⟨P w, w, rfl⟩, ?_⟩
        exact (by rw [asAlgebraHom_apply_comm π hπ,
          asAlgebraHom_apply_eq_of_sub_eq_mul hen (hZp _)] : π (P w) = σ.asAlgebraHom e (π w))
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker g),
      Nat.card_congr (g.quotKerEquivRange).toEquiv, hker, hrange, natCardRange]
  have hpos : 0 < Nat.card (LinearMap.range f) := Nat.card_pos
  have h := hRf.symm.trans hZ
  rw [mul_comm] at h
  rw [hY]
  exact (Nat.eq_of_mul_eq_mul_left hpos h).symm

/-- **Change of group**: `#e(V)` for `ρ ∘ α` is `#(α e)(V)` for `ρ`. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_comp {H : Type*} [Group H] (ρ' : Representation k H V) (α : G →* H)
    (e : MonoidAlgebra k G) :
    natCardRange (ρ'.comp α) e = natCardRange ρ' (MonoidAlgebra.mapDomain α e) := by
  have h : Representation.asAlgebraHom (ρ'.comp α) e =
      ρ'.asAlgebraHom (MonoidAlgebra.mapDomain α e) := by
    induction e using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, MonoidAlgebra.mapDomain_add, map_add]
    | single g r =>
      rw [asAlgebraHom_single, MonoidAlgebra.mapDomain_single, asAlgebraHom_single]
      rfl
  rw [natCardRange, natCardRange, h]

/-- **The regular module with coefficients in an `𝔽_p`-vector space**: for `N` finite with an
`𝔽_p`-structure, `#N = p^(dim N)` and `#e(N[G]) = #e(𝔽_p[G])^(dim N)` (`N ≅ 𝔽_pᵈ` and `e` acts
coordinatewise). -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_funLeft_eq_pow_of_module {N : Type*} [AddCommGroup N] [Module ℤ N]
    [Finite N] {p : ℕ} [Fact p.Prime] [Module (ZMod p) N] (e : MonoidAlgebra ℤ G) :
    Nat.card N = p ^ Module.finrank (ZMod p) N ∧
      natCardRange (funLeft ℤ G N) e =
        natCardRange (funLeft ℤ G (ZMod p)) e ^ Module.finrank (ZMod p) N := by
  have : Module.Finite (ZMod p) N := Module.Finite.of_finite
  set d := Module.finrank (ZMod p) N
  let b := Module.finBasis (ZMod p) N
  refine ⟨by rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := N), Nat.card_zmod], ?_⟩
  rw [natCardRange_congr_addEquiv (σ' := funLeft ℤ G (Fin d → ZMod p))
    (AddEquiv.piCongrRight fun _ => b.equivFun.toAddEquiv) (fun g v => funext fun x => by
      rw [funLeft_apply, AddEquiv.piCongrRight_apply, AddEquiv.piCongrRight_apply,
        funLeft_apply]) e]
  -- `e` acts coordinatewise on `(𝔽_p[G])ᵈ`
  set E₀ := (funLeft ℤ G (ZMod p)).asAlgebraHom e
  set E₁ := (funLeft ℤ G (Fin d → ZMod p)).asAlgebraHom e
  have hcoord (i : Fin d) (f : G → Fin d → ZMod p) :
      (fun y => E₁ f y i) = E₀ (fun y => f y i) :=
    asAlgebraHom_apply_comm (ρ := funLeft ℤ G (Fin d → ZMod p)) (σ := funLeft ℤ G (ZMod p))
      { toFun := fun f y => f y i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun g v => funext fun y => by
        rw [funLeft_apply]
        exact congrFun (funLeft_apply (k := ℤ) g v y) i) e f
  have key : Nat.card (LinearMap.range E₁) = Nat.card (Fin d → LinearMap.range E₀) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun F i => ⟨fun y => F.val y i, ?_⟩) ⟨fun F F' h => ?_, fun g => ?_⟩)
    · obtain ⟨f, hf⟩ := F.property
      exact ⟨fun y => f y i, by rw [← hcoord, ← hf]⟩
    · exact Subtype.ext (funext fun y => funext fun i =>
        congrArg (fun z => z.val y) (congrFun h i))
    · choose f hf using fun i => (g i).property
      refine ⟨⟨E₁ (fun y i => f i y), fun y i => f i y, rfl⟩, funext fun i => Subtype.ext ?_⟩
      exact (hcoord i _).trans (hf i)
  rw [natCardRange, natCardRange, key, Nat.card_fun, Nat.card_fin]

/-- **The regular module with coefficients in a group killed by `p`**: for `N` finite and killed by
the prime `p`, of order `pᵈ`, `#e(N[G]) = #e(𝔽_p[G])ᵈ`
(`Representation.natCardRange_funLeft_eq_pow_of_module`). -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_funLeft_eq_pow {N : Type*} [AddCommGroup N] [Module ℤ N] [Finite N]
    {p : ℕ} [hp : Fact p.Prime] (hN : ∀ x : N, p • x = 0) (e : MonoidAlgebra ℤ G) :
    ∃ d : ℕ, Nat.card N = p ^ d ∧
      natCardRange (funLeft ℤ G N) e = natCardRange (funLeft ℤ G (ZMod p)) e ^ d :=
  ⟨_, @natCardRange_funLeft_eq_pow_of_module G _ N _ _ _ p hp (AddCommGroup.zmodModule hN) e⟩

/-- `#e(N[G])` depends only on the additive group `N`. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_funLeft_congr {N N' : Type*} [AddCommGroup N] [Module ℤ N]
    [AddCommGroup N'] [Module ℤ N'] (φ : N ≃+ N') (e : MonoidAlgebra ℤ G) :
    natCardRange (funLeft ℤ G N) e = natCardRange (funLeft ℤ G N') e :=
  natCardRange_congr_addEquiv (AddEquiv.piCongrRight fun _ => φ) (fun g v => funext fun x => by
    rw [funLeft_apply, AddEquiv.piCongrRight_apply, AddEquiv.piCongrRight_apply, funLeft_apply]) e

end

end Representation

namespace Subrepresentation

open Representation

variable {k G : Type*} [CommRing k] [Group G] {X : Type*} [AddCommGroup X] {_ : Module k X}
  {ρ : Representation k G X}

/-- The subrepresentation `n W` of the multiples of the elements of `W`. -/
-- blueprint: thm:idempotent-image-order
def nsmul (W : Subrepresentation ρ) (n : ℕ) : Subrepresentation ρ where
  toSubmodule := W.toSubmodule.map (n • LinearMap.id)
  apply_mem_toSubmodule g x hx := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨ρ g y, W.apply_mem_toSubmodule g hy, by simp⟩

/-- `x ∈ n W` iff `x = n y` for some `y ∈ W`. -/
-- blueprint: thm:idempotent-image-order
theorem mem_nsmul {W : Subrepresentation ρ} {n : ℕ} {x : X} :
    x ∈ W.nsmul n ↔ ∃ y ∈ W, n • y = x :=
  Submodule.mem_map.trans (by simp only [LinearMap.smul_apply, LinearMap.id_apply]; rfl)

/-- The subrepresentation `{x | n x ∈ W}`. -/
-- blueprint: thm:idempotent-image-order
def comapNsmul (W : Subrepresentation ρ) (n : ℕ) : Subrepresentation ρ where
  toSubmodule := W.toSubmodule.comap (n • LinearMap.id)
  apply_mem_toSubmodule g x hx := by
    simp only [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
    rw [← map_nsmul]
    exact W.apply_mem_toSubmodule g hx

/-- `x ∈ {y | n y ∈ W}` iff `n x ∈ W`. -/
-- blueprint: thm:idempotent-image-order
theorem mem_comapNsmul {W : Subrepresentation ρ} {n : ℕ} {x : X} :
    x ∈ W.comapNsmul n ↔ n • x ∈ W :=
  Submodule.mem_comap.trans (by simp only [LinearMap.smul_apply, LinearMap.id_apply]; rfl)

/-- `#(e (B / A))` depends only on the subrepresentations `B` and `A`. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_subquotient_congr {A A' B B' : Subrepresentation ρ} (hB : B = B')
    (hA : A = A') (e : MonoidAlgebra k G) :
    natCardRange (B.subquotient A) e = natCardRange (B'.subquotient A') e := by
  subst hB hA
  rfl

/-- **`#(e (B / A))` through a model**: if `f : B → Z` is an equivariant surjection with kernel
`A ∩ B`, then `#(e (B / A)) = #(e Z)`. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_subquotient_eq_of_surjective {Z : Type*} [AddCommGroup Z] {_ : Module k Z}
    {σ : Representation k G Z} (B A : Subrepresentation ρ) (f : B.toSubmodule →ₗ[k] Z)
    (hf : ∀ g x, f (B.toRepresentation g x) = σ g (f x)) (hfs : Function.Surjective f)
    (hfk : ∀ x, f x = 0 ↔ (x : X) ∈ A) (e : MonoidAlgebra k G) :
    natCardRange (B.subquotient A) e = natCardRange σ e := by
  have hker : A.toSubmodule.comap B.toSubmodule.subtype = LinearMap.ker f := by
    ext x
    rw [Submodule.mem_comap, LinearMap.mem_ker, hfk]
    rfl
  let φ := (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hfs)
  refine natCardRange_congr φ (fun g x => ?_) e
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [subquotient_apply_mk]
    simp only [φ, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact hf g y

/-- **`#(e (B / 0))` through an injective model**: if `g : Z → X` is an equivariant injection
with image `B`, then `#(e (B / 0)) = #(e Z)`. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_subquotient_bot_eq_of_injective {Z : Type*} [AddCommGroup Z] {_ : Module k Z}
    {σ : Representation k G Z} (B : Subrepresentation ρ) (g : Z →ₗ[k] X)
    (hg : ∀ h z, g (σ h z) = ρ h (g z)) (hgi : Function.Injective g)
    (hgr : ∀ x, x ∈ B ↔ ∃ z, g z = x) (e : MonoidAlgebra k G) :
    natCardRange (B.subquotient ⊥) e = natCardRange σ e := by
  have hz (z : Z) : g z ∈ B.toSubmodule := (hgr _).2 ⟨z, rfl⟩
  let g' : Z →ₗ[k] B.toSubmodule := g.codRestrict B.toSubmodule hz
  let f := ((⊥ : Subrepresentation ρ).toSubmodule.comap B.toSubmodule.subtype).mkQ ∘ₗ g'
  have hfb : Function.Bijective f := by
    refine ⟨fun z z' h => hgi ?_, fun y => ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq, Submodule.mem_comap] at h
      have h' : (↑(g' z - g' z') : X) = 0 := (Submodule.mem_bot k).1 h
      rw [Submodule.coe_sub, sub_eq_zero] at h'
      exact h'
    · induction y using Submodule.Quotient.induction_on with
      | H y =>
        obtain ⟨z, hz⟩ := (hgr y).1 y.property
        exact ⟨z, congrArg _ (Subtype.ext hz)⟩
  symm
  refine natCardRange_congr (LinearEquiv.ofBijective f hfb) (fun h z => ?_) e
  rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply]
  exact (congrArg Submodule.Quotient.mk (Subtype.ext (hg h z))).trans
    (subquotient_apply_mk B ⊥ h (g' z)).symm

/-- **`#(e ·)` is multiplicative along `A ≤ B ≤ C`** when `C / A` is killed by `p`:
`#(e (C / A)) = #(e (C / B)) · #(e (B / A))`. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_subquotient_eq_mul {A B C : Subrepresentation ρ} (hAB : A ≤ B) (hBC : B ≤ C)
    {p : ℕ} (hp : ∀ x ∈ C, (p • x : X) ∈ A) {e : MonoidAlgebra k G}
    (he : ∃ c, e * e - e = (p : MonoidAlgebra k G) * c) :
    natCardRange (C.subquotient A) e =
      natCardRange (C.subquotient B) e * natCardRange (B.subquotient A) e := by
  rw [mul_comm]
  let f := Submodule.mapQ (A.toSubmodule.comap B.toSubmodule.subtype)
    (A.toSubmodule.comap C.toSubmodule.subtype) (Submodule.inclusion hBC)
    (show _ ≤ _ from fun _ hx => hx)
  let g := Submodule.mapQ (A.toSubmodule.comap C.toSubmodule.subtype)
    (B.toSubmodule.comap C.toSubmodule.subtype) LinearMap.id
    (show _ ≤ _ from fun _ hx => hAB hx)
  refine natCardRange_eq_mul_of_exact f g (fun σ x => ?_) (fun σ x => ?_) ?_ ?_ ?_ (p := p)
    (fun x => ?_) he
  · induction x using Submodule.Quotient.induction_on with
    | H y =>
      rw [subquotient_apply_mk]
      exact (subquotient_apply_mk C A σ (Submodule.inclusion hBC y)).symm
  · induction x using Submodule.Quotient.induction_on with
    | H y =>
      rw [subquotient_apply_mk]
      exact (subquotient_apply_mk C B σ y).symm
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      simp only [LinearMap.mem_ker, f, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact hx
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H y => exact ⟨Submodule.Quotient.mk y, rfl⟩
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      simp only [g, Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hy
        exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩
      · rintro ⟨w, hw⟩
        induction w using Submodule.Quotient.induction_on with
        | H b =>
          simp only [f, Submodule.mapQ_apply, Submodule.Quotient.eq] at hw
          have h1 : (y : X) - b ∈ A.toSubmodule := by
            rw [Submodule.mem_comap] at hw
            simpa using A.toSubmodule.neg_mem hw
          have h2 : (y : X) = ((y : X) - b) + b := by abel
          have h3 : (y : X) ∈ B.toSubmodule := by
            rw [h2]
            exact B.toSubmodule.add_mem (hAB h1) b.property
          exact h3
  · induction x using Submodule.Quotient.induction_on with
    | H y =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hp y y.property

/-- **`#(e (F / pF)) = #(e F[p])` for the finite subquotient `F = C / A`**: the subquotients
`C / (A + pC) ≅ F / pF` and `{x ∈ C | p x ∈ A} / A ≅ F[p]` have the same `#(e ·)`. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_subquotient_eq_of_finite {A C : Subrepresentation ρ}
    [Finite (C.toSubmodule ⧸ A.toSubmodule.comap C.toSubmodule.subtype)] {p : ℕ}
    {e : MonoidAlgebra k G} (he : ∃ c, e * e - e = (p : MonoidAlgebra k G) * c) :
    natCardRange (C.subquotient (A ⊔ C.nsmul p)) e =
      natCardRange ((C ⊓ A.comapNsmul p).subquotient A) e := by
  let π := Submodule.mapQ (A.toSubmodule.comap C.toSubmodule.subtype)
    ((A ⊔ C.nsmul p).toSubmodule.comap C.toSubmodule.subtype) LinearMap.id
    (show _ ≤ _ from fun _ hx => Submodule.mem_sup_left hx)
  let ι := Submodule.mapQ (A.toSubmodule.comap (C ⊓ A.comapNsmul p).toSubmodule.subtype)
    (A.toSubmodule.comap C.toSubmodule.subtype)
    (Submodule.inclusion (inf_le_left : (C ⊓ A.comapNsmul p).toSubmodule ≤ C.toSubmodule))
    (show _ ≤ _ from fun _ hx => hx)
  refine natCardRange_eq_of_finite (τ := C.subquotient A) π (fun g x => ?_) ?_ (fun x => ?_) ι
    (fun g y => ?_) ?_ (fun x => ?_) he
  · induction x using Submodule.Quotient.induction_on with
    | H y =>
      rw [subquotient_apply_mk]
      exact (subquotient_apply_mk C (A ⊔ C.nsmul p) g y).symm
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H y => exact ⟨Submodule.Quotient.mk y, rfl⟩
  · induction x using Submodule.Quotient.induction_on with
    | H c =>
      simp only [π, Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
      rw [Submodule.mem_comap, Submodule.coe_subtype, toSubmodule_sup, Submodule.mem_sup]
      constructor
      · rintro ⟨a, ha, x, hx, hax⟩
        obtain ⟨c', hc', rfl⟩ := mem_nsmul.1 hx
        refine ⟨Submodule.Quotient.mk ⟨c', hc'⟩, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap]
        have : ((c - p • ⟨c', hc'⟩ : C.toSubmodule) : X) = a := by
          rw [Submodule.coe_sub, ← hax, Submodule.coe_smul_of_tower]
          abel
        rw [Submodule.coe_subtype, this]
        exact ha
      · rintro ⟨y, hy⟩
        induction y using Submodule.Quotient.induction_on with
        | H c' =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap,
            Submodule.coe_subtype] at hy
          refine ⟨_, hy, p • (c' : X), mem_nsmul.2 ⟨c', c'.property, rfl⟩, ?_⟩
          rw [Submodule.coe_sub, Submodule.coe_smul_of_tower]
          abel
  · induction y using Submodule.Quotient.induction_on with
    | H y =>
      rw [subquotient_apply_mk]
      exact (subquotient_apply_mk C A g (Submodule.inclusion
        (inf_le_left : (C ⊓ A.comapNsmul p).toSubmodule ≤ C.toSubmodule) y)).symm
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      simp only [LinearMap.mem_ker, ι, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact hx
  · induction x using Submodule.Quotient.induction_on with
    | H c =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.coe_subtype, Submodule.coe_smul_of_tower]
      constructor
      · rintro ⟨y, hy⟩
        induction y using Submodule.Quotient.induction_on with
        | H y =>
          simp only [ι, Submodule.mapQ_apply, Submodule.Quotient.eq] at hy
          rw [Submodule.mem_comap, Submodule.coe_subtype] at hy
          have h1 : (p • (y : X)) ∈ A.toSubmodule := (mem_comapNsmul.1 (y.property.2))
          have h2 : (p • ((y : X) - c)) ∈ A.toSubmodule := by
            have := A.toSubmodule.smul_of_tower_mem p hy
            simpa [smul_sub] using this
          have h3 : (p • (c : X)) = p • (y : X) - p • ((y : X) - c) := by
            rw [smul_sub]
            abel
          rw [h3]
          exact A.toSubmodule.sub_mem h1 h2
      · intro hc
        exact ⟨Submodule.Quotient.mk ⟨c, c.property, mem_comapNsmul.2 hc⟩, rfl⟩

/-- A subrepresentation of `σ`, as a subrepresentation of `σ ∘ α`. -/
-- blueprint: thm:idempotent-image-order
def comp {H : Type*} [Group H] {σ : Representation k H X} (B : Subrepresentation σ)
    (α : G →* H) : Subrepresentation (σ.comp α) where
  toSubmodule := B.toSubmodule
  apply_mem_toSubmodule g _ hv := B.apply_mem_toSubmodule (α g) hv

/-- **Change of group for subquotients**: `#e((B / A)|_α) = #(α e)(B / A)`. -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_subquotient_comp {H : Type*} [Group H] {σ : Representation k H X}
    (B A : Subrepresentation σ) (α : G →* H) (e : MonoidAlgebra k G) :
    natCardRange ((B.comp α).subquotient (A.comp α)) e =
      natCardRange (B.subquotient A) (MonoidAlgebra.mapDomain α e) :=
  natCardRange_comp (B.subquotient A) α e

omit [Group G] in
/-- `⊤` as a subrepresentation of `σ ∘ α`. -/
-- blueprint: thm:idempotent-image-order
theorem top_comp [Group G] {H : Type*} [Group H] {σ : Representation k H X} (α : G →* H) :
    (⊤ : Subrepresentation σ).comp α = ⊤ :=
  rfl

/-- `n B` as a subrepresentation of `σ ∘ α`. -/
-- blueprint: thm:idempotent-image-order
theorem nsmul_comp {H : Type*} [Group H] {σ : Representation k H X} (B : Subrepresentation σ)
    (n : ℕ) (α : G →* H) : (B.nsmul n).comp α = (B.comp α).nsmul n :=
  rfl

/-- `{x | n x ∈ B}` as a subrepresentation of `σ ∘ α`. -/
-- blueprint: thm:idempotent-image-order
theorem comapNsmul_comp {H : Type*} [Group H] {σ : Representation k H X}
    (B : Subrepresentation σ) (n : ℕ) (α : G →* H) :
    (B.comapNsmul n).comp α = (B.comp α).comapNsmul n :=
  rfl

/-- `⊥` as a subrepresentation of `σ ∘ α`. -/
-- blueprint: thm:idempotent-image-order
theorem bot_comp {H : Type*} [Group H] {σ : Representation k H X} (α : G →* H) :
    (⊥ : Subrepresentation σ).comp α = ⊥ :=
  rfl

/-- **`#e(X / nX)` is invariant under equivariant additive equivalences** (over `ℤ`). -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_top_nsmul_congr {G' X' Y' : Type*} [Group G'] [AddCommGroup X']
    [AddCommGroup Y'] {iX : Module ℤ X'} {iY : Module ℤ Y'} {ρ' : Representation ℤ G' X'}
    {σ' : Representation ℤ G' Y'} (f : X' ≃+ Y') (hf : ∀ g x, f (ρ' g x) = σ' g (f x)) (n : ℕ)
    (e : MonoidAlgebra ℤ G') :
    natCardRange ((⊤ : Subrepresentation ρ').subquotient ((⊤ : Subrepresentation ρ').nsmul n)) e =
      natCardRange ((⊤ : Subrepresentation σ').subquotient
        ((⊤ : Subrepresentation σ').nsmul n)) e := by
  obtain rfl : iX = AddCommGroup.toIntModule X' := Subsingleton.elim _ _
  obtain rfl : iY = AddCommGroup.toIntModule Y' := Subsingleton.elim _ _
  set T := (⊤ : Subrepresentation σ')
  let q := (T.nsmul n).toSubmodule.comap T.toSubmodule.subtype
  let g₀ : (⊤ : Subrepresentation ρ').toSubmodule →ₗ[ℤ] T.toSubmodule :=
    f.toIntLinearEquiv.toLinearMap.restrict fun _ _ => Submodule.mem_top
  refine natCardRange_subquotient_eq_of_surjective _ _ (q.mkQ ∘ₗ g₀) (fun g x => ?_) (fun z => ?_)
    (fun x => ?_) e
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
      subquotient_apply_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hf g x))
  · induction z using Submodule.Quotient.induction_on with
    | H y =>
      exact ⟨⟨f.symm y, Submodule.mem_top⟩, congrArg q.mkQ (Subtype.ext (f.apply_symm_apply _))⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap]
    constructor
    · intro h
      obtain ⟨y, -, hy⟩ := mem_nsmul.1 h
      refine mem_nsmul.2 ⟨f.symm y, Submodule.mem_top, f.injective ?_⟩
      rw [map_nsmul, f.apply_symm_apply]
      exact hy
    · intro h
      obtain ⟨y, -, hy⟩ := mem_nsmul.1 h
      refine mem_nsmul.2 ⟨f y, Submodule.mem_top, ?_⟩
      rw [← map_nsmul, hy]
      rfl

/-- **`#e(X[n])` is invariant under equivariant additive equivalences** (over `ℤ`). -/
-- blueprint: thm:idempotent-image-order
theorem natCardRange_torsion_congr {G' X' Y' : Type*} [Group G'] [AddCommGroup X']
    [AddCommGroup Y'] {iX : Module ℤ X'} {iY : Module ℤ Y'} {ρ' : Representation ℤ G' X'}
    {σ' : Representation ℤ G' Y'} (f : X' ≃+ Y') (hf : ∀ g x, f (ρ' g x) = σ' g (f x)) (n : ℕ)
    (e : MonoidAlgebra ℤ G') :
    natCardRange (((⊥ : Subrepresentation ρ').comapNsmul n).subquotient ⊥) e =
      natCardRange (((⊥ : Subrepresentation σ').comapNsmul n).subquotient ⊥) e := by
  obtain rfl : iX = AddCommGroup.toIntModule X' := Subsingleton.elim _ _
  obtain rfl : iY = AddCommGroup.toIntModule Y' := Subsingleton.elim _ _
  set B := (⊥ : Subrepresentation ρ').comapNsmul n
  set B' := (⊥ : Subrepresentation σ').comapNsmul n
  have hmem (x : X') (hx : x ∈ B.toSubmodule) : f x ∈ B'.toSubmodule := by
    have hx' : n • x = 0 := (Submodule.mem_bot ℤ).1 (mem_comapNsmul.1 hx)
    refine mem_comapNsmul.2 ((Submodule.mem_bot ℤ).2 ?_)
    rw [← map_nsmul, hx', map_zero]
  let q := (⊥ : Subrepresentation σ').toSubmodule.comap B'.toSubmodule.subtype
  let g₀ : B.toSubmodule →ₗ[ℤ] B'.toSubmodule := f.toIntLinearEquiv.toLinearMap.restrict hmem
  refine natCardRange_subquotient_eq_of_surjective _ _ (q.mkQ ∘ₗ g₀) (fun g x => ?_) (fun z => ?_)
    (fun x => ?_) e
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
      subquotient_apply_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hf g x))
  · induction z using Submodule.Quotient.induction_on with
    | H y =>
      have hy : n • (f.symm y.val) = 0 := by
        rw [← map_nsmul, (Submodule.mem_bot ℤ).1 (mem_comapNsmul.1 y.property), map_zero]
      exact ⟨⟨f.symm y.val, mem_comapNsmul.2 ((Submodule.mem_bot ℤ).2 hy)⟩,
        congrArg q.mkQ (Subtype.ext (f.apply_symm_apply _))⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap]
    exact ((Submodule.mem_bot ℤ).trans f.map_eq_zero_iff).trans (Submodule.mem_bot ℤ).symm

end Subrepresentation

/-! ### Maschke's theorem, as an equivariant projection -/

/-- **`N` acts as `1` on elements killed by `p`** when `N ≡ 1 mod p` (`nsmul_eq_nsmul_of_modEq`).
With `Nat.exists_mul_mod_eq_one_of_coprime`, this inverts an integer prime to `p` on a group
killed by `p`. -/
-- blueprint: thm:idempotent-image-order
theorem nsmul_eq_self_of_mod_eq_one {M : Type*} [AddMonoid M] {N p : ℕ} (hN : N % p = 1)
    {v : M} (hv : p • v = 0) : N • v = v := by
  have hp : p ≠ 1 := by
    rintro rfl
    rw [Nat.mod_one] at hN
    exact zero_ne_one hN
  rw [nsmul_eq_nsmul_of_modEq (hN.trans (Nat.one_mod_eq_one.2 hp).symm) hv, one_nsmul]

/-- **A projection onto a subgroup of an `𝔽_p`-vector space**: for `V` with an `𝔽_p`-structure,
every subgroup `S` is the image of an additive projection `π` (`π = 1` on `S`), from a complement
of the `𝔽_p`-subspace `S`. -/
-- blueprint: thm:idempotent-image-order
theorem Submodule.exists_proj_of_zmodModule {V : Type*} [AddCommGroup V] [Module ℤ V] {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) V] (S : Submodule ℤ V) :
    ∃ π : V →ₗ[ℤ] V, (∀ v, π v ∈ S) ∧ ∀ v ∈ S, π v = v := by
  let S' : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p S.toAddSubgroup
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective S'.subtype S'.ker_subtype
  refine ⟨(S'.subtype ∘ₗ g).toAddMonoidHom.toIntLinearMapOfModule, fun v => ?_, fun v hv => ?_⟩
  · rw [AddMonoidHom.toIntLinearMapOfModule_apply]
    exact (g v).property
  · rw [AddMonoidHom.toIntLinearMapOfModule_apply]
    exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨v, hv⟩)

/-- **A projection onto a subgroup of a group killed by a prime `p`**
(`Submodule.exists_proj_of_zmodModule`, for `AddCommGroup.zmodModule`). -/
-- blueprint: thm:idempotent-image-order
theorem Submodule.exists_proj_of_nsmul_eq_zero {V : Type*} [AddCommGroup V] [Module ℤ V]
    {p : ℕ} [hp : Fact p.Prime] (hV : ∀ v : V, p • v = 0) (S : Submodule ℤ V) :
    ∃ π : V →ₗ[ℤ] V, (∀ v, π v ∈ S) ∧ ∀ v ∈ S, π v = v :=
  @Submodule.exists_proj_of_zmodModule V _ _ p hp (AddCommGroup.zmodModule hV) S

/-- **Maschke's theorem, as an equivariant projection**: for a finite group `Q` of order prime to
the prime `p` acting on a group `V` killed by `p`, every subrepresentation `S` is the image of an
equivariant projection `P` (`P = 1` on `S`). Average the conjugates `q⁻¹ π q` of a projection `π`
onto `S` (`Submodule.exists_proj_of_nsmul_eq_zero`) and multiply by an inverse of `#Q` modulo
`p`, as in Mathlib's `LinearMap.equivariantProjection`. -/
-- blueprint: thm:idempotent-image-order
theorem Representation.exists_equivariant_proj_of_nsmul_eq_zero {Q V : Type*} [Group Q]
    [Finite Q] [AddCommGroup V] {iV : Module ℤ V} (ρ : Representation ℤ Q V) {p : ℕ}
    [hp : Fact p.Prime] (hV : ∀ v : V, p • v = 0) (hQ : (Nat.card Q).Coprime p)
    (S : Submodule ℤ V) (hS : ∀ q, S ≤ S.comap (ρ q)) :
    ∃ P : V →ₗ[ℤ] V, (∀ q v, P (ρ q v) = ρ q (P v)) ∧ (∀ v, P v ∈ S) ∧ ∀ v ∈ S, P v = v := by
  obtain rfl : iV = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  have : Fintype Q := Fintype.ofFinite Q
  obtain ⟨π, hπS, hπ⟩ := Submodule.exists_proj_of_nsmul_eq_zero hV S
  -- `#Q m ≡ 1 mod p`
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hQ hp.out.one_lt
  have hmQ (v : V) : (m * Nat.card Q) • v = v :=
    nsmul_eq_self_of_mod_eq_one (by rwa [mul_comm]) (hV v)
  have hρ (a b : Q) (w : V) : ρ a (ρ b w) = ρ (a * b) w := by
    rw [map_mul, mul_apply_eq_comp]
  refine ⟨m • ∑ q : Q, ρ q⁻¹ ∘ₗ π ∘ₗ ρ q, fun r v => ?_, fun v => ?_, fun v hv => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_nsmul,
      map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight r) _ _ fun q => ?_
    rw [Equiv.coe_mulRight, hρ q r, hρ r, mul_inv_rev, mul_inv_cancel_left]
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    exact S.nsmul_mem (S.sum_mem fun q _ => hS q⁻¹ (hπS _)) m
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have h (q : Q) : ρ q⁻¹ (π (ρ q v)) = v := by
      rw [hπ _ (hS q hv), hρ, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_const, Finset.card_univ,
      Fintype.card_eq_nat_card, smul_smul, hmQ]
