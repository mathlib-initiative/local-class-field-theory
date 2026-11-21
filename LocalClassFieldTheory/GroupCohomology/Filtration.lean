/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Cohomology of complete filtered modules

Let `G` be a group and `M` a `G`-module with a decreasing filtration `M = M⁰ ⊇ M¹ ⊇ ⋯` by
subrepresentations which is complete and separated. If `Hⁿ(G, Mⁱ/Mⁱ⁺¹) = 0` for all `i` (and a
fixed `n ≥ 1`), then `Hⁿ(G, M) = 0`: a cocycle is a coboundary `∂(c₀ + c₁ + ⋯)` with `cᵢ` valued
in `Mⁱ`, the sum converging by completeness.

## Main definitions

* `Subrepresentation.subquotient`: the subquotient representation `F₁ / (F₂ ∩ F₁)` of two
  subrepresentations `F₁, F₂`.
* `Subrepresentation.subquotientRep`: the subquotient `F₁ / (F₂ ∩ F₁)` as an object of `Rep A G`.

## Main statements

* `groupCohomology.isZero_of_isComplete_filtration`: for `n ≥ 1`, `Hⁿ(G, M) = 0` if `Hⁿ` of every
  graded piece of a complete and separated filtration of `M` vanishes.

## Implementation notes

The filtration is `F : ℕ → Subrepresentation M.ρ`, antitone with `F 0 = ⊤`. That `M` is the
limit of the `M / Mⁱ` is split into two hypotheses: separatedness (`⋂ᵢ Fᵢ = 0`) and completeness
(every sequence that is Cauchy for the filtration converges). The graded pieces are
`Subrepresentation.subquotientRep (F i) (F (i + 1))`.

This file formalises the blueprint node `thm:complete-filtration` of chapter `chap:units`.

## References

* J.-P. Serre, *Local Fields*, Chapter XII, §3

## Tags

group cohomology, filtration, complete filtration, subquotient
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

/-- The subquotient action on the class of `y ∈ F₁` is the class of the action on `y`. -/
-- blueprint: thm:complete-filtration
@[simp]
theorem subquotient_apply_mk (F₁ F₂ : Subrepresentation ρ) (g : G) (y : F₁.toSubmodule) :
    F₁.subquotient F₂ g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (F₁.toRepresentation g y) :=
  rfl

/-- The subquotient `F₁ / (F₂ ∩ F₁)` as an object of `Rep A G`. -/
-- blueprint: thm:complete-filtration
abbrev subquotientRep {A G W : Type} [CommRing A] [Monoid G] [AddCommGroup W] [Module A W]
    {ρ : Representation A G W} (F₁ F₂ : Subrepresentation ρ) : Rep A G :=
  Rep.of (F₁.subquotient F₂)

end Subrepresentation

namespace inhomogeneousCochains

/-- The inhomogeneous differential commutes with post-composition by a `G`-equivariant linear
map. -/
-- blueprint: thm:complete-filtration
theorem d_comp_linearMap {k G : Type} [CommRing k] [Group G] {A B : Rep k G} (φ : A →ₗ[k] B)
    (hφ : ∀ g x, φ (A.ρ g x) = B.ρ g (φ x)) (n : ℕ) (f : (Fin n → G) → A) :
    inhomogeneousCochains.d B n (φ ∘ f) = φ ∘ inhomogeneousCochains.d A n f := by
  funext g
  simp [d_hom_apply, hφ, map_sum]

/-- The inhomogeneous differential preserves cochains valued in a subrepresentation. -/
-- blueprint: thm:complete-filtration
theorem d_mem_of_forall_mem {k G : Type} [CommRing k] [Group G] {A : Rep k G}
    (F : Subrepresentation A.ρ) {n : ℕ} (f : (Fin n → G) → A) (hf : ∀ x, f x ∈ F)
    (g : Fin (n + 1) → G) : inhomogeneousCochains.d A n f g ∈ F := by
  rw [d_hom_apply]
  refine F.toSubmodule.add_mem (F.apply_mem_toSubmodule _ (hf _)) ?_
  exact F.toSubmodule.sum_mem fun j _ => F.toSubmodule.smul_mem _ (hf _)

end inhomogeneousCochains

namespace groupCohomology

/-- `Hⁿ⁺¹(G, A) = 0` if and only if every inhomogeneous `(n+1)`-cocycle is a coboundary. -/
-- blueprint: thm:complete-filtration
theorem isZero_groupCohomology_succ_iff {k G : Type} [CommRing k] [Group G] (A : Rep k G)
    (m : ℕ) :
    Limits.IsZero (groupCohomology A (m + 1)) ↔
      ∀ f : (Fin (m + 1) → G) → A, inhomogeneousCochains.d A (m + 1) f = 0 →
        ∃ c : (Fin m → G) → A, inhomogeneousCochains.d A m c = f := by
  unfold groupCohomology
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h x hx
    obtain ⟨c, hc⟩ := h x (by simpa using hx)
    exact ⟨c, by simpa using hc⟩
  · intro h x hx
    obtain ⟨c, hc⟩ := h x (by simpa using hx)
    exact ⟨c, by simpa using hc⟩

/-- **One-step approximation.** A cocycle valued in `Fᵢ` is, up to a coboundary of a cochain
valued in `Fᵢ`, a cocycle valued in `Fᵢ₊₁`, provided `Hⁿ(G, Fᵢ/Fᵢ₊₁) = 0`. -/
-- blueprint: thm:complete-filtration
theorem exists_sub_d_mem_of_isZero_subquotient {k G : Type} [CommRing k] [Group G] {M : Rep k G}
    (F₁ F₂ : Subrepresentation M.ρ) (m : ℕ)
    (hgr : Limits.IsZero (groupCohomology (F₁.subquotientRep F₂) (m + 1)))
    (f : (Fin (m + 1) → G) → M) (hf : inhomogeneousCochains.d M (m + 1) f = 0)
    (hmem : ∀ x, f x ∈ F₁) :
    ∃ c : (Fin m → G) → M, (∀ x, c x ∈ F₁) ∧
      ∀ x, f x - inhomogeneousCochains.d M m c x ∈ F₂ := by
  set N := F₂.toSubmodule.comap F₁.toSubmodule.subtype
  let A₁ : Rep k G := Rep.of F₁.toRepresentation
  let Q : Rep k G := F₁.subquotientRep F₂
  let ι : A₁ →ₗ[k] M := F₁.toSubmodule.subtype
  let p : A₁ →ₗ[k] Q := N.mkQ
  have hι : ∀ g x, ι (A₁.ρ g x) = M.ρ g (ι x) := fun _ _ => rfl
  have hp : ∀ g x, p (A₁.ρ g x) = Q.ρ g (p x) := fun _ _ => rfl
  let f₁ : (Fin (m + 1) → G) → A₁ := fun x => ⟨f x, hmem x⟩
  have hf₁ : inhomogeneousCochains.d A₁ (m + 1) f₁ = 0 := by
    funext x
    apply Subtype.val_injective
    have h := congrFun (inhomogeneousCochains.d_comp_linearMap ι hι (m + 1) f₁) x
    have hcomp : ⇑ι ∘ f₁ = f := rfl
    rw [hcomp, hf] at h
    exact h.symm
  let fbar : (Fin (m + 1) → G) → Q := p ∘ f₁
  have hfbar : inhomogeneousCochains.d Q (m + 1) fbar = 0 := by
    rw [inhomogeneousCochains.d_comp_linearMap p hp, hf₁]
    funext x
    exact map_zero p
  obtain ⟨cbar, hcbar⟩ := (isZero_groupCohomology_succ_iff Q m).1 hgr fbar hfbar
  choose c₁ hc₁ using fun x => N.mkQ_surjective (cbar x)
  refine ⟨fun x => (c₁ x : M), fun x => (c₁ x).property, fun x => ?_⟩
  have hc : (fun x => (c₁ x : M)) = ι ∘ c₁ := rfl
  have hpc : p ∘ c₁ = cbar := funext hc₁
  rw [hc, inhomogeneousCochains.d_comp_linearMap ι hι]
  have key : p (f₁ x - inhomogeneousCochains.d A₁ m c₁ x) = 0 := by
    have h1 := congrFun (inhomogeneousCochains.d_comp_linearMap p hp m c₁) x
    rw [hpc, hcbar] at h1
    rw [map_sub]
    exact sub_eq_zero.2 h1
  exact (Submodule.Quotient.mk_eq_zero N).1 key

/-- **Vanishing for complete filtrations.** Let `G` be a group, `M` a `k`-linear `G`-module and
`F : ℕ → Subrepresentation M.ρ` a decreasing filtration with `F 0 = ⊤` which is separated
(`⋂ᵢ Fᵢ = 0`) and complete (every sequence that is Cauchy for the filtration converges). If
`n ≥ 1` and `Hⁿ(G, Fᵢ / Fᵢ₊₁) = 0` for every `i`, then `Hⁿ(G, M) = 0`. -/
-- blueprint: thm:complete-filtration
theorem isZero_of_isComplete_filtration {k G : Type} [CommRing k] [Group G] (M : Rep k G)
    (F : ℕ → Subrepresentation M.ρ) (hF0 : F 0 = ⊤) (hF : Antitone F)
    (hsep : ∀ x : M, (∀ i, x ∈ F i) → x = 0)
    (hcomplete : ∀ f : ℕ → M, (∀ {i j}, i ≤ j → f j - f i ∈ F i) →
      ∃ x : M, ∀ i, f i - x ∈ F i)
    (n : ℕ) (hn : 0 < n)
    (hgr : ∀ i, Limits.IsZero (groupCohomology ((F i).subquotientRep (F (i + 1))) n)) :
    Limits.IsZero (groupCohomology M n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine (isZero_groupCohomology_succ_iff M m).2 fun f hf => ?_
  -- `C i` : the `(m+1)`-cocycles valued in `Fᵢ`.
  let C : ℕ → Type := fun i => {φ : (Fin (m + 1) → G) → M //
    inhomogeneousCochains.d M (m + 1) φ = 0 ∧ ∀ x, φ x ∈ F i}
  have step : ∀ i (φ : C i), ∃ c : (Fin m → G) → M, (∀ x, c x ∈ F i) ∧
      ∀ x, φ.val x - inhomogeneousCochains.d M m c x ∈ F (i + 1) := fun i φ =>
    exists_sub_d_mem_of_isZero_subquotient (F i) (F (i + 1)) m (hgr i) φ.val φ.property.1
        φ.property.2
  choose c hc hc' using step
  have hdd : ∀ b : (Fin m → G) → M,
      inhomogeneousCochains.d M (m + 1) (inhomogeneousCochains.d M m b) = 0 := fun b => by
    simpa using ConcreteCategory.congr_hom (inhomogeneousCochains.d_comp_d (A := M) (n := m)) b
  -- successive approximation: `seq (i+1) = seq i - d (c i (seq i))`.
  let seq : ∀ i, C i := fun i => Nat.rec (motive := C) ⟨f, hf, fun x => by rw [hF0]; trivial⟩
    (fun i φ => ⟨φ.val - inhomogeneousCochains.d M m (c i φ),
      by rw [map_sub, φ.property.1, hdd, sub_zero], hc' i φ⟩) i
  let cs : ℕ → (Fin m → G) → M := fun i => c i (seq i)
  have hcs : ∀ i x, cs i x ∈ F i := fun i => hc i (seq i)
  let s : ℕ → (Fin m → G) → M := fun j => ∑ i ∈ Finset.range j, cs i
  have hs : ∀ j, f - inhomogeneousCochains.d M m (s j) = (seq j).val := by
    intro j
    induction j with
    | zero => simp [s, seq]
    | succ j ih =>
      rw [show s (j + 1) = s j + cs j from Finset.sum_range_succ _ _, map_add, ← sub_sub, ih]
  have hcauchy : ∀ x {i j : ℕ}, i ≤ j → s j x - s i x ∈ F i := by
    intro x i j hij
    have : s j x - s i x = ∑ l ∈ Finset.Ico i j, cs l x := by
      simp only [s, Finset.sum_apply]
      exact (Finset.sum_Ico_eq_sub _ hij).symm
    rw [this]
    exact (F i).toSubmodule.sum_mem fun l hl => hF (Finset.mem_Ico.1 hl).1 (hcs l x)
  choose lim hlim using fun x => hcomplete (fun j => s j x) (hcauchy x)
  refine ⟨lim, ?_⟩
  funext x
  have h0 : f x - inhomogeneousCochains.d M m lim x = 0 := by
    refine hsep _ fun j => ?_
    have e : f x - inhomogeneousCochains.d M m lim x =
        (seq j).val x + inhomogeneousCochains.d M m (s j - lim) x := by
      rw [← hs j, map_sub]
      simp only [Pi.sub_apply]
      abel
    rw [e]
    exact (F j).toSubmodule.add_mem ((seq j).property.2 x)
      (inhomogeneousCochains.d_mem_of_forall_mem (F j) _ (fun y => hlim y j) x)
  exact (sub_eq_zero.1 h0).symm

end groupCohomology
