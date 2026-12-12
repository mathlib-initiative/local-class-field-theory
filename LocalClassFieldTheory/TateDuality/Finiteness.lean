/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Layers
public import LocalClassFieldTheory.Reciprocity
public import LocalClassFieldTheory.TateDuality.CohomologicalDimension
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DualFreeBiproductIso
public import CFT.RepresentationTheory.Homological.ContCohomology.Tate
public import CFT.RepresentationTheory.Homological.ContCohomology.TateLES
public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteNormMult
public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.FreeResolution
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreePresentation
public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Finiteness of the Galois cohomology of a finite module

For `K` a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)` and `A` a
finite discrete `G_K`-module of order prime to the characteristic of `K`, every profinite Tate
cohomology group `Ĥⁱ(G_K, A)` (`ContinuousCohomology.tateProfinite A i`, `i ∈ ℤ`) is finite.

The order hypothesis is necessary: for `K` of characteristic `p > 0`, Artin–Schreier theory gives
`H¹(G_K, ℤ/pℤ) ≅ K / ℘(K)` with `℘(x) = xᵖ - x`, which is infinite. It is automatic when `K` has
characteristic zero.

## Main statements

* `ContinuousCohomology.finite_tateProfinite_zero`: `Ĥ⁰(G, A)` is finite for every profinite group
  `G` and finite `A`.
* `LocalField.finite_tateProfinite_one`: `Ĥ¹(G_K, A)` is finite when `A` is finite and discrete
  with `#A` nonzero in `K`.
* `SeparableClosure.exists_mono_homRep_rootsOfUnityRep`: a finite discrete `G_K`-module `A` with
  `#A` nonzero in `K` embeds in `Hom(F, μ_{#A})` for some finitely generated `ℤ`-free discrete
  `G_K`-module `F`.
* `LocalField.finite_tateProfinite_two_homRep_rootsOfUnityRep`: `Ĥ²(G_K, Hom(F, μ_n))` is finite
  for `F` finitely generated, `ℤ`-free and discrete and `n` nonzero in `K`.
* `LocalField.finite_tateProfinite_two`: `Ĥ²(G_K, A)` is finite when `A` is finite and discrete
  with `#A` nonzero in `K`.
* `LocalField.finite_tateProfinite_of_finite`: `Ĥⁱ(G_K, A)` is finite for every `i ∈ ℤ`, when `A`
  is finite and discrete with `#A` nonzero in `K`.

## Implementation notes

The proof of `LocalField.finite_tateProfinite_of_finite` splits by degree.

* `i = 0`: `Ĥ⁰(G, A)` is the limit of the finite layers `Ĥ⁰(G/V, A^V)` along deflation, each a
  quotient of `(A^V)^{G/V} ⊆ A`, so of cardinality at most `#A`; a cofiltered limit of finite
  modules of uniformly bounded cardinality is finite
  (`ModuleCat.finite_limit_of_forall_natCard_le`). This holds for every profinite group.
* `i < 0`: `Ĥⁱ(G_K, A) = 0` (`LocalField.isZero_tateProfinite_of_neg_of_finite`, in
  `TateDuality/NegativeDegrees.lean`): the deflation transitions of the limit vanish deep enough,
  because `K` has unramified extensions of every degree.
* `i = 1`: `Ĥ¹(G_K, A)` is the filtered colimit of the finite layers `H¹(G_K/V, A^V)`, and a
  filtered colimit of finite modules of uniformly bounded cardinality is finite
  (`ModuleCat.finite_colimit_of_forall_natCard_le`). For `V` below an open normal `U₀` acting
  trivially on `A`, inflation-restriction bounds `#H¹(G_K/V, A^V)` by
  `#H¹(G_K/U₀, A) · #Hom(U₀/V, A)`. Local reciprocity for `F_V / F_{U₀}`
  (`LocalField.normResidueMulEquiv`) gives a surjection `F_{U₀}ˣ → (U₀/V)ᵃᵇ`, and a homomorphism
  to `A` kills the `#A`-th powers, so `#Hom(U₀/V, A) ≤ #A ^ #(F_{U₀}ˣ / F_{U₀}ˣ^{#A})`, which is
  finite and independent of `V` (`LocalField.finiteIndex_range_powMonoidHom`; this is where
  `#A` nonzero in `K` is used).
* `i = 2`: `A` embeds in a finite module `Y = Hom(F, μ_n)`, `n = #A`, with `F` finitely generated,
  `ℤ`-free and discrete (`SeparableClosure.exists_mono_homRep_rootsOfUnityRep`): the characters
  `A → μ_n` separate points (`SeparableClosure.exists_linearMap_rootsOfUnityRep_apply_ne_zero`),
  so `A` embeds in `Hom(A', μ_n)` for `A' = Hom(A, μ_n)`, and a free presentation `F ↠ A'` turns
  this into `A ↪ Hom(F, μ_n)`. In the long exact sequence of `0 → A → Y → Q → 0` the stretch
  `Ĥ¹(Q) → Ĥ²(A) → Ĥ²(Y)` is exact, and both ends are finite: `Ĥ¹(Q)` by the case `i = 1` (`Q` is
  finite and killed by `n`), and `Ĥ²(Y)` by
  `LocalField.finite_tateProfinite_two_homRep_rootsOfUnityRep`. For the latter, the Kummer
  sequence `0 → Hom(F, μ_n) → Hom(F, C_K) →ⁿ Hom(F, C_K) → 0` (exact as `F` is `ℤ`-free) gives the
  exact stretch `Ĥ¹(Hom(F, C_K)) → Ĥ²(Y) → Ĥ²(Hom(F, C_K))`, whose second map lands in the
  `n`-torsion. Local Tate–Nakayama duality (`LocalField.tateNakayamaDuality`) identifies
  `Ĥ¹(Hom(F, C_K))` with the Pontryagin dual of the finite group `Ĥ¹(G_K, F)`, and
  `Ĥ²(Hom(F, C_K))` with the Pontryagin dual of `Ĥ⁰(G_K, F)`, whose `n`-torsion is finite because
  `Ĥ⁰(G_K, F) / n` embeds in the finite group `Ĥ⁰(G_K, F / nF)`
  (`ContinuousCohomology.finite_quotient_nsmul_tateProfinite_zero`). No restriction to open
  subgroups is needed.
* `i ≥ 3`: `Ĥⁱ(G_K, A) = 0` (`LocalField.isZero_tateProfinite_of_three_le`, `cd(G_K) ≤ 2`).

The statement is over `Rep ℤ Gal(SeparableClosure K/K)` and CFT_clean's profinite Tate
cohomology `ContinuousCohomology.tateProfinite`, the stack of `SeparableClosure.unitsRep` and
`LocalField.brauerAddEquiv`. The local-field hypothesis is essential too: `H¹(G_ℚ, ℤ/2ℤ)` is
infinite.

This file formalises the Stage 2 node `thm:finite-cohomology-finite` of blueprint chapter
`chap:poitou-tate`, with its degree pieces `thm:tate-profinite-zero-finite`,
`thm:tate-profinite-one-finite` and `thm:tate-profinite-two-finite`, and the two inputs
`thm:finite-module-embeds-hom-mu` and `thm:hom-mu-two-finite` of the degree-2 piece; its negative
degrees are the node `thm:tate-negative-degrees-vanish`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §1 and §2
* J.-P. Serre, *Galois Cohomology*, Chapter II, §5.2

## Tags

Galois cohomology, local field, finite module, finiteness
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

/-! ### Counting lemmas -/

/-- In an exact sequence `X₁ → X₂ → X₃` of `ℤ`-modules with `X₁` and `X₃` finite, the middle term
has at most `#X₁ · #X₃` elements: it is an extension of the image in `X₃` by the image of `X₁`. -/
-- blueprint: thm:tate-profinite-one-finite
theorem CategoryTheory.ShortComplex.Exact.natCard_X₂_le {S : ShortComplex (ModuleCat.{0} ℤ)}
    (hS : S.Exact) [Finite S.X₁] [Finite S.X₃] :
    Nat.card S.X₂ ≤ Nat.card S.X₁ * Nat.card S.X₃ := by
  have hle := (ShortComplex.moduleCat_exact_iff_ker_sub_range S).1 hS
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker S.g.hom),
    Nat.card_congr (LinearMap.quotKerEquivRange S.g.hom).toEquiv]
  have : Finite (LinearMap.range S.f.hom) :=
    Finite.of_surjective _ (LinearMap.surjective_rangeRestrict S.f.hom)
  refine Nat.mul_le_mul ?_ (Nat.card_le_card_of_injective _ Subtype.val_injective)
  refine (Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hle)).trans ?_
  exact Nat.card_le_card_of_surjective _ (LinearMap.surjective_rangeRestrict S.f.hom)

/-- In an exact sequence `X₁ → X₂ → X₃` of `ℤ`-modules with `X₁` finite and the image of
`X₂ → X₃` finite, the middle term is finite: it is an extension of that image by the image of
`X₁`. -/
-- blueprint: thm:hom-mu-two-finite
theorem CategoryTheory.ShortComplex.Exact.finite_X₂_of_finite_range
    {S : ShortComplex (ModuleCat.{0} ℤ)} (hS : S.Exact) [Finite S.X₁]
    (h : Finite (LinearMap.range S.g.hom)) : Finite S.X₂ := by
  have hle := (ShortComplex.moduleCat_exact_iff_ker_sub_range S).1 hS
  have : Finite (LinearMap.range S.f.hom) :=
    Finite.of_surjective _ (LinearMap.surjective_rangeRestrict S.f.hom)
  have : Finite (LinearMap.ker S.g.hom) :=
    Finite.of_injective _ (Submodule.inclusion_injective hle)
  have : Finite (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Finite.of_equiv _ (LinearMap.quotKerEquivRange S.g.hom).toEquiv.symm
  refine (Nat.card_pos_iff.1 ?_).2
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker S.g.hom)]
  exact Nat.mul_pos Nat.card_pos Nat.card_pos

namespace groupCohomology

variable {Q : Type} [Group Q] [Finite Q] (M : Rep ℤ Q) [Finite M]

/-- `H¹(Q, M)` has at most `#M ^ #Q` elements, for `Q` and `M` finite: it is a quotient of the
`1`-cocycles, which are functions `Q → M`. -/
-- blueprint: thm:tate-profinite-one-finite
theorem natCard_H1_le : Nat.card (groupCohomology M 1) ≤ Nat.card M ^ Nat.card Q := by
  have : Finite (cocycles₁ M) := Subtype.finite
  refine (Nat.card_le_card_of_surjective _
    ((ModuleCat.epi_iff_surjective (H1π M)).1 inferInstance)).trans ?_
  refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
  rw [Nat.card_fun]

end groupCohomology

/-- If a commutative group `L` surjects onto the abelianization of a group `S`, and `B` is a finite
abelian group killed by `n`, then there are at most `#B ^ #(L / Lⁿ)` homomorphisms `S → B`: a
homomorphism `S → B` factors through `Sᵃᵇ`, and is determined by its pullback to `L`, which kills
`Lⁿ`, hence by its values on representatives of `L / Lⁿ`. -/
-- blueprint: thm:tate-profinite-one-finite
theorem Group.Abelianization.natCard_addMonoidHom_le {S L B : Type*} [Group S] [CommGroup L]
    [AddCommGroup B] [Finite B] {n : ℕ} (hB : ∀ b : B, n • b = 0)
    [Finite (L ⧸ (powMonoidHom n : L →* L).range)] (r : L →* Group.Abelianization S)
    (hr : Function.Surjective r) :
    Nat.card (Additive S →+ B) ≤ Nat.card B ^ Nat.card (L ⧸ (powMonoidHom n : L →* L).range) := by
  -- `φ ↦ (q ↦ φᵃᵇ (r q.out))`
  let χ : (Additive S →+ B) → L →* Multiplicative B := fun φ =>
    (Group.Abelianization.lift (AddMonoidHom.toMultiplicativeRight φ)).comp r
  let Ψ : (Additive S →+ B) → (L ⧸ (powMonoidHom n : L →* L).range) → B := fun φ q =>
    Multiplicative.toAdd (χ φ q.out)
  have hχ (φ : Additive S →+ B) (x : L) :
      χ φ x = χ φ (QuotientGroup.mk (s := (powMonoidHom n : L →* L).range) x).out := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (powMonoidHom n : L →* L).range x
    obtain ⟨y, hy⟩ := MonoidHom.mem_range.1 h.property
    have : (χ φ y) ^ n = 1 := by
      rw [← ofAdd_toAdd (χ φ y), ← ofAdd_nsmul, hB, ofAdd_zero]
    rw [hh, map_mul, ← hy, powMonoidHom_apply, map_pow, this, mul_one]
  have hinj : Function.Injective Ψ := fun φ₁ φ₂ h => by
    have h1 : χ φ₁ = χ φ₂ := MonoidHom.ext fun x => by
      rw [hχ φ₁ x, hχ φ₂ x]
      exact Multiplicative.toAdd.apply_eq_iff_eq.1 (congrFun h _)
    exact AddMonoidHom.toMultiplicativeRight.apply_eq_iff_eq.1
      (Group.Abelianization.lift.apply_eq_iff_eq.1 ((MonoidHom.cancel_right hr).1 h1))
  rw [← Nat.card_fun]
  exact Nat.card_le_card_of_injective Ψ hinj

/-- A finite abelian group `M` killed by an integer `n` that is nonzero in a field `K` has order
nonzero in `K`: a prime dividing `#M` is the order of an element of `M` (Cauchy), hence divides
`n`. -/
-- blueprint: thm:tate-profinite-two-finite
theorem natCast_natCard_ne_zero_of_nsmul_eq_zero (K : Type*) [Field K] {M : Type*}
    [AddCommGroup M] [Finite M] {n : ℕ} (hn : (n : K) ≠ 0) (hM : ∀ m : M, n • m = 0) :
    (Nat.card M : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K (ringChar K)] at h
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    obtain ⟨m, hm⟩ := exists_prime_addOrderOf_dvd_card' (ringChar K) h
    apply hn
    rw [CharP.cast_eq_zero_iff K (ringChar K), ← hm]
    exact addOrderOf_dvd_of_nsmul_eq_zero (hM m)
  · rw [hp, zero_dvd_iff] at h
    exact Nat.card_pos.ne' h

namespace PontryaginDual

/-- **The `n`-torsion of a Pontryagin dual is finite** when `X / nX` is finite, `n ≠ 0`: a
character killed by `n` kills `nX`, so it is determined by its values on representatives of
`X / nX`, which are `n`-th roots of unity. The topology of `X` plays no role. -/
-- blueprint: thm:hom-mu-two-finite
theorem finite_nsmul_eq_zero {X : Type*} [AddCommGroup X] [TopologicalSpace X] {n : ℕ}
    (hn : n ≠ 0) [Finite (X ⧸ (nsmulAddMonoidHom n : X →+ X).range)] :
    Finite {χ : Additive (PontryaginDual (Multiplicative X)) // n • χ = 0} := by
  -- the values of an `n`-torsion character are `n`-th roots of unity
  have hval (χ : {χ : Additive (PontryaginDual (Multiplicative X)) // n • χ = 0})
      (x : Multiplicative X) : Additive.toMul χ.val x ^ n = 1 := by
    have h1 : (Additive.toMul χ.val) ^ n = 1 := by
      rw [← toMul_nsmul, χ.property, toMul_zero]
    calc Additive.toMul χ.val x ^ n = (Additive.toMul χ.val ^ n) x :=
          (pow_apply (M := ℕ) (F := Multiplicative X →ₜ* Circle) (Additive.toMul χ.val) n x).symm
      _ = 1 := by rw [h1, one_apply]
  -- `χ ↦ (q ↦ χ(q.out))`
  let Ψ : {χ : Additive (PontryaginDual (Multiplicative X)) // n • χ = 0} →
      (X ⧸ (nsmulAddMonoidHom n : X →+ X).range) → Polynomial.nthRootsFinset n (1 : ℂ) :=
    fun χ q => ⟨(Additive.toMul χ.val (Multiplicative.ofAdd q.out) : ℂ),
      (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) 1).2 (by
        rw [← Circle.coe_pow, hval, Circle.coe_one])⟩
  refine Finite.of_injective Ψ fun χ₁ χ₂ h => Subtype.ext (Additive.toMul.injective ?_)
  refine ext fun x => ?_
  -- `x = (x mod n).out + n • z`
  obtain ⟨y, hz⟩ := QuotientAddGroup.mk_out_eq_add
    (nsmulAddMonoidHom n : X →+ X).range (Multiplicative.toAdd x)
  obtain ⟨z, hy⟩ := y.property
  have key (χ : {χ : Additive (PontryaginDual (Multiplicative X)) // n • χ = 0}) :
      Additive.toMul χ.val (Multiplicative.ofAdd
        (QuotientAddGroup.mk (s := (nsmulAddMonoidHom n : X →+ X).range)
          (Multiplicative.toAdd x)).out) = Additive.toMul χ.val x := by
    rw [hz, ← hy, ofAdd_add, _root_.map_mul, nsmulAddMonoidHom_apply, ofAdd_nsmul,
      _root_.map_pow, hval, mul_one, ofAdd_toAdd]
  have h' := congrArg Subtype.val (congrFun h (QuotientAddGroup.mk (Multiplicative.toAdd x)))
  rw [← key, ← key]
  exact Circle.coe_injective h'

/-- **The Pontryagin dual of a finite group is finite**, whatever the topology: every character
is killed by `#X`, and the quotient of `X` by its `#X`-multiples is finite
(`PontryaginDual.finite_nsmul_eq_zero`). -/
-- blueprint: thm:hom-mu-two-finite
theorem finite_of_finite {X : Type*} [AddCommGroup X] [TopologicalSpace X] [Finite X] :
    Finite (Additive (PontryaginDual (Multiplicative X))) := by
  have := finite_nsmul_eq_zero (X := X) (n := Nat.card X) Nat.card_pos.ne'
  refine Finite.of_injective (fun χ => (⟨χ, ?_⟩ :
    {χ : Additive (PontryaginDual (Multiplicative X)) // Nat.card X • χ = 0})) fun _ _ h =>
    congrArg Subtype.val h
  apply Additive.toMul.injective
  refine ext fun x => ?_
  rw [toMul_nsmul, toMul_zero, one_apply]
  refine (pow_apply (M := ℕ) (F := Multiplicative X →ₜ* Circle) (Additive.toMul χ) (Nat.card X)
    x).trans ?_
  rw [← _root_.map_pow, ← ofAdd_toAdd x, ← ofAdd_nsmul, card_nsmul_eq_zero', ofAdd_zero]
  exact _root_.map_one _

end PontryaginDual

namespace ModuleCat

/-- A cofiltered limit of finite `ℤ`-modules of uniformly bounded cardinality is finite: `N + 1`
distinct elements of the limit are separated by finitely many projections, hence by the projection
to a common object below them. -/
-- blueprint: thm:tate-profinite-zero-finite
theorem finite_limit_of_forall_natCard_le {J : Type} [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ ModuleCat.{0} ℤ) (N : ℕ) (hF : ∀ j, Finite (F.obj j))
    (hN : ∀ j, Nat.card (F.obj j) ≤ N) : Finite ↥(limit F) := by
  classical
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq ↥(limit F) (N + 1)
  have : Nonempty J := IsCofiltered.nonempty
  -- two distinct elements of the limit are separated by some projection
  have hsep (p : ↥(limit F) × ↥(limit F)) (hp : p.1 ≠ p.2) :
      ∃ j, limit.π F j p.1 ≠ limit.π F j p.2 := by
    by_contra! h
    exact hp (Concrete.limit_ext F _ _ h)
  choose! sep hsep using hsep
  set O : Finset J := S.offDiag.image sep
  set W := IsCofiltered.inf O ∅
  -- by pigeonhole, two distinct elements of `S` have the same projection to `W`
  have : Finite (F.obj W) := hF W
  let := Fintype.ofFinite (F.obj W)
  have hlt : Fintype.card (F.obj W) < Fintype.card S := by
    rw [Fintype.card_eq_nat_card, Fintype.card_coe, hS]
    exact Nat.lt_succ_of_le (hN W)
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : S => limit.π F W x) hlt
  have hne' : (x : ↥(limit F)) ≠ y := fun h => hne (Subtype.ext h)
  have hmem : sep (x, y) ∈ O :=
    Finset.mem_image_of_mem _ (Finset.mem_offDiag.2 ⟨x.property, y.property, hne'⟩)
  apply hsep (x, y) hne'
  rw [← limit.w F (IsCofiltered.infTo O ∅ hmem)]
  simp only [ConcreteCategory.comp_apply]
  exact congrArg _ hxy

/-- A filtered colimit of `ℤ`-modules which, above some object `j₀`, are finite of uniformly
bounded cardinality is finite: `N + 1` distinct elements of the colimit are represented on a
common object above `j₀`, where the representatives are distinct. -/
-- blueprint: thm:tate-profinite-one-finite
theorem finite_colimit_of_forall_natCard_le {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ ModuleCat.{0} ℤ) (j₀ : J) (N : ℕ) (hF : ∀ j, (j₀ ⟶ j) → Finite (F.obj j))
    (hN : ∀ j, (j₀ ⟶ j) → Nat.card (F.obj j) ≤ N) : Finite ↥(colimit F) := by
  classical
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq ↥(colimit F) (N + 1)
  have hrep (x : ↥(colimit F)) : ∃ j y, colimit.ι F j y = x := Concrete.colimit_exists_rep F x
  choose j y hy using hrep
  set O : Finset J := insert j₀ (S.image j)
  set W := IsFiltered.sup O ∅
  have hW : j₀ ⟶ W := IsFiltered.toSup O ∅ (Finset.mem_insert_self _ _)
  have hmem (x : ↥(colimit F)) (hx : x ∈ S) : j x ∈ O :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem j hx)
  -- the representatives, moved to `W`
  let z : S → F.obj W := fun x => F.map (IsFiltered.toSup O ∅ (hmem x x.property)) (y x)
  have hz (x : S) : colimit.ι F W (z x) = x := by
    simp only [z]
    rw [← ConcreteCategory.comp_apply, colimit.w]
    exact hy x
  -- by pigeonhole, two distinct elements of `S` would have the same representative on `W`
  have : Finite (F.obj W) := hF W hW
  let := Fintype.ofFinite (F.obj W)
  have hlt : Fintype.card (F.obj W) < Fintype.card S := by
    rw [Fintype.card_eq_nat_card, Fintype.card_coe, hS]
    exact Nat.lt_succ_of_le (hN W hW)
  obtain ⟨x, x', hne, hxx'⟩ := Fintype.exists_ne_map_eq_of_card_lt z hlt
  exact hne (Subtype.ext ((hz x).symm.trans ((congrArg (colimit.ι F W) hxx').trans (hz x'))))

end ModuleCat

namespace ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-! ### Degree zero -/

/-- The finite layer `Ĥ⁰(G/V, A^V) = (A^V)^{G/V} / N_{G/V}(A^V)` of a finite `A` has at most `#A`
elements. -/
-- blueprint: thm:tate-profinite-zero-finite
theorem natCard_tateCohomology_zero_quotientToInvariants_le (A : Rep ℤ G) [Finite A]
    (V : OpenNormalSubgroup G) :
    Nat.card ((tateCohomologyFunctor 0).obj (A.quotientToInvariants (V : Subgroup G))) ≤
      Nat.card A := by
  refine (Nat.card_le_card_of_surjective _
    (tateZeroπ_surjective (A.quotientToInvariants (V : Subgroup G)))).trans ?_
  refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- **`Ĥ⁰(G, A)` is finite** for a profinite group `G` and a finite `G`-module `A`: it is the limit
of the finite layers `Ĥ⁰(G/V, A^V)` along deflation, each of cardinality at most `#A`. -/
-- blueprint: thm:tate-profinite-zero-finite
theorem finite_tateProfinite_zero (A : Rep ℤ G) [Finite A] :
    Finite (tateProfinite A 0) := by
  rw [tateProfinite_of_nonpos A 0 le_rfl]
  exact ModuleCat.finite_limit_of_forall_natCard_le _ (Nat.card A)
    (fun U => finite_tateProfiniteLayer A U 0)
    (fun U => natCard_tateCohomology_zero_quotientToInvariants_le A U)

/-! ### Torsion and reduction modulo `n` -/

omit [CompactSpace G] in
/-- The image of a discrete `G`-module under a surjective morphism is discrete: the stabiliser of
`f a` contains the left translates of the open stabiliser of `a` by its own elements
(`ContinuousCohomology.isDiscrete_quotient` is the case of a quotient map). -/
-- blueprint: thm:hom-mu-two-finite
theorem isDiscrete_of_surjective {A B : Rep ℤ G} (f : A ⟶ B) (hf : Function.Surjective f.hom)
    (hA : IsDiscrete A) : IsDiscrete B := by
  intro b
  obtain ⟨a, rfl⟩ := hf b
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hsub : (fun g => s * g) '' {h : G | A.ρ h a = a} ⊆
      {g : G | B.ρ g (f.hom a) = f.hom a} := by
    rintro _ ⟨h, hh, rfl⟩
    simp only [Set.mem_ofPred_eq] at hh hs ⊢
    rw [map_mul, mul_apply_eq_comp, ← Rep.hom_comm_apply, hh, hs]
  refine Filter.mem_of_superset ?_ hsub
  refine IsOpen.mem_nhds ?_ ⟨1, by simp, by simp⟩
  exact (Homeomorph.mulLeft s).isOpen_image.2 (hA a)

/-- If `n` kills the `G`-module `A`, it kills every profinite Tate cohomology group `Ĥⁱ(G, A)`:
the map induced by `n • 𝟙 = 0` is both `n • 𝟙` and `0`. -/
-- blueprint: thm:hom-mu-two-finite
theorem nsmul_tateProfinite_eq_zero {A : Rep ℤ G} {n : ℕ} (hA : ∀ a : A, n • a = 0) (i : ℤ)
    (x : tateProfinite A i) : n • x = 0 := by
  have h : n • 𝟙 A = 0 := by
    ext a
    exact hA a
  have := TateCohomology.tateProfiniteMap_nsmul A n i
  rw [h, tateProfiniteMap_zero_all] at this
  exact (congrArg (fun φ => φ.hom x) this).symm

variable [TotallyDisconnectedSpace G]

/-- **`Ĥ⁰(G, F) / n` is finite** for a profinite group `G`, a finitely generated `ℤ`-free discrete
`G`-module `F` and `n ≠ 0`: in the long exact sequence of `0 → F →ⁿ F → F / nF → 0`, middle
exactness in degree `0` (`ContinuousCohomology.tateProfiniteLES_exact₂`) embeds `Ĥ⁰(G, F) / n`
in `Ĥ⁰(G, F / nF)`, which is finite (`ContinuousCohomology.finite_tateProfinite_zero`), as
`F / nF` is. -/
-- blueprint: thm:hom-mu-two-finite
theorem finite_quotient_nsmul_tateProfinite_zero (F : Rep ℤ G) [Module.Finite ℤ F]
    [Module.Free ℤ F] (hF : IsDiscrete F) {n : ℕ} (hn : n ≠ 0) :
    Finite (tateProfinite F 0 ⧸ (nsmulAddMonoidHom n : tateProfinite F 0 →+ _).range) := by
  have hS := groupCohomology.mulByPShortComplex_shortExact F n hn
  have hπ : Function.Surjective (groupCohomology.mulByPShortComplex F n).g.hom :=
    (Rep.epi_iff_surjective _).1 hS.epi_g
  have : Module.Finite ℤ (groupCohomology.mulByPShortComplex F n).X₁ := ‹Module.Finite ℤ F›
  have : Module.Finite ℤ (groupCohomology.mulByPShortComplex F n).X₂ := ‹Module.Finite ℤ F›
  have : Module.Finite ℤ (groupCohomology.mulByPShortComplex F n).X₃ :=
    Module.Finite.of_surjective _ hπ
  have : Finite (groupCohomology.mulByPShortComplex F n).X₃ :=
    Module.finite_of_fg_torsion _ fun x =>
      ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩,
        groupCohomology.smul_modP_eq_zero F n x⟩
  have hex := tateProfiniteLES_exact₂ _ hS hF hF (isDiscrete_of_surjective _ hπ hF) 0 le_rfl
  have := finite_tateProfinite_zero (groupCohomology.mulByPShortComplex F n).X₃
  -- the first map of the sequence induces `n • 𝟙` on `Ĥ⁰(G, F)`
  have hf : (groupCohomology.mulByPShortComplex F n).f = n • 𝟙 F := by
    ext x
    exact (groupCohomology.mulByP_hom_apply F n x).trans (Nat.cast_smul_eq_nsmul ℤ n x)
  have hmap : tateProfiniteMap _ _ (groupCohomology.mulByPShortComplex F n).f 0 =
      n • 𝟙 (tateProfinite F 0) := by
    rw [hf]
    exact TateCohomology.tateProfiniteMap_nsmul F n 0
  -- `n • Ĥ⁰(G, F)` is the kernel of `q : Ĥ⁰(G, F) → Ĥ⁰(G, F / nF)`
  let q : tateProfinite F 0 →+ tateProfinite (groupCohomology.mulByPShortComplex F n).X₃ 0 :=
    (tateProfiniteMap _ _ (groupCohomology.mulByPShortComplex F n).g 0).hom.toAddMonoidHom
  have hker (x : tateProfinite F 0) (hx : q x = 0) :
      x ∈ (nsmulAddMonoidHom n : tateProfinite F 0 →+ _).range := by
    have hex' : ∃ z, (tateProfiniteMap _ _ (groupCohomology.mulByPShortComplex F n).f 0).hom z =
        x := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1 hex hx
    obtain ⟨z, hz⟩ := hex'
    refine ⟨z, ?_⟩
    rw [← hz, hmap]
    rfl
  have hcomp : tateProfiniteMap _ _ (groupCohomology.mulByPShortComplex F n).f 0 ≫
      tateProfiniteMap _ _ (groupCohomology.mulByPShortComplex F n).g 0 = 0 := by
    rw [← tateProfiniteMap_comp, (groupCohomology.mulByPShortComplex F n).zero,
      tateProfiniteMap_zero_all]
  refine Finite.of_injective (QuotientAddGroup.lift _ q ?_) ?_
  · rintro _ ⟨z, rfl⟩
    have h := congrArg (fun φ => φ.hom z) hcomp
    simp only [hmap] at h
    exact h
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using QuotientAddGroup.induction_on with | H y => ?_
    rw [QuotientAddGroup.lift_mk] at hx
    exact (QuotientAddGroup.eq_zero_iff y).2 (hker y hx)

end ContinuousCohomology

namespace TateCohomology

open MonoidalCategory

/-- The adjoint `A ⟶ Hom(F, C)` of a morphism `π : F ⟶ Hom(A, C)`, obtained by uncurrying `π`,
braiding and currying back, sends `a` to `f ↦ π(f)(a)`. -/
-- blueprint: thm:finite-module-embeds-hom-mu
theorem homRepApply_curry_braiding_uncurry {G : Type} [Group G] {A F C : Rep.{0} ℤ G}
    (π : F ⟶ homRep A C) (a : A) (f : F) :
    homRepApply F C ((MonoidalClosed.curry ((β_ F A).hom ≫ MonoidalClosed.uncurry π)).hom a) f =
      homRepApply A C (π.hom f) a :=
  rfl

end TateCohomology

namespace SeparableClosure

open ContinuousCohomology TateCohomology

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-! ### Embedding a finite module in `Hom(F, μ_n)` -/

/-- An element of `C_K = (Kˢᵉᵖ)ˣ` killed by `n` lies in `μ_n`, for `n` nonzero in `K`: middle
exactness of the Kummer sequence `0 → μ_n → C_K →ⁿ C_K → 0`. -/
-- blueprint: thm:finite-module-embeds-hom-mu
theorem exists_rootsOfUnityRepIncl_hom_eq (n : ℕ) [NeZero (n : K)] {x : unitsRep K}
    (hx : n • x = 0) : ∃ ζ : rootsOfUnityRep K n, (rootsOfUnityRepIncl K n).hom ζ = x := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((kummerSequence_shortExact K n).exact.map (forget₂ (Rep ℤ G_K) (ModuleCat ℤ)))
  exact (hex x).1 (by rw [← hx]; exact nPowMap_hom_apply K n x)

/-- `μ_n` is killed by `n`. -/
-- blueprint: thm:finite-module-embeds-hom-mu
theorem nsmul_rootsOfUnityRep_eq_zero (n : ℕ) (ζ : rootsOfUnityRep K n) : n • ζ = 0 :=
  rootsOfUnityRepIncl_hom_injective K n (by
    rw [map_nsmul, nsmul_rootsOfUnityRepIncl_hom_apply, map_zero])

/-- `μ_n` is finite for `n ≠ 0`: it embeds in the group `rootsOfUnity n Kˢᵉᵖ` of `n`-th roots of
unity of the field `Kˢᵉᵖ`. -/
-- blueprint: thm:finite-module-embeds-hom-mu
theorem finite_rootsOfUnityRep (n : ℕ) [NeZero n] : Finite (rootsOfUnityRep K n) := by
  refine Finite.of_injective (fun ζ => (⟨@Additive.toMul (SeparableClosure K)ˣ
      ((rootsOfUnityRepIncl K n).hom ζ),
      (mem_rootsOfUnity n _).2 ((toMul_nsmul _ _).symm.trans
        ((congrArg (@Additive.toMul (SeparableClosure K)ˣ)
          (nsmul_rootsOfUnityRepIncl_hom_apply K n ζ)).trans toMul_zero))⟩ :
      rootsOfUnity n (SeparableClosure K))) fun ζ₁ ζ₂ h => ?_
  exact rootsOfUnityRepIncl_hom_injective K n (Additive.toMul.injective (congrArg Subtype.val h))

/-- **Characters into `μ_n` separate points**: for a finite abelian group `M` killed by `n`, with
`n` nonzero in `K`, and `a ≠ 0` in `M`, some `ℤ`-linear map `χ : M → μ_n` has `χ a ≠ 0`. The
field `Kˢᵉᵖ` has enough roots of unity of order the exponent of `M`
(`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`), and a homomorphism `M → C_K` lands in
the `n`-torsion of `C_K`, which is `μ_n`. -/
-- blueprint: thm:finite-module-embeds-hom-mu
theorem exists_linearMap_rootsOfUnityRep_apply_ne_zero {M : Type} [AddCommGroup M] [Module ℤ M]
    [Finite M] {n : ℕ} [NeZero (n : K)] (hM : ∀ m : M, n • m = 0) {a : M} (ha : a ≠ 0) :
    ∃ χ : M →ₗ[ℤ] rootsOfUnityRep K n, χ a ≠ 0 := by
  have : NeZero n := NeZero.of_neZero_natCast K
  have : HasEnoughRootsOfUnity (SeparableClosure K) (Monoid.exponent (Multiplicative M)) :=
    HasEnoughRootsOfUnity.of_dvd (SeparableClosure K) (Monoid.exponent_dvd_of_forall_pow_eq_one
      fun m => by rw [← ofAdd_toAdd m, ← ofAdd_nsmul, hM, ofAdd_zero])
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative M)
    (SeparableClosure K) (a := Multiplicative.ofAdd a) (by rwa [ne_eq, ofAdd_eq_one])
  -- `ψ = φ` read in `C_K` is killed by `n`, so it takes values in `μ_n`
  let ψ : M →+ unitsRep K :=
    { toFun := fun m => MonoidHom.toAdditiveRight φ m
      map_zero' := map_zero (MonoidHom.toAdditiveRight φ)
      map_add' := map_add (MonoidHom.toAdditiveRight φ) }
  have hψ (m : M) : ∃ ζ : rootsOfUnityRep K n, (rootsOfUnityRepIncl K n).hom ζ = ψ m :=
    exists_rootsOfUnityRepIncl_hom_eq K n (by rw [← map_nsmul, hM, map_zero])
  choose χ hχ using hψ
  have hinj := rootsOfUnityRepIncl_hom_injective K n
  refine ⟨{ toFun := χ, map_add' := fun x y => hinj ?_, map_smul' := fun c x => hinj ?_ }, ?_⟩
  · rw [map_add, hχ, hχ, hχ, map_add]
  · have h := map_intCast_smul ψ ℤ ℤ c x
    rw [Int.cast_id] at h
    rw [RingHom.id_apply, hχ, h, ← hχ x]
    exact (LinearMap.map_smul (rootsOfUnityRepIncl K n).hom.toLinearMap c (χ x)).symm
  · intro h
    apply hφ
    have h1 : ψ a = 0 := by
      rw [← hχ]
      exact (congrArg _ h).trans (map_zero _)
    exact ofMul_eq_zero.1 h1

/-- `Hom(F, μ_n)` is finite for `F` finitely generated and `ℤ`-free and `n ≠ 0`: a homomorphism
is determined by its values on a basis. -/
-- blueprint: thm:hom-mu-two-finite
theorem finite_homRep_rootsOfUnityRep (F : Rep ℤ G_K) [Module.Finite ℤ F] [Module.Free ℤ F]
    (n : ℕ) [NeZero n] : Finite (homRep F (rootsOfUnityRep K n)) := by
  have := finite_rootsOfUnityRep K n
  let b := Module.Free.chooseBasis ℤ F
  exact Finite.of_injective (fun f i => homRepApply F (rootsOfUnityRep K n) f (b i))
    fun f g h => homRep_ext F _ fun x => by
      have := b.ext (f₁ := (f : homRepLM F (rootsOfUnityRep K n))) (f₂ := g) (congrFun h)
      exact congrArg (fun φ : homRepLM F (rootsOfUnityRep K n) => φ x) this

/-- `Hom(F, μ_n)` is killed by `n`, as `μ_n` is. -/
-- blueprint: thm:hom-mu-two-finite
theorem nsmul_homRep_rootsOfUnityRep_eq_zero (F : Rep ℤ G_K) (n : ℕ)
    (y : homRep F (rootsOfUnityRep K n)) : n • y = 0 := by
  refine homRep_ext F _ fun x => ?_
  have hsmul (m : ℕ) : homRepApply F _ (m • y) x = m • homRepApply F _ y x := by
    induction m with
    | zero => rw [zero_smul, zero_smul, homRepApply_zero]
    | succ m ih => rw [succ_nsmul, succ_nsmul, homRepApply_add, ih]
  rw [hsmul, nsmul_rootsOfUnityRep_eq_zero, homRepApply_zero]

/-- **A finite module embeds in `Hom(F, μ_n)`**: for a finite discrete `G_K`-module `A` whose
order `n = #A` is nonzero in `K`, there are a finitely generated `ℤ`-free discrete `G_K`-module `F`
and a monomorphism `A ⟶ Hom(F, μ_n)`. Take a free presentation `π : F ↠ A'` of the finite discrete
module `A' = Hom(A, μ_n)` (`TateCohomology.exists_profiniteFreePresentation`) and the adjoint
`a ↦ (f ↦ π(f)(a))` of `π`; it is injective because the characters `A → μ_n` separate points
(`SeparableClosure.exists_linearMap_rootsOfUnityRep_apply_ne_zero`). -/
-- blueprint: thm:finite-module-embeds-hom-mu
theorem exists_mono_homRep_rootsOfUnityRep (A : Rep.{0} ℤ G_K) [Finite A]
    [NeZero (Nat.card A : K)] (hA : IsDiscrete A) :
    ∃ (F : Rep.{0} ℤ G_K) (_ : Module.Finite ℤ F) (_ : Module.Free ℤ F), IsDiscrete F ∧
      ∃ ι : A ⟶ homRep F (rootsOfUnityRep K (Nat.card A)), Mono ι := by
  have : NeZero (Nat.card A) := NeZero.of_neZero_natCast K
  have := finite_rootsOfUnityRep K (Nat.card A)
  -- `A' = Hom(A, μ_n)` is finite and discrete
  have : Finite (homRep A (rootsOfUnityRep K (Nat.card A))) :=
    Finite.of_injective (fun f => homRepApply A _ f) fun f g h => homRep_ext A _ (congrFun h)
  have : Module.Finite ℤ A := Module.Finite.of_finite
  have hA' : IsDiscrete (homRep A (rootsOfUnityRep K (Nat.card A))) :=
    ClassFieldTheory.isDiscrete_ihom hA (isDiscrete_rootsOfUnityRep K (Nat.card A))
  have : Module.Finite ℤ (homRep A (rootsOfUnityRep K (Nat.card A))) := Module.Finite.of_finite
  -- a free presentation `π : F ↠ A'`
  obtain ⟨P⟩ := exists_profiniteFreePresentation _ hA'
  let π : P.sa.X₂ ⟶ homRep A (rootsOfUnityRep K (Nat.card A)) := P.sa.g ≫ eqToHom P.hX₃
  have hπ : Function.Surjective π.hom := by
    have : Epi P.sa.g := P.hse.epi_g
    exact (Rep.epi_iff_surjective π).1 inferInstance
  refine ⟨P.sa.X₂, P.finF, P.freeF, P.hFd, ?_⟩
  -- `ι a = (f ↦ π(f)(a))`, the adjoint of `π`
  let ι : A ⟶ homRep P.sa.X₂ (rootsOfUnityRep K (Nat.card A)) :=
    MonoidalClosed.curry ((β_ P.sa.X₂ A).hom ≫ MonoidalClosed.uncurry π)
  refine ⟨ι, (Rep.mono_iff_injective ι).2 ((injective_iff_map_eq_zero _).2 fun a ha => ?_)⟩
  by_contra ha0
  obtain ⟨χ, hχ⟩ := exists_linearMap_rootsOfUnityRep_apply_ne_zero K (M := A)
    (n := Nat.card A) (fun _ => card_nsmul_eq_zero') ha0
  obtain ⟨f, hf⟩ := hπ χ
  apply hχ
  have h : homRepApply _ _ (ι.hom a) f = homRepApply A _ (π.hom f) a :=
    homRepApply_curry_braiding_uncurry π a f
  rw [ha, homRepApply_zero, hf] at h
  simp only [homRepApply] at h
  exact h.symm

end SeparableClosure

namespace LocalField

open IntermediateField SeparableClosure

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- For open normal subgroups `V ≤ U` of `G_K`, the multiplicative group of the fixed field `F_U`
surjects onto the abelianization of the layer `U/V ⊆ G_K/V`: local reciprocity for the finite
Galois extension `F_V / F_U` gives `F_Uˣ / N(F_Vˣ) ≃* Gal(F_V/F_U)ᵃᵇ`
(`LocalField.normResidueMulEquiv`), and `Gal(F_V/F_U) ≃* U/V`
(`SeparableClosure.layerMulEquiv`). -/
-- blueprint: thm:tate-profinite-one-finite
theorem exists_surjective_units_fixedField {V U : OpenNormalSubgroup G_K}
    (hVU : (V : Subgroup G_K) ≤ U) :
    ∃ r : (fixedField (U : Subgroup G_K))ˣ →*
        Group.Abelianization (TateCohomology.quotOfQuot (V : Subgroup G_K) (U : Subgroup G_K)),
      Function.Surjective r := by
  have := finiteDimensional_fixedField K U.toOpenSubgroup
  let := valuativeRelOfFinite K (fixedField (U : Subgroup G_K))
  let := ValuativeRel.topologicalSpace (fixedField (U : Subgroup G_K))
  have := isNonarchimedeanLocalField_of_finite K (fixedField (U : Subgroup G_K))
  let := fixedFieldAlgebra K hVU
  have : ((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal :=
    V.isNormal'.subgroupOf (U : Subgroup G_K)
  obtain ⟨_, _⟩ := isGalois_fixedField_of_normal K U.toOpenSubgroup V.toOpenSubgroup hVU
  -- `U/V ≃* quotOfQuot V U`, the image of `U` in `G_K/V`
  let f : (U : Subgroup G_K) →* G_K ⧸ (V : Subgroup G_K) :=
    (QuotientGroup.mk' (V : Subgroup G_K)).comp (U : Subgroup G_K).subtype
  have hker : (V : Subgroup G_K).subgroupOf (U : Subgroup G_K) = f.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hrange : f.range = TateCohomology.quotOfQuot (V : Subgroup G_K) (U : Subgroup G_K) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  let e := (layerMulEquiv K U.toOpenSubgroup V.toOpenSubgroup hVU).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hrange)))
  refine ⟨e.abelianizationCongr.toMonoidHom.comp
    ((normResidueMulEquiv (fixedField (U : Subgroup G_K))
      (fixedField (V : Subgroup G_K))).toMonoidHom.comp (QuotientGroup.mk' _)), ?_⟩
  rw [MonoidHom.coe_comp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom]
  exact e.abelianizationCongr.surjective.comp
    ((normResidueMulEquiv (fixedField (U : Subgroup G_K))
      (fixedField (V : Subgroup G_K))).surjective.comp (QuotientGroup.mk'_surjective _))

/-- **Uniform bound on the finite layers of `H¹`**: for `A` finite with `#A` nonzero in `K`, `U₀`
open normal acting trivially on `A` and `V ≤ U₀` open normal, `#H¹(G_K/V, A^V)` is at most
`#A ^ [G_K : U₀] · #A ^ #(F_{U₀}ˣ / F_{U₀}ˣ^{#A})`, independently of `V`. By inflation-restriction
`#H¹(G_K/V, A^V) ≤ #H¹((G_K/V)/(U₀/V), A^{U₀}) · #H¹(U₀/V, A^V)`; the first factor is bounded
by counting cocycles, and the second is `#Hom(U₀/V, A^V)`, bounded through the surjection
`F_{U₀}ˣ → (U₀/V)ᵃᵇ` of local reciprocity (`LocalField.exists_surjective_units_fixedField`)
and the finiteness of `F_{U₀}ˣ / F_{U₀}ˣ^{#A}` (`LocalField.finiteIndex_range_powMonoidHom`). -/
-- blueprint: thm:tate-profinite-one-finite
theorem natCard_groupCohomology_one_quotientToInvariants_le (A : Rep ℤ G_K) [Finite A]
    [NeZero (Nat.card A : K)] {U₀ : OpenNormalSubgroup G_K}
    (hU₀ : ∀ u ∈ (U₀ : Subgroup G_K), ∀ a : A, A.ρ u a = a)
    {V : OpenNormalSubgroup G_K} (hV : (V : Subgroup G_K) ≤ U₀) :
    Nat.card (groupCohomology (A.quotientToInvariants (V : Subgroup G_K)) 1) ≤
      Nat.card A ^ Nat.card (G_K ⧸ (U₀ : Subgroup G_K)) *
        Nat.card A ^ Nat.card ((fixedField (U₀ : Subgroup G_K))ˣ ⧸
          (powMonoidHom (Nat.card A) : (fixedField (U₀ : Subgroup G_K))ˣ →* _).range) := by
  set B := A.quotientToInvariants (V : Subgroup G_K)
  set S := TateCohomology.quotOfQuot (V : Subgroup G_K) (U₀ : Subgroup G_K)
  have : S.Normal := U₀.isNormal'.map _ (QuotientGroup.mk'_surjective _)
  -- `S = U₀/V` acts trivially on `B = A^V`, as `U₀` acts trivially on `A`
  have : (Rep.res S.subtype B).IsTrivial :=
    ContinuousCohomology.isTrivial_res_fixedRep_quotOfQuot A ⟨fun u => LinearMap.ext fun a => by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, LinearMap.id_apply]
      exact hU₀ u u.property a⟩
  have : Finite (groupCohomology.H1InfRes B S).X₁ := TateCohomology.finite_groupCohomology _ 1
  have : Finite (groupCohomology.H1InfRes B S).X₃ := TateCohomology.finite_groupCohomology _ 1
  refine (groupCohomology.H1InfRes_exact B S).natCard_X₂_le.trans (Nat.mul_le_mul ?_ ?_)
  · -- the inflation term `H¹((G_K/V)/S, B^S)`, `(G_K/V)/S ≃* G_K/U₀`
    refine (groupCohomology.natCard_H1_le (B.quotientToInvariants S)).trans ?_
    rw [Nat.card_congr (QuotientGroup.quotientQuotientEquivQuotient _ _ hV).toEquiv]
    refine Nat.pow_le_pow_left ?_ _
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  · -- the restriction term `H¹(S, B) = Hom(S, B)`
    refine (Nat.card_congr (groupCohomology.H1IsoOfIsTrivial
      (Rep.res S.subtype B)).toLinearEquiv.toEquiv).le.trans ?_
    -- `F_{U₀}` is a local field in which `#A` is nonzero, so `F_{U₀}ˣ / F_{U₀}ˣ^{#A}` is finite
    have := finiteDimensional_fixedField K U₀.toOpenSubgroup
    let := valuativeRelOfFinite K (fixedField (U₀ : Subgroup G_K))
    let := ValuativeRel.topologicalSpace (fixedField (U₀ : Subgroup G_K))
    have := isNonarchimedeanLocalField_of_finite K (fixedField (U₀ : Subgroup G_K))
    have hn : ((Nat.card A : ℕ) : fixedField (U₀ : Subgroup G_K)) ≠ 0 := by
      rw [← map_natCast (algebraMap K (fixedField (U₀ : Subgroup G_K)))]
      exact (map_ne_zero _).2 (NeZero.ne _)
    have := finiteIndex_range_powMonoidHom (fixedField (U₀ : Subgroup G_K)) _ hn
    obtain ⟨r, hr⟩ := exists_surjective_units_fixedField K hV
    refine (Group.Abelianization.natCard_addMonoidHom_le (n := Nat.card A) (fun b => ?_) r
      hr).trans ?_
    · exact Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact card_nsmul_eq_zero')
    · refine Nat.pow_le_pow_left ?_ _
      exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- **`Ĥ¹(G_K, A)` is finite**, for `K` a nonarchimedean local field and `A` a finite discrete
`G_K`-module with `#A` nonzero in `K`: it is the filtered colimit of the finite layers
`H¹(G_K/V, A^V)`, which below an open normal subgroup acting trivially on `A` have uniformly bounded
cardinality (`LocalField.natCard_groupCohomology_one_quotientToInvariants_le`). -/
-- blueprint: thm:tate-profinite-one-finite
theorem finite_tateProfinite_one (A : Rep ℤ G_K) [Finite A] [NeZero (Nat.card A : K)]
    (hA : ContinuousCohomology.IsDiscrete A) :
    Finite (ContinuousCohomology.tateProfinite A 1) := by
  obtain ⟨U₀, hU₀⟩ := ContinuousCohomology.exists_openNormal_fixed A hA
  rw [ContinuousCohomology.tateProfinite_of_pos A 1 (by decide)]
  refine ModuleCat.finite_colimit_of_forall_natCard_le _ (.op U₀) _ (fun V _ => ?_)
    (fun V hV => natCard_groupCohomology_one_quotientToInvariants_le K A
      (fun u hu a => hU₀ a ⟨u, hu⟩) (leOfHom hV.unop))
  have : Finite (A.quotientToInvariants (V.unop : Subgroup G_K)) :=
    Finite.of_injective _ Subtype.val_injective
  exact TateCohomology.finite_groupCohomology _ 1

/-- **`Ĥ²(G_K, Hom(F, μ_n))` is finite**, for `F` a finitely generated `ℤ`-free discrete
`G_K`-module and `n` nonzero in `K`. The Kummer sequence `0 → μ_n → C_K →ⁿ C_K → 0` stays exact
under `Hom(F, -)` (`F` is `ℤ`-free), and its long exact sequence has the exact stretch
`Ĥ¹(Hom(F, C_K)) → Ĥ²(Hom(F, μ_n)) → Ĥ²(Hom(F, C_K))`, whose second map lands in the `n`-torsion
(`Hom(F, μ_n)` is killed by `n`). Local Tate–Nakayama duality (`LocalField.tateNakayamaDuality`)
identifies `Ĥ¹(Hom(F, C_K))` with the Pontryagin dual of `Ĥ¹(G_K, F)`, which is finite
(`ClassFieldTheory.finite_tateProfiniteOne`), and `Ĥ²(Hom(F, C_K))` with the Pontryagin dual of
`Ĥ⁰(G_K, F)`, whose `n`-torsion is finite since `Ĥ⁰(G_K, F) / n` is
(`ContinuousCohomology.finite_quotient_nsmul_tateProfinite_zero`). -/
-- blueprint: thm:hom-mu-two-finite
theorem finite_tateProfinite_two_homRep_rootsOfUnityRep (F : Rep ℤ G_K) [Module.Finite ℤ F]
    [Module.Free ℤ F] (hF : ContinuousCohomology.IsDiscrete F) (n : ℕ) [NeZero (n : K)] :
    Finite (ContinuousCohomology.tateProfinite
      (TateCohomology.homRep F (rootsOfUnityRep K n)) 2) := by
  have hn : n ≠ 0 := (NeZero.of_neZero_natCast K).out
  have hS := groupCohomology.shortExact_ihom_of_free F inferInstance
    (kummerSequence_shortExact K n)
  have hd₁ := ClassFieldTheory.isDiscrete_ihom hF (isDiscrete_rootsOfUnityRep K n)
  have hd₂ := ClassFieldTheory.isDiscrete_ihom hF (isDiscrete_unitsRep K)
  have hex := ContinuousCohomology.tateProfiniteLES_exact₁_pos_general _ hS hd₁ hd₂ hd₂ 1 le_rfl
  -- `Ĥ¹(G_K, Hom(F, C_K)) ≅ Ĥ¹(G_K, F)^∨` is finite
  have h1 : Finite (ContinuousCohomology.tateProfinite
      (TateCohomology.homRep F (unitsRep K)) 1) := by
    have : Finite (ContinuousCohomology.tateProfinite F (2 - 1)) := by
      rw [show (2 : ℤ) - 1 = 1 by norm_num]
      exact ClassFieldTheory.finite_tateProfiniteOne F hF
    let := ClassFieldTheory.homTateTopologyAll F hF (formationModule K) 1
    let := ClassFieldTheory.aSideTopology F (2 - 1)
    have := PontryaginDual.finite_of_finite (X := ContinuousCohomology.tateProfinite F (2 - 1))
    exact Finite.of_equiv _ (tateNakayamaDuality K F hF 1).toEquiv.symm
  -- the `n`-torsion of `Ĥ²(G_K, Hom(F, C_K)) ≅ Ĥ⁰(G_K, F)^∨` is finite
  have hT : Finite {z : ContinuousCohomology.tateProfinite
      (TateCohomology.homRep F (unitsRep K)) 2 // n • z = 0} := by
    let := ClassFieldTheory.homTateTopologyAll F hF (formationModule K) 2
    let := ClassFieldTheory.aSideTopology F (2 - 2)
    have : Finite (ContinuousCohomology.tateProfinite F (2 - 2) ⧸
        (nsmulAddMonoidHom n : ContinuousCohomology.tateProfinite F (2 - 2) →+ _).range) := by
      rw [show (2 : ℤ) - 2 = 0 by norm_num]
      exact ContinuousCohomology.finite_quotient_nsmul_tateProfinite_zero F hF hn
    have := PontryaginDual.finite_nsmul_eq_zero
      (X := ContinuousCohomology.tateProfinite F (2 - 2)) hn
    let e := (tateNakayamaDuality K F hF 2).toAddEquiv
    exact Finite.of_injective (fun z => (⟨e z.val, by rw [← map_nsmul, z.property, map_zero]⟩ :
      {χ : Additive (PontryaginDual (Multiplicative
        (ContinuousCohomology.tateProfinite F (2 - 2)))) // n • χ = 0}))
      fun z w h => Subtype.ext (e.injective (congrArg Subtype.val h))
  -- `Ĥ²(G_K, Hom(F, μ_n))` is killed by `n`, so its image in `Ĥ²(G_K, Hom(F, C_K))` is too
  rw [show (2 : ℤ) = 1 + 1 by norm_num]
  refine @CategoryTheory.ShortComplex.Exact.finite_X₂_of_finite_range _ hex h1 ?_
  refine Finite.of_injective (fun z => (⟨z.val, ?_⟩ : {z : ContinuousCohomology.tateProfinite
    (TateCohomology.homRep F (unitsRep K)) 2 // n • z = 0})) fun z w h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
  obtain ⟨y, hy⟩ := z.property
  rw [← hy, ← map_nsmul, ContinuousCohomology.nsmul_tateProfinite_eq_zero
    (nsmul_homRep_rootsOfUnityRep_eq_zero K F n), map_zero]

/-- **`Ĥ²(G_K, A)` is finite**, for `K` a nonarchimedean local field and `A` a finite discrete
`G_K`-module with `#A` nonzero in `K`. Embed `A` in `Y = Hom(F, μ_{#A})` with `F` finitely
generated, `ℤ`-free and discrete (`SeparableClosure.exists_mono_homRep_rootsOfUnityRep`), with
cokernel `Q`. In the long exact sequence of `0 → A → Y → Q → 0` the stretch
`Ĥ¹(Q) → Ĥ²(A) → Ĥ²(Y)` is exact; `Ĥ¹(Q)` is finite as `Q` is finite and killed by `#A`
(`LocalField.finite_tateProfinite_one`), and `Ĥ²(Y)` is finite
(`LocalField.finite_tateProfinite_two_homRep_rootsOfUnityRep`). -/
-- blueprint: thm:tate-profinite-two-finite
theorem finite_tateProfinite_two (A : Rep ℤ G_K) [Finite A] [NeZero (Nat.card A : K)]
    (hA : ContinuousCohomology.IsDiscrete A) :
    Finite (ContinuousCohomology.tateProfinite A 2) := by
  obtain ⟨F, _, _, hF, ι, hι⟩ := exists_mono_homRep_rootsOfUnityRep K A hA
  have : NeZero (Nat.card A) := NeZero.of_neZero_natCast K
  have hY := ClassFieldTheory.isDiscrete_ihom hF (isDiscrete_rootsOfUnityRep K (Nat.card A))
  have := finite_homRep_rootsOfUnityRep K F (Nat.card A)
  -- the short exact sequence `0 → A → Y → Q → 0`, `Q` finite, discrete and killed by `#A`
  have hS : (ShortComplex.cokernelSequence ι).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact ι, mono_f := hι }
  have hπ : Function.Surjective (cokernel.π ι).hom := (Rep.epi_iff_surjective _).1 inferInstance
  have hd := ContinuousCohomology.isDiscrete_of_surjective _ hπ hY
  have : Finite (cokernel ι : Rep ℤ G_K) := Finite.of_surjective _ hπ
  have : NeZero (Nat.card (cokernel ι : Rep ℤ G_K) : K) :=
    ⟨natCast_natCard_ne_zero_of_nsmul_eq_zero K (NeZero.ne (Nat.card A : K)) fun c => by
      obtain ⟨y, rfl⟩ := hπ c
      rw [← map_nsmul, nsmul_homRep_rootsOfUnityRep_eq_zero, map_zero]⟩
  have h1 := finite_tateProfinite_one K (cokernel ι) hd
  have h2 := finite_tateProfinite_two_homRep_rootsOfUnityRep K F hF (Nat.card A)
  have hex := ContinuousCohomology.tateProfiniteLES_exact₁_pos_general _ hS hA hY hd 1 le_rfl
  rw [show (2 : ℤ) = 1 + 1 by norm_num]
  exact @CategoryTheory.ShortComplex.Exact.finite_X₂_of_finite_range _ hex h1
    (@Finite.of_injective _ _ h2 _ Subtype.val_injective)

/-- **Finiteness of the cohomology of a finite module**: for `K` a nonarchimedean local field, `A`
a finite discrete `G_K`-module whose order `#A` is nonzero in `K` (prime to the characteristic of
`K`; automatic in characteristic zero) and every `i ∈ ℤ`, the profinite Tate cohomology group
`Ĥⁱ(G_K, A) = tateProfinite A i` is finite.

In degrees `i < 0` it vanishes (`LocalField.isZero_tateProfinite_of_neg_of_finite`), in degree
`0` it is finite for every profinite group (`ContinuousCohomology.finite_tateProfinite_zero`), in
degrees `1` and `2` finiteness is arithmetic (`LocalField.finite_tateProfinite_one`,
`LocalField.finite_tateProfinite_two`), and in degrees `i ≥ 3` it vanishes (`cd(G_K) ≤ 2`,
`LocalField.isZero_tateProfinite_of_three_le`). Without the order hypothesis the statement fails:
`H¹(G_K, ℤ/pℤ)` is infinite when `K` has characteristic `p > 0`. -/
-- blueprint: thm:finite-cohomology-finite
theorem finite_tateProfinite_of_finite (A : Rep ℤ G_K) [Finite A] [NeZero (Nat.card A : K)]
    (hA : ContinuousCohomology.IsDiscrete A) (i : ℤ) :
    Finite (ContinuousCohomology.tateProfinite A i) := by
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have := ModuleCat.subsingleton_of_isZero (isZero_tateProfinite_of_neg_of_finite K A hA hi)
    infer_instance
  · exact ContinuousCohomology.finite_tateProfinite_zero A
  · rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | hi3
    · exact finite_tateProfinite_one K A hA
    · exact finite_tateProfinite_two K A hA
    · have := ModuleCat.subsingleton_of_isZero (isZero_tateProfinite_of_three_le K A hA hi3)
      infer_instance

end LocalField
