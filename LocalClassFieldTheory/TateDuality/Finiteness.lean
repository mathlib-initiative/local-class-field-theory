/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Foundations.Layers
public import LocalClassFieldTheory.Reciprocity
public import LocalClassFieldTheory.TateDuality.CohomologicalDimension
public import LocalClassFieldTheory.Unramified.MaximalUnramified
public import CFT.RepresentationTheory.Homological.ContCohomology.Tate
public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteNormMult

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
* `LocalField.subsingleton_tateProfinite_of_neg`: `Ĥⁱ(G_K, A) = 0` for `i < 0` and `A` finite and
  discrete.
* `LocalField.finite_tateProfinite_one`: `Ĥ¹(G_K, A)` is finite when `A` is finite and discrete
  with `#A` nonzero in `K`.
* `LocalField.finite_tateProfinite_two`: the same for `Ĥ²(G_K, A)` (open).
* `LocalField.finite_tateProfinite_of_finite`: `Ĥⁱ(G_K, A)` is finite for every `i ∈ ℤ`, when `A`
  is finite and discrete with `#A` nonzero in `K`.

## Implementation notes

The proof of `LocalField.finite_tateProfinite_of_finite` splits by degree.

* `i = 0`: `Ĥ⁰(G, A)` is the limit of the finite layers `Ĥ⁰(G/V, A^V)` along deflation, each a
  quotient of `(A^V)^{G/V} ⊆ A`, so of cardinality at most `#A`; a cofiltered limit of finite
  modules of uniformly bounded cardinality is finite
  (`ModuleCat.finite_limit_of_forall_natCard_le`). This holds for every profinite group.
* `i < 0`: once `V ≤ U` with `U` acting trivially on `A`, the coefficient norm `N_{U/V}` is
  multiplication by `[U : V]` on `A^V = A`, and it vanishes when `#A ∣ [U : V]`; the deflation
  transitions in negative degrees factor through it, so they vanish
  (`ContinuousCohomology.tateProfiniteTransition_eq_zero_of_neg`). Such `V` exist below every `U`
  because `K` has unramified extensions of every degree
  (`LocalField.exists_openNormalSubgroup_le_dvd_relIndex`), so the limit is zero.
* `i = 1`: `Ĥ¹(G_K, A)` is the filtered colimit of the finite layers `H¹(G_K/V, A^V)`, and a
  filtered colimit of finite modules of uniformly bounded cardinality is finite
  (`ModuleCat.finite_colimit_of_forall_natCard_le`). For `V` below an open normal `U₀` acting
  trivially on `A`, inflation-restriction bounds `#H¹(G_K/V, A^V)` by
  `#H¹(G_K/U₀, A) · #Hom(U₀/V, A)`. Local reciprocity for `F_V / F_{U₀}`
  (`LocalField.normResidueMulEquiv`) gives a surjection `F_{U₀}ˣ → (U₀/V)ᵃᵇ`, and a homomorphism
  to `A` kills the `#A`-th powers, so `#Hom(U₀/V, A) ≤ #A ^ #(F_{U₀}ˣ / F_{U₀}ˣ^{#A})`, which is
  finite and independent of `V` (`LocalField.finiteIndex_range_powMonoidHom`; this is where
  `#A` nonzero in `K` is used).
* `i = 2`: open (`LocalField.finite_tateProfinite_two`). After dévissage to `A` killed by a prime
  `ℓ ≠ char K`, restriction to an open subgroup of index prime to `ℓ` over which `A` is an
  iterated extension of copies of `μ_ℓ` is injective, and `Ĥ²` of `μ_ℓ` over the fixed field is
  `Br(K')[ℓ]`, finite (`LocalField.h2CohMuIso` over `K'`).
* `i ≥ 3`: `Ĥⁱ(G_K, A) = 0` (`LocalField.isZero_tateProfinite_of_three_le`, `cd(G_K) ≤ 2`).

The statement is over `Rep ℤ Gal(SeparableClosure K/K)` and CFT_clean's profinite Tate
cohomology `ContinuousCohomology.tateProfinite`, the stack of `SeparableClosure.unitsRep` and
`LocalField.brauerAddEquiv`. The local-field hypothesis is essential too: `H¹(G_ℚ, ℤ/2ℤ)` is
infinite.

This file formalises the Stage 2 node `thm:finite-cohomology-finite` of blueprint chapter
`chap:poitou-tate`, with its degree pieces `thm:tate-profinite-zero-finite`,
`thm:tate-profinite-negative-vanish`, `thm:tate-profinite-one-finite` and
`thm:tate-profinite-two-finite`.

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

namespace groupCohomology

variable {Q : Type} [Group Q] [Finite Q] (M : Rep ℤ Q) [Finite M]

/-- `H¹(Q, M)` is finite for `Q` and `M` finite: it is a quotient of the `1`-cocycles, which are
functions `Q → M`. -/
-- blueprint: thm:tate-profinite-one-finite
theorem finite_H1 : Finite (groupCohomology M 1) :=
  have : Finite (cocycles₁ M) := Subtype.finite
  Finite.of_surjective _ ((ModuleCat.epi_iff_surjective (H1π M)).1 inferInstance)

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
  have hinj (φ₁ φ₂ : Additive S →+ B) (h : Ψ φ₁ = Ψ φ₂) : φ₁ = φ₂ := by
    have h1 : χ φ₁ = χ φ₂ := MonoidHom.ext fun x => by
      rw [hχ φ₁ x, hχ φ₂ x]
      exact Multiplicative.toAdd.apply_eq_iff_eq.1 (congrFun h _)
    exact AddMonoidHom.toMultiplicativeRight.apply_eq_iff_eq.1
      (Group.Abelianization.lift.apply_eq_iff_eq.1 ((MonoidHom.cancel_right hr).1 h1))
  -- pigeonhole: more homomorphisms than functions would give two with the same image
  by_cases hfin : Finite (Additive S →+ B)
  · let := Fintype.ofFinite (Additive S →+ B)
    let := Fintype.ofFinite ((L ⧸ (powMonoidHom n : L →* L).range) → B)
    rw [← Nat.card_fun]
    by_contra! hlt
    rw [← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card] at hlt
    obtain ⟨φ₁, φ₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt Ψ hlt
    exact hne (hinj φ₁ φ₂ heq)
  · have := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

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

/-! ### Negative degrees -/

/-- If `U` acts trivially on `A` and `#A ∣ [U : V]`, the norm `N_{U/V} = ∑_{τ ∈ U/V} τ`
on `A^V` vanishes: it is multiplication by `#(U/V) = [U : V]`. -/
-- blueprint: thm:tate-profinite-negative-vanish
theorem normEndo_quotientToInvariants_eq_zero (A : Rep ℤ G)
    {V U : OpenNormalSubgroup G} (hU : ∀ u ∈ (U : Subgroup G), ∀ a : A, A.ρ u a = a)
    (hdvd : Nat.card A ∣ (V : Subgroup G).relIndex U) :
    normEndo (A.quotientToInvariants (V : Subgroup G))
      (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) = 0 := by
  refine DFunLike.ext _ _ fun x => (normEndo_apply _ _ x).trans ?_
  have hterm (τ : TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) :
      (A.quotientToInvariants (V : Subgroup G)).ρ τ x = x := by
    obtain ⟨u, hu, hτ⟩ := Subgroup.mem_map.1 τ.property
    rw [← hτ, QuotientGroup.mk'_apply]
    exact Subtype.ext ((fixedRep_rho_coe A (V : Subgroup G) u x).trans (hU u hu x))
  have hcard : Nat.card (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) =
      (V : Subgroup G).relIndex U := by
    rw [← Subgroup.relIndex_ker (U : Subgroup G) (QuotientGroup.mk' (V : Subgroup G)),
      QuotientGroup.ker_mk']
  obtain ⟨m, hm⟩ := hdvd
  have hx : Nat.card A • x = 0 := Subtype.ext (by
    rw [Submodule.coe_smul_of_tower]
    exact card_nsmul_eq_zero')
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, hcard, hm, mul_comm, mul_nsmul', hx, nsmul_zero]
  rfl

/-- In negative degrees, the deflation transition `Ĥⁱ(G/V, A^V) → Ĥⁱ(G/U, A^U)` vanishes when `U`
acts trivially on `A` and `#A ∣ [U : V]`: in degree `-1` it is induced by the coefficient norm
`N_{U/V}` on norm kernels, in degrees `≤ -2` it is coinflation on homology followed by the map
induced by `N_{U/V}`, and `N_{U/V}` vanishes
(`ContinuousCohomology.normEndo_quotientToInvariants_eq_zero`). -/
-- blueprint: thm:tate-profinite-negative-vanish
theorem tateProfiniteTransition_eq_zero_of_neg (A : Rep ℤ G)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ U)
    (hU : ∀ u ∈ (U : Subgroup G), ∀ a : A, A.ρ u a = a)
    (hdvd : Nat.card A ∣ (V : Subgroup G).relIndex U) {i : ℤ} (hi : i ≤ 0) (hi0 : i ≠ 0) :
    tateProfiniteTransition A hVU i hi = 0 := by
  have hN := normEndo_quotientToInvariants_eq_zero A hU hdvd
  rw [tateProfiniteTransition_eq]
  suffices h : deflation (A.quotientToInvariants (V : Subgroup G))
      (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) i hi = 0 by
    rw [h, zero_comp]
  rcases eq_or_ne i (-1) with rfl | h1
  · rw [deflation_apply_negOne, deflationTateNegOne]
    have h0 : coeffNormNormKer (A.quotientToInvariants (V : Subgroup G))
        (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) = 0 := by
      refine DFunLike.ext _ _ fun x => Subtype.ext (Subtype.ext ?_)
      exact (coeffNormNormKer_coe _ _ x).trans (DFunLike.congr_fun hN _)
    simp only [h0, Submodule.mapQ_zero, ModuleCat.ofHom_zero, zero_comp, comp_zero]
  · have hmn : i = -(((-i - 1).toNat : ℕ) + 1) := by omega
    have : NeZero ((-i - 1).toNat) := ⟨by omega⟩
    rw [deflation_apply_neg _ _ i hi _ hmn, deflationTateNeg_eq,
      deflationHomology_eq_coinflationHomology_map]
    have h0 : coeffNorm (A.quotientToInvariants (V : Subgroup G))
        (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) = 0 := by
      refine Rep.hom_ext (DFunLike.ext _ _ fun z => ?_)
      induction z using Representation.Coinvariants.induction_on with | _ x => ?_
      exact Subtype.ext ((coeffNorm_hom_apply_mk _ _ x).trans (DFunLike.congr_fun hN x))
    rw [h0, groupHomology.map, groupHomology.chainsMap_zero,
      HomologicalComplex.homologyMap_zero, comp_zero, zero_comp, comp_zero]

/-- **Negative-degree Tate cohomology of a finite module vanishes** (`Ĥⁱ(G, A) = 0` for `i < 0`)
when `A` is finite and discrete and every open normal subgroup `U` of `G` contains, for every
`n ≠ 0`, an open normal subgroup `V` with `n ∣ [U : V]`: for every layer `U`, the projection to
`Ĥⁱ(G/U, A^U)` factors through a deflation transition that vanishes
(`ContinuousCohomology.tateProfiniteTransition_eq_zero_of_neg`). -/
-- blueprint: thm:tate-profinite-negative-vanish
theorem subsingleton_tateProfinite_of_neg [TotallyDisconnectedSpace G] (A : Rep ℤ G) [Finite A]
    (hA : IsDiscrete A)
    (hG : ∀ (U : OpenNormalSubgroup G) (n : ℕ), n ≠ 0 →
      ∃ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ U ∧ n ∣ (V : Subgroup G).relIndex U)
    {i : ℤ} (hi : i < 0) : Subsingleton (tateProfinite A i) := by
  rw [tateProfinite_of_nonpos A i hi.le]
  obtain ⟨U₀, hU₀⟩ := exists_openNormal_fixed A hA
  refine ⟨fun x y => Concrete.limit_ext _ x y fun U => ?_⟩
  obtain ⟨V, hV, hdvd⟩ := hG (U ⊓ U₀) (Nat.card A) Nat.card_pos.ne'
  have hVU : V ≤ U := SetLike.coe_subset_coe.1 (SetLike.coe_subset_coe.2 (hV.trans inf_le_left))
  -- the transition from `V` to `U` factors through `U ⊓ U₀`, and the first step vanishes
  have hzero : (tateProfiniteDiagram A i hi.le).map (homOfLE hVU) = 0 :=
    (tateProfiniteTransition_comp A hV (inf_le_left : (U : Subgroup G) ⊓ U₀ ≤ U) i hi.le).symm.trans
      (by rw [tateProfiniteTransition_eq_zero_of_neg A hV
        (fun u hu a => hU₀ a ⟨u, (Subgroup.mem_inf.1 hu).2⟩) hdvd hi.le hi.ne, zero_comp])
  rw [← limit.w (tateProfiniteDiagram A i hi.le) (homOfLE hVU), hzero, comp_zero]
  rfl

end ContinuousCohomology

namespace LocalField

open IntermediateField SeparableClosure

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- Every open normal subgroup `U` of `G_K` contains, for every `n ≠ 0`, an open normal subgroup
`V` with `n ∣ [U : V]`: `V = U ∩ W` with `W` the fixing subgroup of the unramified extension of
degree `n [G_K : U]`, as `[G_K : W] = n [G_K : U]` divides `[G_K : V] = [G_K : U] [U : V]`. -/
-- blueprint: thm:tate-profinite-negative-vanish
theorem exists_openNormalSubgroup_le_dvd_relIndex (U : OpenNormalSubgroup G_K) {n : ℕ}
    (hn : n ≠ 0) :
    ∃ V : OpenNormalSubgroup G_K, (V : Subgroup G_K) ≤ U ∧ n ∣ (V : Subgroup G_K).relIndex U := by
  have hd : (U : Subgroup G_K).index ≠ 0 :=
    (Subgroup.finiteIndex_of_finite_quotient (H := (U : Subgroup G_K))).index_ne_zero
  obtain ⟨W, hW⟩ := exists_openNormalSubgroup_coe_eq K
    (unramifiedOfDegree K (SeparableClosure K) (n * (U : Subgroup G_K).index))
  have hWi : (W : Subgroup G_K).index = n * (U : Subgroup G_K).index := by
    rw [hW, ← finrank_eq_fixingSubgroup_index, finrank_unramifiedOfDegree K _ (mul_ne_zero hn hd)]
  refine ⟨U ⊓ W, inf_le_left, ?_⟩
  have h1 := Subgroup.relIndex_mul_index (inf_le_left : (U : Subgroup G_K) ⊓ W ≤ U)
  have h2 := Subgroup.index_dvd_of_le (inf_le_right : (U : Subgroup G_K) ⊓ W ≤ W)
  rw [hWi, ← h1] at h2
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hd) h2

/-- **`Ĥⁱ(G_K, A) = 0` for `i < 0`**, for `K` a nonarchimedean local field and `A` a finite
discrete `G_K`-module (`ContinuousCohomology.subsingleton_tateProfinite_of_neg`, with the indices
supplied by the unramified extensions, `LocalField.exists_openNormalSubgroup_le_dvd_relIndex`). -/
-- blueprint: thm:tate-profinite-negative-vanish
theorem subsingleton_tateProfinite_of_neg (A : Rep ℤ G_K) [Finite A]
    (hA : ContinuousCohomology.IsDiscrete A) {i : ℤ} (hi : i < 0) :
    Subsingleton (ContinuousCohomology.tateProfinite A i) :=
  ContinuousCohomology.subsingleton_tateProfinite_of_neg A hA
    (fun U _ hn => exists_openNormalSubgroup_le_dvd_relIndex K U hn) hi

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
  -- `S = U₀/V` acts trivially on `B = A^V`
  have htriv (s : S) (x : B) : B.ρ s x = x := by
    obtain ⟨u, hu, hs⟩ := Subgroup.mem_map.1 s.property
    rw [← hs, QuotientGroup.mk'_apply]
    exact Subtype.ext
      ((ContinuousCohomology.fixedRep_rho_coe A (V : Subgroup G_K) u x).trans (hU₀ u hu x))
  have : (Rep.res S.subtype B).IsTrivial :=
    @Representation.IsTrivial.mk ℤ S _ _ _ _ (Rep.res S.subtype B).hV2 (Rep.res S.subtype B).ρ
      fun s => DFunLike.ext _ _ fun x => by
        rw [Rep.res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype]
        exact htriv s x
  have : Finite (groupCohomology.H1InfRes B S).X₁ := groupCohomology.finite_H1 _
  have : Finite (groupCohomology.H1InfRes B S).X₃ := groupCohomology.finite_H1 _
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
  exact groupCohomology.finite_H1 _

/-- **`Ĥ²(G_K, A)` is finite**, for `K` a nonarchimedean local field and `A` a finite discrete
`G_K`-module with `#A` nonzero in `K`.

Proof sketch (open): by dévissage along the long exact sequence, reduce to `A` killed by a prime
`ℓ ≠ char K`. Let `U` be open normal acting trivially on `A` and on `μ_ℓ`, and `H` the preimage of
an `ℓ`-Sylow subgroup of `G_K/U`, with fixed field `K'`. Restriction to `H` is injective on
`Ĥ²(G_K, A)` (corestriction after restriction is multiplication by the index, prime to `ℓ`), `A` is
an iterated extension of copies of `ℤ/ℓ ≅ μ_ℓ` as an `H`-module (`H/U` is an `ℓ`-group), and
`Ĥ²(G_{K'}, μ_ℓ) ≃+ (1/ℓ)ℤ/ℤ` is finite (`LocalField.h2CohMuIso` over `K'`). -/
-- blueprint: thm:tate-profinite-two-finite
-- OPEN (pt-22): the degree-two piece of `thm:finite-cohomology-finite`; see the task notes.
theorem finite_tateProfinite_two (A : Rep ℤ G_K) [Finite A] [NeZero (Nat.card A : K)]
    (hA : ContinuousCohomology.IsDiscrete A) :
    Finite (ContinuousCohomology.tateProfinite A 2) := by
  sorry

/-- **Finiteness of the cohomology of a finite module**: for `K` a nonarchimedean local field, `A`
a finite discrete `G_K`-module whose order `#A` is nonzero in `K` (prime to the characteristic of
`K`; automatic in characteristic zero) and every `i ∈ ℤ`, the profinite Tate cohomology group
`Ĥⁱ(G_K, A) = tateProfinite A i` is finite.

In degrees `i < 0` it vanishes (`LocalField.subsingleton_tateProfinite_of_neg`), in degree `0` it
is finite for every profinite group (`ContinuousCohomology.finite_tateProfinite_zero`), in degrees
`1` and `2` finiteness is arithmetic (`LocalField.finite_tateProfinite_one`,
`LocalField.finite_tateProfinite_two`), and in degrees `i ≥ 3` it vanishes (`cd(G_K) ≤ 2`,
`LocalField.isZero_tateProfinite_of_three_le`). Without the order hypothesis the statement fails:
`H¹(G_K, ℤ/pℤ)` is infinite when `K` has characteristic `p > 0`. -/
-- blueprint: thm:finite-cohomology-finite
theorem finite_tateProfinite_of_finite (A : Rep ℤ G_K) [Finite A] [NeZero (Nat.card A : K)]
    (hA : ContinuousCohomology.IsDiscrete A) (i : ℤ) :
    Finite (ContinuousCohomology.tateProfinite A i) := by
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have := subsingleton_tateProfinite_of_neg K A hA hi
    infer_instance
  · exact ContinuousCohomology.finite_tateProfinite_zero A
  · rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | hi3
    · exact finite_tateProfinite_one K A hA
    · exact finite_tateProfinite_two K A hA
    · have := ModuleCat.subsingleton_of_isZero (isZero_tateProfinite_of_three_le K A hA hi3)
      infer_instance

end LocalField
