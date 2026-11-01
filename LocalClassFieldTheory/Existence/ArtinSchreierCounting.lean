/-
Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Local Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Existence.Kummer
public import Mathlib.FieldTheory.Perfect

/-!
# Counting for the Artin–Schreier pairing

Blueprint chapter `chap:deliverables`, section "The local existence theorem" (the Artin–Schreier
step).

Let `K` be a local field of characteristic `p`, `π` its chosen uniformiser
(`LocalField.uniformizerUnit`) and `℘(x) = x ^ p - x`. This file compares, for every `k`, the two
finite groups that the Artin–Schreier pairing puts in duality:

* `Kˣ / U_K^{(k+1)} Kˣᵖ`, where `U_K^{(n)} = 1 + 𝓂_K^n` (`LocalField.higherUnitGroup`);
* `𝓂_K^{-k} / (𝓂_K^{-k} ∩ ℘(K))`, where `𝓂_K^{-k} = {a | v(a) ≤ v(π)^{-k}}`
  (`LocalField.poleSubgroup`) and `℘(K)` is `LocalField.artinSchreierRange`.

The main result is `LocalField.index_higherUnitGroup_sup_le`: the first has at most as many
elements as the second. Both sides are filtered by `k` with graded pieces of size `|𝓀_K|` or `1`:
going from `k` to `k + 1`, the unit side grows by at most `[𝓂_K^{-k-1} : 𝓂_K^{-k}]`, and not at
all if `p ∣ k + 1` (the residue field is perfect); the additive side grows by exactly that index if
`p ∤ k + 1` (a pole of `℘(b)` has order divisible by `p`). Hensel's lemma for `℘`
(`LocalField.exists_pow_sub_eq_of_valuation_lt_one`: `𝓂_K ⊆ ℘(K)`) makes the additive side
finite, and the base case is `[Kˣ : U_K^{(1)} Kˣᵖ] ≤ p ≤ [𝒪_K : 𝒪_K ∩ ℘(K)]`.
-/

@[expose] public section

open ValuativeRel Polynomial

namespace LocalField

section ArtinSchreierRange

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The image `℘(K) = {b ^ p - b}` of the Artin–Schreier map `℘(x) = x ^ p - x`, an additive
subgroup of `K` (`℘` is additive in characteristic `p`). -/
-- blueprint: def:artin-schreier-filtrations
def artinSchreierRange : AddSubgroup K :=
  (AddMonoidHom.mk' (fun b : K => b ^ p - b) fun a b => by rw [add_pow_char]; ring).range

/-- `a ∈ ℘(K)` iff `a = b ^ p - b` for some `b ∈ K`. -/
-- blueprint: def:artin-schreier-filtrations
theorem mem_artinSchreierRange {a : K} : a ∈ artinSchreierRange K p ↔ ∃ b : K, b ^ p - b = a :=
  Iff.rfl

end ArtinSchreierRange

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section Valuation

/-- The chosen uniformiser has valuation `v(π) < 1`. -/
-- blueprint: def:artin-schreier-filtrations
theorem valuation_uniformizerUnit_lt_one : valuation K (uniformizerUnit K : K) < 1 :=
  Valuation.integer.v_irreducible_lt_one
    (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec

/-- The chosen uniformiser has valuation `0 < v(π)`. -/
-- blueprint: def:artin-schreier-filtrations
theorem valuation_uniformizerUnit_pos : 0 < valuation K (uniformizerUnit K : K) :=
  Valuation.integer.v_irreducible_pos
    (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec

/-- Discreteness of the valuation: `v(y) < 1` iff `v(y) ≤ v(π)`. -/
-- blueprint: def:artin-schreier-filtrations
theorem valuation_lt_one_iff_le_valuation_uniformizerUnit (y : K) :
    valuation K y < 1 ↔ valuation K y ≤ valuation K (uniformizerUnit K : K) := by
  refine ⟨fun hy => ?_, fun hy => hy.trans_lt (valuation_uniformizerUnit_lt_one K)⟩
  have hϖ := (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec
  have hmem : (⟨y, (Valuation.mem_integer_iff _ _).2 hy.le⟩ : 𝒪[K]) ∈ 𝓂[K] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact hy
  have := hϖ.maximalIdeal_eq_setOfPred_le_v_coe (v := valuation K)
  rw [← SetLike.mem_coe, this] at hmem
  exact hmem

/-- `v(x) = v(π) ^ v_K(x)` for `x ∈ Kˣ`: `x π^{-v_K(x)}` is a unit of `𝒪_K`. -/
-- blueprint: def:artin-schreier-filtrations
theorem valuation_eq_zpow_addVal (x : Kˣ) :
    valuation K (x : K) = valuation K (uniformizerUnit K : K) ^ addVal K (Additive.ofMul x) := by
  set m := addVal K (Additive.ofMul x)
  have h : Additive.ofMul (x * uniformizerUnit K ^ (-m)) ∈ (addVal K).ker := by
    rw [AddMonoidHom.mem_ker, ofMul_mul, map_add, ofMul_zpow, map_zsmul, addVal_uniformizerUnit,
      smul_eq_mul, mul_one, add_neg_cancel]
  rw [ker_addVal] at h
  obtain ⟨u, hu⟩ := h
  rw [toMul_ofMul] at hu
  have hu1 : valuation K ((x * uniformizerUnit K ^ (-m) : Kˣ) : K) = 1 := by
    rw [← hu]
    exact (Valuation.integer.integers _).valuation_unit u
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, zpow_neg, ← div_eq_mul_inv,
    div_eq_one_iff_eq (zpow_ne_zero m (valuation_uniformizerUnit_pos K).ne')] at hu1
  exact hu1

/-- `v(π ^ n a) = v(π) ^ n v(a)`. -/
-- blueprint: def:artin-schreier-filtrations
theorem valuation_uniformizerUnit_pow_mul (n : ℕ) (a : K) :
    valuation K ((uniformizerUnit K : K) ^ n * a) =
      valuation K (uniformizerUnit K : K) ^ n * valuation K a := by
  rw [map_mul, map_pow]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- `v(1 + z) = 1` if `v(z) < 1`. -/
-- blueprint: def:artin-schreier-filtrations
theorem valuation_one_add_eq_one {z : K} (hz : valuation K z < 1) : valuation K (1 + z) = 1 := by
  rw [(valuation K).map_add_eq_of_lt_left (by rwa [map_one]), map_one]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- `1 + z ≠ 0` if `v(z) < 1`. -/
-- blueprint: def:artin-schreier-filtrations
theorem one_add_ne_zero_of_valuation_lt_one {z : K} (hz : valuation K z < 1) : 1 + z ≠ 0 := by
  intro h
  have := valuation_one_add_eq_one K hz
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The **higher unit group** `U_K^{(n)} = {x ∈ Kˣ | v(x) = 1, v(x - 1) ≤ v(π)ⁿ}`: for `n ≥ 1`
it is `1 + 𝓂_K^n`, and `U_K^{(0)} = 𝒪_Kˣ`. -/
-- blueprint: def:artin-schreier-filtrations
noncomputable def higherUnitGroup (n : ℕ) : Subgroup Kˣ where
  carrier := {x | valuation K (x : K) = 1 ∧
    valuation K ((x : K) - 1) ≤ valuation K (uniformizerUnit K : K) ^ n}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    refine ⟨by rw [Units.val_mul, map_mul, hx.1, hy.1, one_mul], ?_⟩
    have : ((x * y : Kˣ) : K) - 1 = x * ((y : K) - 1) + ((x : K) - 1) := by
      rw [Units.val_mul]; ring
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ hx.2)
    rw [map_mul, hx.1, one_mul]
    exact hy.2
  inv_mem' {x} hx := by
    refine ⟨by rw [Units.val_inv_eq_inv_val, map_inv₀, hx.1, inv_one], ?_⟩
    have : ((x⁻¹ : Kˣ) : K) - 1 = -(((x : K) - 1) * (x⁻¹ : Kˣ)) := by
      rw [sub_mul, Units.mul_inv, one_mul, neg_sub]
    rw [this, Valuation.map_neg, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hx.1, inv_one,
      mul_one]
    exact hx.2

/-- For `n ≥ 1`, `x ∈ U_K^{(n)}` iff `v(x - 1) ≤ v(π)ⁿ`. -/
-- blueprint: def:artin-schreier-filtrations
theorem mem_higherUnitGroup_iff {n : ℕ} (hn : n ≠ 0) (x : Kˣ) :
    x ∈ higherUnitGroup K n ↔
      valuation K ((x : K) - 1) ≤ valuation K (uniformizerUnit K : K) ^ n := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hlt : valuation K ((x : K) - 1) < 1 :=
    h.trans_lt (pow_lt_one₀ (valuation_uniformizerUnit_pos K).le
      (valuation_uniformizerUnit_lt_one K) hn)
  have := (valuation K).map_add_eq_of_lt_left (x := (1 : K)) (y := (x : K) - 1) (by rwa [map_one])
  rwa [add_sub_cancel, map_one] at this

/-- The higher unit groups decrease: `U_K^{(n+1)} ≤ U_K^{(n)}`. -/
-- blueprint: def:artin-schreier-filtrations
theorem higherUnitGroup_succ_le (n : ℕ) : higherUnitGroup K (n + 1) ≤ higherUnitGroup K n :=
  fun _ hx => ⟨hx.1, hx.2.trans (pow_le_pow_of_le_one (valuation_uniformizerUnit_pos K).le
    (valuation_uniformizerUnit_lt_one K).le n.le_succ)⟩

/-- An open subgroup of `Kˣ` contains a higher unit group `U_K^{(n+1)}`: it contains a ball
`{x | v(x - 1) < δ}` around `1`. -/
-- blueprint: def:artin-schreier-filtrations
theorem exists_higherUnitGroup_le {H : Subgroup Kˣ} (hH : IsOpen (H : Set Kˣ)) :
    ∃ n : ℕ, higherUnitGroup K (n + 1) ≤ H := by
  have h1 : (H : Set Kˣ) ∈ nhds (1 : Kˣ) := hH.mem_nhds (one_mem H)
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap] at h1
  obtain ⟨s, hs, hsH⟩ := h1
  rw [Units.val_one] at hs
  obtain ⟨δ, hδ, hδs⟩ := (IsValuativeTopology.hasBasis_nhds' (1 : K)).mem_iff.1 hs
  obtain ⟨n, hn⟩ := exists_pow_lt₀ (valuation_uniformizerUnit_lt_one K) (Units.mk0 δ hδ)
  refine ⟨n, fun x hx => hsH (hδs ?_)⟩
  rw [mem_higherUnitGroup_iff K n.succ_ne_zero] at hx
  exact hx.trans_lt ((pow_le_pow_of_le_one (valuation_uniformizerUnit_pos K).le
    (valuation_uniformizerUnit_lt_one K).le n.le_succ).trans_lt hn)

/-- The additive subgroup `𝓂_K^{-k} = {a ∈ K | v(a) ≤ v(π)^{-k}}` of the elements with a pole of
order at most `k`. -/
-- blueprint: def:artin-schreier-filtrations
noncomputable def poleSubgroup (k : ℕ) : AddSubgroup K :=
  (valuation K).leAddSubgroup (valuation K (uniformizerUnit K : K) ^ (-(k : ℤ)))

/-- `a ∈ 𝓂_K^{-k}` iff `v(a) ≤ v(π)^{-k}`. -/
-- blueprint: def:artin-schreier-filtrations
theorem mem_poleSubgroup {k : ℕ} {a : K} :
    a ∈ poleSubgroup K k ↔ valuation K a ≤ valuation K (uniformizerUnit K : K) ^ (-(k : ℤ)) :=
  Iff.rfl

/-- For `a ∈ 𝓂_K^{-j}` and `j ≤ N`, `v(π^N a) ≤ v(π)^{N - j}`. -/
-- blueprint: def:artin-schreier-filtrations
theorem valuation_pow_mul_le_of_mem_poleSubgroup {j N : ℕ} (h : j ≤ N) {a : K}
    (ha : a ∈ poleSubgroup K j) :
    valuation K ((uniformizerUnit K : K) ^ N * a) ≤
      valuation K (uniformizerUnit K : K) ^ (N - j) := by
  have hγ0 := valuation_uniformizerUnit_pos K
  rw [valuation_uniformizerUnit_pow_mul]
  calc valuation K (uniformizerUnit K : K) ^ N * valuation K a
      ≤ valuation K (uniformizerUnit K : K) ^ N *
          valuation K (uniformizerUnit K : K) ^ (-(j : ℤ)) :=
        (mul_le_mul_iff_right₀ (pow_pos hγ0 _)).2 ((mem_poleSubgroup K).1 ha)
    _ = valuation K (uniformizerUnit K : K) ^ (N - j) := by
      rw [← Nat.sub_add_cancel h, pow_add, Nat.add_sub_cancel, mul_assoc, ← zpow_natCast _ j,
        ← zpow_add₀ hγ0.ne', add_neg_cancel, zpow_zero, mul_one]

/-- `𝓂_K^{-k} ≤ 𝓂_K^{-k-1}`. -/
-- blueprint: thm:artin-schreier-counting
theorem poleSubgroup_le_succ (k : ℕ) : poleSubgroup K k ≤ poleSubgroup K (k + 1) := by
  intro a ha
  rw [mem_poleSubgroup] at ha ⊢
  refine ha.trans ((zpow_le_zpow_iff_right_of_lt_one₀ (valuation_uniformizerUnit_pos K)
    (valuation_uniformizerUnit_lt_one K)).2 ?_)
  push_cast
  omega

/-- `[𝓂_K^{-k-1} : 𝓂_K^{-k}]` is finite: `a ↦ π^{k+1} a mod 𝓂_K` embeds the quotient into the
residue field. -/
-- blueprint: thm:artin-schreier-counting
theorem relIndex_poleSubgroup_succ_ne_zero (k : ℕ) :
    (poleSubgroup K k).relIndex (poleSubgroup K (k + 1)) ≠ 0 := by
  set π := (uniformizerUnit K : K)
  have hγ0 := valuation_uniformizerUnit_pos K
  -- `a ↦ π^{k+1} a mod 𝓂` maps `V_{k+1}` to the residue field, with kernel inside `V_k`
  have hmem (a : poleSubgroup K (k + 1)) : π ^ (k + 1) * (a : K) ∈ 𝒪[K] := by
    rw [Valuation.mem_integer_iff, valuation_uniformizerUnit_pow_mul]
    calc valuation K π ^ (k + 1) * valuation K (a : K)
        ≤ valuation K π ^ (k + 1) * valuation K π ^ (-((k + 1 : ℕ) : ℤ)) :=
          (mul_le_mul_iff_right₀ (pow_pos hγ0 _)).2 ((mem_poleSubgroup K).1 a.2)
      _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ hγ0.ne', add_neg_cancel, zpow_zero]
  let f : poleSubgroup K (k + 1) →+ 𝓀[K] :=
    { toFun a := IsLocalRing.residue 𝒪[K] ⟨_, hmem a⟩
      map_zero' := by
        rw [← map_zero (IsLocalRing.residue 𝒪[K])]
        congr 1
        exact Subtype.ext (by simp)
      map_add' a b := by
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp [mul_add]) }
  have hker : f.ker ≤ (poleSubgroup K k).addSubgroupOf (poleSubgroup K (k + 1)) := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha
    rw [AddSubgroup.mem_addSubgroupOf, mem_poleSubgroup]
    have h1 := (IsLocalRing.residue_eq_zero_iff _).1 ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one,
      valuation_lt_one_iff_le_valuation_uniformizerUnit] at h1
    have h2 : valuation K π ^ (k + 1) * valuation K (a : K) ≤
        valuation K π ^ (k + 1) * valuation K π ^ (-(k : ℤ)) := by
      rw [← valuation_uniformizerUnit_pow_mul]
      refine h1.trans (le_of_eq ?_)
      rw [← zpow_natCast, ← zpow_add₀ hγ0.ne']
      push_cast
      ring_nf
      rw [zpow_one]
    exact (mul_le_mul_iff_right₀ (pow_pos hγ0 _)).1 h2
  have hfin : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_pos.ne'
  exact (Nat.pos_of_dvd_of_pos (AddSubgroup.index_dvd_of_le hker) (Nat.pos_of_ne_zero hfin)).ne'

end Valuation

section CharP

variable (p : ℕ) [Fact p.Prime]

/-- **Hensel's lemma for `℘`.** Every `y` with `v(y) < 1` is `b ^ p - b` for some `b` with
`v(b) < 1`: with `b = y d`, the equation is `d = -1 + y^{p-1} dᵖ`, solved by
`IsAdicComplete.exists_eq_add_mul_eval`. So `𝓂_K ⊆ ℘(K)`. -/
-- blueprint: thm:artin-schreier-hensel
theorem exists_pow_sub_eq_of_valuation_lt_one {y : K} (hy : valuation K y < 1) :
    ∃ b : K, valuation K b < 1 ∧ b ^ p - b = y := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  have hp1 := (Fact.out : p.Prime).one_lt
  set y₀ : 𝒪[K] := ⟨y, (Valuation.mem_integer_iff _ _).2 hy.le⟩
  have hy₀ : y₀ ∈ 𝓂[K] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact hy
  -- `d = -1 + y^{p-1} dᵖ`, and `b = y d`
  obtain ⟨d, hd⟩ := IsAdicComplete.exists_eq_add_mul_eval 𝓂[K] (X ^ p) (-1)
    (c := y₀ ^ (p - 1)) (Ideal.pow_mem_of_mem _ hy₀ _ (by omega))
  refine ⟨y * d, ?_, ?_⟩
  · rw [map_mul]
    exact (mul_le_of_le_one_right' d.2).trans_lt hy
  · simp only [eval_pow, eval_X] at hd
    have hd' : (d : K) = -1 + y ^ (p - 1) * (d : K) ^ p := by
      simpa [y₀] using congrArg Subtype.val hd
    have hpp : y ^ p = y * y ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp1.le]
    rw [mul_pow, hpp]
    linear_combination (-y) * hd'

variable [CharP K p]

/-- The residue field of `K` has characteristic `p`. -/
-- blueprint: thm:artin-schreier-counting
theorem charP_residueField : CharP 𝓀[K] p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (IsLocalRing.residue 𝒪[K]),
      show ((p : 𝒪[K]) : 𝒪[K]) = 0 from Subtype.ext (by simp [CharP.cast_eq_zero]), map_zero])

/-- The residue field of `K` is perfect: every `c ∈ 𝒪_K` is a `p`-th power modulo `𝓂_K`. -/
-- blueprint: thm:artin-schreier-counting
theorem exists_sub_pow_mem_maximalIdeal (c : 𝒪[K]) : ∃ d : 𝒪[K], c - d ^ p ∈ 𝓂[K] := by
  have := charP_residueField K p
  obtain ⟨e, he⟩ := surjective_frobenius 𝓀[K] p (IsLocalRing.residue 𝒪[K] c)
  obtain ⟨d, rfl⟩ := IsLocalRing.residue_surjective e
  refine ⟨d, (IsLocalRing.residue_eq_zero_iff _).1 ?_⟩
  rw [map_sub, map_pow, ← he, frobenius_def, sub_self]

/-- The base case on the additive side: `p ≤ [𝒪_K : 𝒪_K ∩ ℘(K)] < ∞`. The index is finite as
`𝓂_K ⊆ ℘(K)` (Hensel). An element of `𝒪_K` whose residue is not in `℘(𝓀_K)` (`℘` is not
injective on the finite field `𝓀_K`) is not in `℘(K)`, and its class has order `p`. -/
-- blueprint: thm:artin-schreier-counting
theorem le_relIndex_artinSchreierRange_poleSubgroup_zero :
    p ≤ (artinSchreierRange K p).relIndex (poleSubgroup K 0) ∧
      (artinSchreierRange K p).relIndex (poleSubgroup K 0) ≠ 0 := by
  set A := artinSchreierRange K p
  have hp1 := (Fact.out : p.Prime).one_lt
  have hmem (a : poleSubgroup K 0) : (a : K) ∈ 𝒪[K] := by
    rw [Valuation.mem_integer_iff]
    simpa using (mem_poleSubgroup K).1 a.2
  -- reduction `V_0 = 𝒪_K → 𝓀_K`, with kernel `𝓂_K ⊆ ℘(K)` (Hensel)
  let f : poleSubgroup K 0 →+ 𝓀[K] :=
    { toFun a := IsLocalRing.residue 𝒪[K] ⟨_, hmem a⟩
      map_zero' := by
        rw [← map_zero (IsLocalRing.residue 𝒪[K])]
        rfl
      map_add' a b := by
        rw [← map_add]
        rfl }
  have hker : f.ker ≤ A.addSubgroupOf (poleSubgroup K 0) := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha
    have h1 := (IsLocalRing.residue_eq_zero_iff _).1 ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h1
    obtain ⟨b, -, hb⟩ := exists_pow_sub_eq_of_valuation_lt_one K p h1
    exact ⟨b, hb⟩
  have hfin : A.relIndex (poleSubgroup K 0) ≠ 0 := by
    have : f.ker.index ≠ 0 := by
      rw [AddSubgroup.index_ker]
      exact Nat.card_pos.ne'
    exact (Nat.pos_of_dvd_of_pos (AddSubgroup.index_dvd_of_le hker) (Nat.pos_of_ne_zero this)).ne'
  refine ⟨?_, hfin⟩
  -- some `c ∈ 𝒪_K` is not in `℘(K)`: lift an element of `𝓀_K ∖ ℘(𝓀_K)` (`℘` is not injective
  -- on the finite field `𝓀_K`, so not surjective)
  obtain ⟨c, hc⟩ : ∃ c : 𝓀[K], ∀ d : 𝓀[K], d ^ p - d ≠ c := by
    by_contra! h
    have hinj := Finite.injective_iff_surjective.2 fun c => h c
    exact zero_ne_one (@hinj 0 1 (by simp [zero_pow (Fact.out : p.Prime).ne_zero]))
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c
  have hc0 : (c : K) ∈ poleSubgroup K 0 := by
    rw [mem_poleSubgroup, Nat.cast_zero, neg_zero, zpow_zero]
    exact (Valuation.mem_integer_iff _ _).1 c.2
  have hcA : (c : K) ∉ A := by
    rintro ⟨b, hb⟩
    have hb' : b ^ p - b = c := hb
    have hb1 : valuation K b ≤ 1 := by
      by_contra! hb1
      have hlt : valuation K b < valuation K (b ^ p) := by
        rw [map_pow]
        exact lt_self_pow₀ hb1 hp1
      have h2 := (valuation K).map_sub_eq_of_lt_left hlt
      rw [hb', map_pow] at h2
      have h3 : valuation K (c : K) ≤ 1 := c.2
      rw [h2] at h3
      exact absurd h3 (not_le.2 (one_lt_pow₀ hb1 (Fact.out : p.Prime).ne_zero))
    apply hc (IsLocalRing.residue 𝒪[K] ⟨b, hb1⟩)
    rw [← map_pow, ← map_sub]
    congr 1
    exact Subtype.ext (by simpa using hb')
  -- the class of `c` in `V_0 / (V_0 ∩ ℘(K))` has order `p`
  have : Finite (poleSubgroup K 0 ⧸ A.addSubgroupOf (poleSubgroup K 0)) :=
    Nat.finite_of_card_ne_zero hfin
  have hq : (QuotientAddGroup.mk ⟨c, hc0⟩ : poleSubgroup K 0 ⧸ A.addSubgroupOf _) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact hcA
  have hpq : p • (QuotientAddGroup.mk ⟨c, hc0⟩ : poleSubgroup K 0 ⧸ A.addSubgroupOf _) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    have : ((p • (⟨c, hc0⟩ : poleSubgroup K 0) : poleSubgroup K 0) : K) = 0 := by
      simp [nsmul_eq_mul, CharP.cast_eq_zero]
    rw [this]
    exact zero_mem _
  rw [← addOrderOf_eq_prime hpq hq]
  exact addOrderOf_le_card

/-- If `p ∤ k + 1`, then `𝓂_K^{-k-1} ∩ ℘(K) ≤ 𝓂_K^{-k}`: if `v(b) > 1`, then
`v(℘(b)) = v(b)ᵖ = v(π)^{p m}` with `p m ≠ -(k + 1)`. -/
-- blueprint: thm:artin-schreier-counting
theorem artinSchreierRange_inf_poleSubgroup_succ_le (k : ℕ) (hk : ¬ p ∣ k + 1) :
    artinSchreierRange K p ⊓ poleSubgroup K (k + 1) ≤ poleSubgroup K k := by
  intro y hy
  obtain ⟨hyA, hyV⟩ := AddSubgroup.mem_inf.1 hy
  obtain ⟨b, rfl⟩ := (mem_artinSchreierRange K p).1 hyA
  rw [mem_poleSubgroup] at hyV ⊢
  have hγ0 := valuation_uniformizerUnit_pos K
  have hγ1 := valuation_uniformizerUnit_lt_one K
  have hp1 := (Fact.out : p.Prime).one_lt
  by_cases hb1 : valuation K b ≤ 1
  · -- `v(b ^ p - b) ≤ 1 ≤ v(π)^{-k}`
    refine ((valuation K).map_sub _ _).trans (max_le ?_ hb1 |>.trans ?_)
    · rw [map_pow]
      exact pow_le_one₀ zero_le hb1
    · rw [← zpow_zero (valuation K (uniformizerUnit K : K)),
        zpow_le_zpow_iff_right_of_lt_one₀ hγ0 hγ1]
      omega
  · -- `v(b) = v(π)^m` with `m < 0`, so `v(b ^ p - b) = v(π)^{pm}` and `p m ≠ -(k + 1)`
    push Not at hb1
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hb1
    have hm := valuation_eq_zpow_addVal K (Units.mk0 b hb0)
    rw [Units.val_mk0] at hm
    have hlt : valuation K b < valuation K (b ^ p) := by
      rw [map_pow]
      exact lt_self_pow₀ hb1 hp1
    have hne : addVal K (Additive.ofMul (Units.mk0 b hb0)) * (p : ℤ) ≠ -((k + 1 : ℕ) : ℤ) := by
      intro h
      apply hk
      rw [← Int.natCast_dvd_natCast]
      exact ⟨-addVal K (Additive.ofMul (Units.mk0 b hb0)), by linear_combination h⟩
    rw [(valuation K).map_sub_eq_of_lt_left hlt, map_pow, hm, ← zpow_natCast, ← zpow_mul,
      zpow_le_zpow_iff_right_of_lt_one₀ hγ0 hγ1] at hyV ⊢
    generalize addVal K (Additive.ofMul (Units.mk0 b hb0)) * (p : ℤ) = t at hyV hne ⊢
    push_cast at hyV hne ⊢
    omega

omit [Fact p.Prime] [CharP K p] in
/-- `U_K^{(k+2)} Kˣᵖ ≤ U_K^{(k+1)} Kˣᵖ`. -/
-- blueprint: thm:artin-schreier-counting
theorem higherUnitGroup_sup_succ_le (k : ℕ) :
    higherUnitGroup K (k + 1 + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range ≤
      higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range :=
  sup_le_sup_right (higherUnitGroup_succ_le K (k + 1)) _

omit [Fact p.Prime] [CharP K p] in
/-- The unit side grows by at most `[𝓂_K^{-k-1} : 𝓂_K^{-k}]` from `k` to `k + 1`:
`a ↦ 1 + π^{2k+2} a` induces a surjection
`𝓂_K^{-k-1} / 𝓂_K^{-k} → U_K^{(k+1)} Kˣᵖ / U_K^{(k+2)} Kˣᵖ`. -/
-- blueprint: thm:artin-schreier-counting
theorem relIndex_higherUnitGroup_sup_le (k : ℕ) :
    (higherUnitGroup K (k + 1 + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range).relIndex
        (higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range) ≤
      (poleSubgroup K k).relIndex (poleSubgroup K (k + 1)) ∧
    (higherUnitGroup K (k + 1 + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range).relIndex
        (higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range) ≠ 0 := by
  set P := (powMonoidHom p : Kˣ →* Kˣ).range
  set B₀ := higherUnitGroup K (k + 1) ⊔ P
  set B₁ := higherUnitGroup K (k + 1 + 1) ⊔ P
  set π := (uniformizerUnit K : K)
  have hγ0 := valuation_uniformizerUnit_pos K
  have hγ1 := valuation_uniformizerUnit_lt_one K
  -- for `a ∈ V_{k+1}`, `x_a = 1 + π^{2k+2} a ∈ U_K^{(k+1)}`
  have hx (a : poleSubgroup K (k + 1)) :
      valuation K (π ^ (2 * k + 2) * a) ≤ valuation K π ^ (k + 1) := by
    have := valuation_pow_mul_le_of_mem_poleSubgroup K (by omega : k + 1 ≤ 2 * k + 2) a.2
    rwa [show 2 * k + 2 - (k + 1) = k + 1 by omega] at this
  have hx1 (a : poleSubgroup K (k + 1)) : valuation K (π ^ (2 * k + 2) * a) < 1 :=
    (hx a).trans_lt (pow_lt_one₀ hγ0.le hγ1 k.succ_ne_zero)
  let x (a : poleSubgroup K (k + 1)) : Kˣ :=
    Units.mk0 (1 + π ^ (2 * k + 2) * a) (one_add_ne_zero_of_valuation_lt_one K (hx1 a))
  have hxv (a : poleSubgroup K (k + 1)) : valuation K (x a : K) = 1 :=
    valuation_one_add_eq_one K (hx1 a)
  have hxU (a : poleSubgroup K (k + 1)) : x a ∈ higherUnitGroup K (k + 1) := by
    rw [mem_higherUnitGroup_iff K k.succ_ne_zero, Units.val_mk0, add_sub_cancel_left]
    exact hx a
  -- `B_{k+1}.relIndex B_k` is the size of the image `S` of `B_k` in `Kˣ / B_{k+1}`
  rw [← QuotientGroup.ker_mk' B₁, Subgroup.relIndex_ker]
  set S := B₀.map (QuotientGroup.mk' B₁)
  let g (a : poleSubgroup K (k + 1)) : S :=
    ⟨QuotientGroup.mk' B₁ (x a), Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left (hxU a))⟩
  -- `g` only depends on `a mod V_k`
  have hg (a b : poleSubgroup K (k + 1))
      (hab : -a + b ∈ (poleSubgroup K k).addSubgroupOf (poleSubgroup K (k + 1))) : g a = g b := by
    apply Subtype.ext
    simp only [g, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq]
    refine Subgroup.mem_sup_left ?_
    rw [mem_higherUnitGroup_iff K (by omega)]
    have hab' : (b : K) - a ∈ poleSubgroup K k := by
      rw [AddSubgroup.mem_addSubgroupOf] at hab
      simpa [neg_add_eq_sub] using hab
    have e : (((x a)⁻¹ * x b : Kˣ) : K) - 1 =
        π ^ (2 * k + 2) * ((b : K) - a) * ((x a : Kˣ) : K)⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, ← inv_mul_cancel₀ (x a).ne_zero, ← mul_sub]
      simp only [x, Units.val_mk0]
      ring
    rw [e, map_mul, map_inv₀, hxv, inv_one, mul_one]
    exact (valuation_pow_mul_le_of_mem_poleSubgroup K (by omega : k ≤ 2 * k + 2) hab').trans
      (pow_le_pow_of_le_one hγ0.le hγ1.le (by omega))
  -- `g` is onto: `u w ↦ [u] = g((u - 1) / π^{2k+2})` for `u ∈ U_K^{(k+1)}`, `w ∈ Kˣᵖ`
  have hgsurj : Function.Surjective g := by
    rintro ⟨_, z, hz, rfl⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Subgroup.mem_sup.1 hz
    have hu' := (mem_higherUnitGroup_iff K k.succ_ne_zero u).1 hu
    have hπ0 : π ^ (2 * k + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
    have ha : ((u : K) - 1) / π ^ (2 * k + 2) ∈ poleSubgroup K (k + 1) := by
      rw [mem_poleSubgroup, map_div₀, map_pow, div_le_iff₀ (pow_pos hγ0 _)]
      refine hu'.trans (le_of_eq ?_)
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hγ0.ne']
      congr 1
      push_cast
      ring
    refine ⟨⟨_, ha⟩, Subtype.ext ?_⟩
    simp only [g, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq]
    have hxa : x ⟨_, ha⟩ = u := Units.ext (by
      simp only [x, Units.val_mk0]
      rw [mul_div_cancel₀ _ hπ0]
      ring)
    rw [hxa, inv_mul_cancel_left]
    exact Subgroup.mem_sup_right hw
  -- so `S` is the image of the finite group `V_{k+1} / V_k`
  have hfin : Finite (poleSubgroup K (k + 1) ⧸
      (poleSubgroup K k).addSubgroupOf (poleSubgroup K (k + 1))) :=
    Nat.finite_of_card_ne_zero (relIndex_poleSubgroup_succ_ne_zero K k)
  let h : poleSubgroup K (k + 1) ⧸ (poleSubgroup K k).addSubgroupOf (poleSubgroup K (k + 1)) → S :=
    Quotient.lift g fun a b hab => hg a b (QuotientAddGroup.leftRel_apply.1 hab)
  have hhsurj : Function.Surjective h := by
    intro s
    obtain ⟨a, rfl⟩ := hgsurj s
    exact ⟨QuotientAddGroup.mk a, rfl⟩
  have : Finite S := Finite.of_surjective h hhsurj
  exact ⟨Nat.card_le_card_of_surjective h hhsurj, Nat.card_pos.ne'⟩

/-- If `p ∣ k + 1`, then `U_K^{(k+1)} ≤ U_K^{(k+2)} Kˣᵖ`: for `k + 1 = p j`,
`1 + π^{k+1} c ≡ (1 + π^j d)ᵖ mod 𝓂_K^{k+2}` with `c ≡ dᵖ mod 𝓂_K` (the residue field is
perfect). -/
-- blueprint: thm:artin-schreier-counting
theorem higherUnitGroup_sup_le_succ (k : ℕ) (hk : p ∣ k + 1) :
    higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range ≤
      higherUnitGroup K (k + 1 + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range := by
  refine sup_le (fun u hu => ?_) le_sup_right
  obtain ⟨j, hj⟩ := hk
  set π := (uniformizerUnit K : K)
  have hγ0 := valuation_uniformizerUnit_pos K
  have hγ1 := valuation_uniformizerUnit_lt_one K
  have hj0 : j ≠ 0 := by
    rintro rfl
    omega
  -- `u = 1 + π^{k+1} c` with `c ∈ 𝒪_K`, and `c ≡ dᵖ mod 𝓂_K`
  have hu' := (mem_higherUnitGroup_iff K k.succ_ne_zero u).1 hu
  set c : K := ((u : K) - 1) / π ^ (k + 1)
  have hπ0 : π ^ (k + 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hcu : (u : K) = 1 + π ^ (k + 1) * c := by
    rw [mul_div_cancel₀ _ hπ0]
    ring
  have hc : valuation K c ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos hγ0 _)]
    exact hu'
  obtain ⟨d, hd⟩ := exists_sub_pow_mem_maximalIdeal K p ⟨c, hc⟩
  -- `w = 1 + π^j d`, so `wᵖ = 1 + π^{k+1} dᵖ`
  have hw : valuation K (π ^ j * d) < 1 := by
    rw [valuation_uniformizerUnit_pow_mul]
    exact (mul_le_of_le_one_right' d.2).trans_lt (pow_lt_one₀ hγ0.le hγ1 hj0)
  have hwv : valuation K (1 + π ^ j * d) = 1 := by
    rw [(valuation K).map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  have hw0 : 1 + π ^ j * (d : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hwv
    exact zero_ne_one hwv
  set w : Kˣ := Units.mk0 _ hw0
  have hwp : ((w ^ p : Kˣ) : K) = 1 + π ^ (k + 1) * (d : K) ^ p := by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, add_pow_char, one_pow, mul_pow, ← pow_mul, hj,
      mul_comm j p]
  -- `u w⁻ᵖ ∈ U_K^{(k+2)}`
  have hU : u * (w ^ p)⁻¹ ∈ higherUnitGroup K (k + 1 + 1) := by
    rw [mem_higherUnitGroup_iff K (by omega)]
    have hwpv : valuation K ((w ^ p : Kˣ) : K) = 1 := by
      rw [Units.val_pow_eq_pow_val, map_pow, Units.val_mk0, hwv, one_pow]
    have : ((u * (w ^ p)⁻¹ : Kˣ) : K) - 1 =
        π ^ (k + 1) * (c - (d : K) ^ p) * ((w ^ p : Kˣ) : K)⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, ← mul_inv_cancel₀ (w ^ p).ne_zero, ← sub_mul,
        hcu, hwp]
      ring
    rw [this, map_mul, map_inv₀, hwpv, inv_one, mul_one, valuation_uniformizerUnit_pow_mul,
      pow_succ _ (k + 1)]
    refine (mul_le_mul_iff_right₀ (pow_pos hγ0 _)).2
      ((valuation_lt_one_iff_le_valuation_uniformizerUnit K _).1 ?_)
    have h1 := hd
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h1
    simpa using h1
  have := mul_mem (Subgroup.mem_sup_left hU)
    (Subgroup.mem_sup_right (MonoidHom.mem_range.2 ⟨w, rfl⟩ :
      w ^ p ∈ (powMonoidHom p : Kˣ →* Kˣ).range))
  rwa [inv_mul_cancel_right] at this

/-- `𝒪_Kˣ ≤ U_K^{(1)} Kˣᵖ`: a unit is congruent to a `p`-th power modulo `𝓂_K` (the residue field
is perfect). -/
-- blueprint: thm:artin-schreier-counting
theorem units_map_mem_higherUnitGroup_one_sup (u : 𝒪[K]ˣ) :
    Units.map (𝒪[K].subtype : 𝒪[K] →* K) u ∈
      higherUnitGroup K 1 ⊔ (powMonoidHom p : Kˣ →* Kˣ).range := by
  obtain ⟨d, hd⟩ := exists_sub_pow_mem_maximalIdeal K p (u : 𝒪[K])
  -- `d` is a unit, as `u` is
  have hdu : IsUnit d := by
    by_contra h
    have hd' : d ∈ 𝓂[K] := (IsLocalRing.mem_maximalIdeal _).2 h
    have hu : (u : 𝒪[K]) ∈ 𝓂[K] := by
      have := Ideal.add_mem _ hd (Ideal.pow_mem_of_mem _ hd' p (Fact.out : p.Prime).pos)
      rwa [sub_add_cancel] at this
    exact (IsLocalRing.mem_maximalIdeal _).1 hu u.isUnit
  set D : Kˣ := Units.map (𝒪[K].subtype : 𝒪[K] →* K) hdu.unit
  set U : Kˣ := Units.map (𝒪[K].subtype : 𝒪[K] →* K) u
  have hDv : valuation K (D : K) = 1 := (Valuation.integer.integers _).valuation_unit hdu.unit
  -- `u D⁻ᵖ ≡ 1 mod 𝓂_K`
  have hU : U * (D ^ p)⁻¹ ∈ higherUnitGroup K 1 := by
    rw [mem_higherUnitGroup_iff K one_ne_zero, pow_one]
    have : ((U * (D ^ p)⁻¹ : Kˣ) : K) - 1 =
        (((u : 𝒪[K]) - d ^ p : 𝒪[K]) : K) * ((D ^ p : Kˣ) : K)⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, ← mul_inv_cancel₀ (D ^ p).ne_zero, ← sub_mul]
      simp [U, D]
    rw [this, map_mul, map_inv₀, Units.val_pow_eq_pow_val, map_pow, hDv, one_pow, inv_one, mul_one]
    refine (valuation_lt_one_iff_le_valuation_uniformizerUnit K _).1 ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hd
    exact hd
  have := mul_mem (Subgroup.mem_sup_left hU)
    (Subgroup.mem_sup_right (MonoidHom.mem_range.2 ⟨D, rfl⟩ :
      D ^ p ∈ (powMonoidHom p : Kˣ →* Kˣ).range))
  rwa [inv_mul_cancel_right] at this

/-- The base case on the unit side: `[Kˣ : U_K^{(1)} Kˣᵖ] ≤ p`, as `U_K^{(1)} Kˣᵖ` contains the
kernel of `Kˣ → ℤ/p`, `x ↦ v_K(x) mod p`. -/
-- blueprint: thm:artin-schreier-counting
theorem index_higherUnitGroup_one_sup_le :
    (higherUnitGroup K 1 ⊔ (powMonoidHom p : Kˣ →* Kˣ).range).index ≤ p ∧
      (higherUnitGroup K 1 ⊔ (powMonoidHom p : Kˣ →* Kˣ).range).index ≠ 0 := by
  set B := higherUnitGroup K 1 ⊔ (powMonoidHom p : Kˣ →* Kˣ).range
  -- `B` contains the kernel of `Kˣ → ℤ/p`, `x ↦ v_K(x) mod p`
  let φ : Kˣ →* Multiplicative (ZMod p) :=
    AddMonoidHom.toMultiplicativeRight ((Int.castAddHom (ZMod p)).comp (addVal K))
  have hle : φ.ker ≤ B := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    obtain ⟨q, hq⟩ : (p : ℤ) ∣ addVal K (Additive.ofMul x) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [φ] using hx
    -- `x = u (πᵠ)ᵖ` with `u ∈ 𝒪_Kˣ`
    have h : Additive.ofMul (x * ((uniformizerUnit K ^ q) ^ p)⁻¹) ∈ (addVal K).ker := by
      rw [AddMonoidHom.mem_ker, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_pow, map_nsmul,
        ofMul_zpow, map_zsmul, addVal_uniformizerUnit, hq]
      simp [mul_comm]
    rw [ker_addVal] at h
    obtain ⟨u, hu⟩ := h
    rw [toMul_ofMul] at hu
    have := mul_mem (units_map_mem_higherUnitGroup_one_sup K p u)
      (Subgroup.mem_sup_right (MonoidHom.mem_range.2 ⟨uniformizerUnit K ^ q, rfl⟩ :
        (uniformizerUnit K ^ q) ^ p ∈ (powMonoidHom p : Kˣ →* Kˣ).range))
    rwa [hu, inv_mul_cancel_right] at this
  have hφ : φ.ker.index ≤ p := by
    rw [Subgroup.index_ker]
    calc Nat.card φ.range ≤ Nat.card (Multiplicative (ZMod p)) := Subgroup.card_le_card_group _
      _ = p := by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hφ0 : φ.ker.index ≠ 0 := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  have hdvd := Subgroup.index_dvd_of_le hle
  exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hφ0) hdvd).trans hφ,
    (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hφ0)).ne'⟩

/-- **Counting.** `[Kˣ : U_K^{(k+1)} Kˣᵖ]` is finite and at most `[𝓂_K^{-k} : 𝓂_K^{-k} ∩ ℘(K)]`.
Induction on `k`: both sides grow by `[𝓂_K^{-k-1} : 𝓂_K^{-k}]` (at most, resp. exactly) if
`p ∤ k + 1`, and the unit side does not grow if `p ∣ k + 1`. -/
-- blueprint: thm:artin-schreier-counting
theorem index_higherUnitGroup_sup_le (k : ℕ) :
    (higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range).index ≠ 0 ∧
      (higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range).index ≤
        (artinSchreierRange K p).relIndex (poleSubgroup K k) := by
  set A := artinSchreierRange K p
  let B (k : ℕ) := higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range
  suffices ∀ k, (B k).index ≠ 0 ∧ (B k).index ≤ A.relIndex (poleSubgroup K k) ∧
      A.relIndex (poleSubgroup K k) ≠ 0 from ⟨(this k).1, (this k).2.1⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨h1, h2⟩ := index_higherUnitGroup_one_sup_le K p
    obtain ⟨h3, h4⟩ := le_relIndex_artinSchreierRange_poleSubgroup_zero K p
    exact ⟨h2, h1.trans h3, h4⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hV := poleSubgroup_le_succ K k
    have hVfin := relIndex_poleSubgroup_succ_ne_zero K k
    -- `[V_{k+1} : V_k ∩ ℘(K)] = [V_k : V_k ∩ ℘(K)] [V_{k+1} : V_k]`
    have hmul : (A ⊓ poleSubgroup K k).relIndex (poleSubgroup K (k + 1)) =
        A.relIndex (poleSubgroup K k) * (poleSubgroup K k).relIndex (poleSubgroup K (k + 1)) := by
      rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ inf_le_right hV,
        AddSubgroup.inf_relIndex_right]
    have hAfin : A.relIndex (poleSubgroup K (k + 1)) ≠ 0 := by
      have hdvd : A.relIndex (poleSubgroup K (k + 1)) ∣
          (A ⊓ poleSubgroup K k).relIndex (poleSubgroup K (k + 1)) := by
        rw [← AddSubgroup.inf_relIndex_right A (poleSubgroup K (k + 1))]
        exact AddSubgroup.relIndex_dvd_of_le_left _ (inf_le_inf_left _ hV)
      exact fun h0 => mul_ne_zero ih3 hVfin (hmul ▸ Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
    have hB : B (k + 1) ≤ B k := higherUnitGroup_sup_succ_le K p k
    obtain ⟨hBle, hBfin⟩ := relIndex_higherUnitGroup_sup_le K p k
    have hBmul : (B (k + 1)).index = (B (k + 1)).relIndex (B k) * (B k).index :=
      (Subgroup.relIndex_mul_index hB).symm
    refine ⟨hBmul ▸ mul_ne_zero hBfin ih1, ?_, hAfin⟩
    by_cases hk : p ∣ k + 1
    · -- `B_{k+1} = B_k`
      rw [le_antisymm hB (higherUnitGroup_sup_le_succ K p k hk)]
      exact ih2.trans (AddSubgroup.relIndex_le_of_le_right hV hAfin)
    · -- `V_{k+1} ∩ ℘(K) = V_k ∩ ℘(K)`
      have hAeq : A ⊓ poleSubgroup K (k + 1) = A ⊓ poleSubgroup K k :=
        le_antisymm (le_inf inf_le_left (artinSchreierRange_inf_poleSubgroup_succ_le K p k hk))
          (inf_le_inf_left _ hV)
      rw [hBmul, ← AddSubgroup.inf_relIndex_right A (poleSubgroup K (k + 1)), hAeq, hmul,
        mul_comm]
      exact Nat.mul_le_mul ih2 hBle

end CharP

end LocalField
