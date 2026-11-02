# local-class-field-theory — technical debt: playbook, field notes, and log

**Status: living document.** This file records *how we work and what we have learned*. It does
**not** track current state — [`dashboard/SUMMARY.md`](dashboard/SUMMARY.md) is the single live
tracker, and it is generated.

This repository builds **local class field theory** by the cohomological
(Neukirch–Schmidt–Wingberg) route on top of the abstract class-formation machinery proved
sorry-free in [`CFT_clean`](https://github.com/mathlib-initiative/CFT_clean). The debt discipline
here is inherited from CFT_clean — but CFT_clean paid its debt down *after the fact*, as a
clean-up campaign over a verbatim port. This repo is **greenfield**: we author blueprint-first and
catch debt **at introduction**. The advantage is real; §I.3 is where we spend it.

| part | what it is | how it changes |
|---|---|---|
| **I. Playbook** | how we handle technical debt here | *curated* — sharpen rules in place, don't append |
| **II. Field notes** | Lean/Mathlib techniques that cost us something to learn | grouped by topic; add where it fits |
| **III. Log** | what we actually did — every removal attempt, every failure | *append-only*, newest last |
| **IV. Mathlib TODOs** | the Mathlib changes this repo wants: the exact change, where it goes, what it retires here | *curated* — update an entry when its PR opens or lands |

**Division of labour — one source of truth per kind of fact.**

| question | answered by | kind |
|---|---|---|
| *Where are we? How many of each debt remain?* | **[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md)** (`index.html` is its twin) | **generated** by `python3 dashboard/generate.py` |
| *Why does this particular flag exist, and is it removable?* | `dashboard/annotations.json` | hand-curated, keyed `module::marker::decl` (survives line drift) |
| *How do we work? What have we learned? What went wrong before?* | **this file** | hand-written |
| *Which Mathlib PRs do we want, and what goes in each?* | **this file, Part IV** | hand-written, dated |

**Never hand-copy a generated number into this file** — with one controlled exception, the
reviewer-maintained *mirror table* just below. CFT_clean learned this the hard way: a
hand-maintained count drifted from the real tree within a day. Counts live in the dashboard;
prose here cites "the dashboard", never a figure. The mirror table is re-synced by the reviewer on
**every** review (regenerate, then copy), carries the commit it was synced at, and loses to
`dashboard/SUMMARY.md` on any disagreement.

### Dashboard mirror (synced at review; `dashboard/SUMMARY.md` wins)

*Last synced: 2026-11-02 by the lcft-u16 worker at the merge of `main@b4b7b7b` (through lcft-u31,
lcft-u13 revision 1, lcft-u43 and lcft-u10 revision 1) into the lcft-u16 branch `0711eb5` (the
reviewer's ledger commit on `b52c814`), to be re-verified by the reviewer. It replaces two
reviewer syncs; what each review records is kept below: the lcft-u10 revision 1 post-merge
re-review of `c846381`, on `main` (it keeps the lcft-u13 revision 1 post-merge re-review of
`72267ee` and the lcft-u10 review of `53a6eb0`), and the lcft-u16 review of `b52c814`, on this
branch (the lcft-u16 retirement and the re-classification of `frobenius_restrict` as an idiomatic
closer: the *Settled at the lcft-u16 review* paragraph, the open-items list, `annotations.json`;
the corrected lcft-15 `simp only` bullet and the lcft-u16 lessons in Part II). `main`'s ledger
was no longer `b65f9a6`'s, so this file was not taken whole; as the lcft-u16 entry's merge note
says, both sides' additions are kept. Git's merge (base `3be5401`) left twelve conflict regions
here; merged three-way against `b65f9a6`, the ledger the lcft-u16 review was written on, six
remain (this header and the soft row of the table, the open-items list, the note on the sites
outside `InvariantMap.Order` and the `exists_pow…`/`moduleFinite_integer` items under it, the
`InvariantMap.Order` items), resolved by keeping both sides, with the figures re-taken on the
merged tree. Per Part I §3 item 4, three positional references of the lcft-u16 text ("the settled
paragraph above", with four *Settled* paragraphs now above) cite *Settled at the lcft-u16 review*
by title instead. The lcft-u16 entry of Part III stays where git put it, after the lcft-u14 entry
(its predecessor by review time), so unchanged lines separate it from `main`'s insertions and
from the end of Part III; the lcft-u31 entry, whose *Placement* line says it reads after lcft-u14
on `main`, now reads after lcft-u16. One overlap for the reviewer: the lcft-u16 bullet of Part II
(*Soft debt*) calls the `simp only [rfl lemma]` relocation measured "here for the first time",
but lcft-u13's bullet *A `simp only` of `:= rfl` lemmas is a `change` in disguise*, above it,
measured the same mechanism first, on a parallel branch; both are kept verbatim. The generated
`SUMMARY.md` was regenerated, not hand-merged; the Lean files merged cleanly, and
`annotations.json` is `main`'s file with the branch's two edits (the `exists_pow…` key deleted,
`frobenius_restrict` re-classified); its one textual conflict, both sides' deletions of adjacent
keys, was resolved by keeping all three deletions. **Census 0, baseline 0** (sorry-free since
lcft-96). Soft 14 = 15 on `main@b4b7b7b` − 1 (lcft-u16: Unramified.Basic 2 → 1); strict 0. The
site↔key audit (the generator's `RE_CHANGE` + `nearest_decl` + `load_annotations`) on the merged
tree: 14 soft sites under 9 keys in 6 files, no unannotated site, no orphan key, 4
`removable:false` keys covering 5 sites, no strict site. Every row below was re-checked against
the regenerated `SUMMARY.md`; modules scanned: 22. CFT_clean's ledger is unchanged since the last
sync (commit `9e25e90e9`, mtime 2026-10-30 09:37); its marker classes are the ones mirrored here.
Unscanned items are unchanged.*

| class | open | files | per-module breakdown | annotated not-removable |
|---|---:|---:|---|---:|
| sorries (frontier) | 0 | 0 | — (frontier closed at lcft-96, `43f5195`) | n/a |
| respectTransparency | 0 | 0 | — | 0 |
| maxHeartbeats | 0 | 0 | — | 0 |
| maxRecDepth | 0 | 0 | — | 0 |
| set_option (other) | 0 | 0 | — | 0 |
| erw | 0 | 0 | — | 0 |
| native_decide (**banned**) | 0 | 0 | — | — |
| seam (`implicit_reducible` / `local instance` / `local irreducible`) | 0 | 0 | — | 0 |
| **total (strict)** | **0** | **0** | — | 0 |
| change / convert *(soft)* | 14 | 6 | InvariantMap.Order 4 · UnitsCohomology.Basic 5 · Foundations.Layers 1 · GroupCohomology.Galois 2 · Unramified.Basic 1 · Unramified.MaximalUnramified 1 | 5 sites under 4 keys (idiomatic `convert` closers: InvariantMap.Order 4 under 3 keys, Unramified.Basic 1) |

**Re-classified at the lcft-u0 review (`cabbed4`).** The Track A tasks (lcft-u10..u17) retire a
soft site only through a named lemma, and treat a term that typechecks only because unification
unfolds the same definition at default transparency as a *relocation* (hidden debt, Part I §2.4),
not a removal. The reviewer agrees (CFT_clean Part II §8 and §20 draw the same line for flags) and
re-reads the recorded replacements in the list below accordingly:
- *Relocations, no longer requested as they stand (10 sites under 6 keys):*
  `Foundations.Layers::change::isGalois_fixedField_of_normal` (lcft-u11; Mathlib's
  `IntermediateField.coe_fixingSubgroupEquiv_symm_apply` exists at the pin and is the named lemma
  to try), `GroupCohomology.Galois::change::FiniteField.tateTrivial_units` (2; lcft-u12),
  `UnitsCohomology.Basic::change::IsUnramified.unitsFiltrationGradedSuccIso` (3; lcft-u15),
  `UnitsCohomology.Basic::change::IsUnramified.norm_units_surjective` (2; lcft-u15),
  `Unramified.Basic::convert::frobenius_restrict` (lcft-u16; the `Eq.subst (motive := …)` form is
  `convert` written by hand), and
  `InvariantMap.Unramified::change::_root_.groupCohomology.map_id_zsmul_apply` (lcft-u14;
  already not requested).
- *Genuine named-lemma replacements (6 sites under 6 keys):* `moduleFinite_integer` (lcft-u10),
  `layerIndex_eq_finrank` and `isDiscrete_unitsRep` (lcft-u11; the second stays not requested until
  `MulAction.stabilizer_units_eq` makes it shorter), `exists_tateTrivial_unitsSubgroup` (lcft-u13,
  through `Subrepresentation.subquotient_apply_mk`; **retired** in `bae8064`, but only with
  `simp -implicitDefEqProofs only`: the recorded plain `simp only` measured as a relocation, see
  the lcft-u13 item below),
  `IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete` (lcft-u16),
  `exists_isSplittingField_finrank_eq` (lcft-u17).

Each key's `annotations.json` note now ends with this verdict and its owning task. The
"reviewer-verified" wording in the items below is kept as the record of what compiled.

**Measured at the lcft-u0 revision 1 re-review (`8ccb064`).** The worker took the minimised
seam row of every Prop-typed touched declaration (CFT_clean `scripts/seamprobe.py`, `probe()`),
and the reviewer reproduced seven of the eleven exactly (all `captured`, `default-ok`); each key's
note now carries its row. Two readings change:
- `FiniteField.tateTrivial_units`: the relocation verdict above rested on the note's account that
  unification unfolds "the `ConcreteCategory.hom (ModuleCat.ofHom …)` wrapper". The minimised row
  (37 constants) holds none of `ConcreteCategory.hom`, `ModuleCat.ofHom`, `ModuleCat.Hom.hom`
  (the first is only in the 87-constant superset row). It does hold `Rep.norm`,
  `Representation.norm` and `Rep.applyAsHom`, the plain definitions of the norm and action maps
  that the two `change`s restate. So the load-bearing crossing is those maps' unfolding, not the
  wrapper: the verdict stands in substance, on the corrected account. lcft-u12 measures the
  recorded `.trans` forms with the probe before discarding them.
- `moduleFinite_integer` and `layerIndex_eq_finrank`: the constants their `change`s unfold are
  absent from the minimised rows (`layerIndex` is `implicit_reducible` in CFT_clean), and no
  constant of the rows belongs to those steps. So the rows show no default-transparency crossing
  at either `change`, and their retirements need only an after-row that gains no constant.

**Settled at the lcft-u10 review (`53a6eb0`).** This settles `moduleFinite_integer` of the lists
above: a genuine named-lemma retirement, as classified, and the prediction of *Measured at the
lcft-u0 revision 1 re-review* held. The reviewer took both minimised rows with
`seamprobe.probe()` (`captured: true`, `default-ok`): the before-row on a `/tmp` export of
`main@3be5401`, the after-row on the branch. Both are FAIL with the same four needs in the same
order (`Finsupp.onFinset`, `Finsupp.zipWith`, `Function.Injective`, `Finsupp.mapRange`), and
none of the subring-product coercion's constants is in either. **Retired.**

**Settled at the lcft-u11 review (`0a06af7`).** This settles the three `Foundations.Layers` keys
of the lists above. The reviewer took every row with `seamprobe.probe()` (minimised, `captured:
true`, `default-ok`): the before-rows on a `/tmp` export of `main@3be5401` (never measured by a
reviewer before), the after-rows on the branch. All reproduce the worker's rows exactly.
- `layerIndex_eq_finrank`: genuine, as classified. `rw [layerIndex]` (the equation lemma of
  CFT_clean's `implicit_reducible` `layerIndex`) replaces the `change`. Row before = after:
  `Subalgebra.inclusion`, `IntermediateField.inclusion`, which the worker attributes to the
  untouched lcft-u33 scalar-tower `rfl`. **Retired.**
- `isGalois_fixedField_of_normal`: the relocation verdict also held for the named lemma it
  pointed to. Swapping the `change` for `rw [coe_fixingSubgroupEquiv_symm_apply, …]` compiles,
  but its row is identical to the before-row (15 needs, reviewer-reproduced). The worker
  restructured the step through the *forward* lemma `coe_fixingSubgroupEquiv_apply`, and the row
  went from 15 needs to 8: `IntermediateField.fixingSubgroupEquiv`, `MulEquiv.symm` and
  `AlgEquiv.restrictScalars` are gone, and only `Function.Surjective` is new. **Retired.** Lesson
  in Part II (*Soft debt*, the named-lemma bullet).
- `isDiscrete_unitsRep`: the "genuine" classification is withdrawn. Every measured route,
  `MulAction.stabilizer_units_eq` included, still crosses the `Rep.ofAlgebraAutOnUnits` carrier
  (Part II, *`Additive`/`Rep` carriers*). **Kept**, `removable:true`; no owning task.

**Settled at the lcft-u14 review (`f18cfc0`).** This settles the `InvariantMap.Unramified` key
of the relocation list above (`map_id_zsmul_apply`, "already not requested"): the relocation
verdict was about the recorded two-`have` form, and the root fix it pointed to is a genuine
removal. The reviewer took both rows with `seamprobe.probe()` (minimised, `captured: true`,
`default-ok`) on a `/tmp` copy of the built branch, with the old and the new proof declared side
by side under fresh names, and took the in-tree row of the new proof. All three reproduce the
worker's rows and the lcft-u0 revision 1 before-row exactly.
- `groupCohomology.map_id_zsmul_apply`: the `change` to `homologyFunctor ∘ cochainsFunctor` and
  its four rewrites became `rw [← groupCohomology.functor_map, Functor.map_zsmul,
  CategoryTheory.Functor.map_id]` and the old closing `rfl`. Row before:
  `HomologicalComplex.homologyFunctor`, `groupCohomology`, `groupCohomology.cochainsFunctor`
  (the unfolding the `change` stated). After: `groupCohomology.functor` alone, the `obj` field
  of Mathlib's `@[simps]` functor (`functor_obj`, `rfl`), which the rewrite's motive crosses
  because `z : groupCohomology A i`. **Retired.** No instance was added: CFT_clean's
  `TateCohomology.groupCohomologyFunctor_additive` is already the `Additive` instance the route
  needs (Part II, *Soft debt*, the lcft-u14 bullet).

**Settled at the lcft-u16 review (`b52c814`).** This settles the two `Unramified.Basic` keys of
the lists above. The reviewer took every row with `seamprobe.probe()` (minimised, `captured:
true`, `default-ok`) on a `/tmp` copy of the built branch, with the old proofs, the worker's
alternatives and the isolated closers declared beside the tree under fresh names. All reproduce the
worker's rows and the lcft-u0 revision 1 before-rows exactly.
- `IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete`: genuine, as classified. `rw
  [← sub_add_sub_cancel (f (n + 1)) (f n) (f m)]` and `exact add_mem (…) ih` replace `have :=
  add_mem …; convert this using 1; ring`. Row before = after: `Nat.rawCast`, the numeral cast of
  the *other* `ring` (the untouched `h3` step). With that `ring` also replaced by `exact
  (sub_add_sub_cancel _ _ _).symm` (a scratch control) the row is `OK`. **Retired.**
- `frobenius_restrict`: **kept, re-classified idiomatic** (`removable:false, cause:idiomatic`; the
  reviewer's decision on the worker's measured request). The `convert h using 1` never crossed
  anything. Isolated as a lemma (hypothesis `h`, conclusion the goal), the old closer FAILs with
  the 9 constants of the unfolding of `τ` and of `h`'s `toAlgHom` (`MonoidHom.mk'`,
  `AlgEquiv.restrictNormalHom`, `AlgEquiv.restrictScalarsHom`, the `MulSemiringAction.to*` chain,
  `DistribMulAction.toAddEquiv`, `DistribSMul.toAddMonoidHom`), all crossed by its closing
  `exact`. The new closer (`rw [hq, MulSemiringAction.toAlgHom_apply] at h`, a `simp only` with
  the new `rfl` lemma `coe_smul_integer`, then `rw [hτ, AlgEquiv.restrictNormalHom,
  MonoidHom.mk'_apply, AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalarsHom_apply,
  AlgEquiv.restrictScalars_apply]`) is `OK`, under `convert` and under the hand-written `Eq.subst`
  alike. Full row 18 → 9 needs; the 9 left were in the before-row and come from steps outside
  the site. The only convert-free honest form (worker-measured: the element equality as a named
  `have`, both anonymous constructors spelled out) is twice as long. So the `convert` is a
  congruence closer whose side goal named lemmas close, the shape of the `InvariantMap.Order`
  closers. Lessons in Part II (*Soft debt*, the lcft-u16 bullet).

**Open debt items (`module::marker::decl`):** strict: none. Soft: fourteen sites under nine keys
(fifteen under ten until lcft-u16, sixteen under eleven until lcft-u10, seventeen under twelve
until lcft-u13, eighteen under thirteen until lcft-u14, twenty under fifteen until lcft-u11), all
annotated in `dashboard/annotations.json`. At `b06a82d` the reviewer checked every key against
the live marker: no site is unannotated and no key is orphaned. The lcft-72 worker re-ran the
same audit on the merged trees of `main@0123037` and `main@5686b7f`, and the reviewer re-ran it
independently on `19be492`, `709d3a1`, `7b44d1c` (lcft-80), `c2983f1` and `ff2b416` (lcft-90),
`bc942a0` and `814fbcc` (lcft-94), `dfa57af` and `4c7a877` (lcft-95), `43f5195` and `c8e4ca8`
(lcft-96), `cabbed4` (lcft-u0), `8ccb064` (lcft-u0 revision 1), `0a06af7` (lcft-u11),
`45ccece` (lcft-u13), `53a6eb0` (lcft-u10), `f18cfc0` (lcft-u14), `72267ee` (lcft-u13
revision 1, the merged tree of `main@4ecc80b`, which the lcft-u13 worker audited first),
`c846381` (lcft-u10 revision 1, the merged tree of `main@7dc5689`, which the lcft-u10 worker
audited first), and `b52c814` and the merge tree `5f9bb34` (lcft-u16). All runs got the same
result. The most recently retired items (lcft-u16, lcft-u10, lcft-u13, lcft-u14, lcft-u11,
lcft-93, lcft-72, lcft-91) are listed first:
- *Retired (lcft-u16 `09e05bc`; reviewer-confirmed at `b52c814`):*
  `LocalClassFieldTheory.Unramified.Basic::convert::_root_.IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete`
  (1 site). The annotation key is deleted; soft 20 → 19 on `b52c814`, 17 → 16 on the merge tree
  `5f9bb34` of `main@b65f9a6` (15 → 14 on the merge of `main@b4b7b7b`). The recorded replacement
  was applied verbatim: in the `Nat.le_induction` step of `hf'`,
  `rw [← sub_add_sub_cancel (f (n + 1)) (f n) (f m)]` and `exact add_mem (Ideal.pow_le_pow_right
  (by omega) (hf n)) ih` (one line shorter, no `ring`).
  - Rows (*Settled at the lcft-u16 review*, above): `Nat.rawCast` before and after, from the
    untouched `h3` `ring`.
  - `#print axioms` (reviewer, plain probe importing the root): `[propext, Classical.choice,
    Quot.sound]`.
  - In the same commit `Unramified.Basic::convert::frobenius_restrict` was kept and is now
    `removable:false, cause:idiomatic` (its item below).
- *Retired (lcft-u10 `6ace31c`; reviewer-confirmed at `53a6eb0`):*
  `LocalClassFieldTheory.Foundations.Basic::change::moduleFinite_integer` (1 site). The
  annotation key is deleted; soft 20 → 19 on `6ace31c` (16 → 15 on the merge of
  `main@7dc5689`).
  - In the `map_smul'` field, `change _ = (r : K) * (c * _)` is deleted and Mathlib's
    `Subring.coe_mul` is appended to the preceding `simp only`; the closing `ring` is unchanged.
  - Rows (*Settled at the lcft-u10 review*, above): before = after, and the constants the
    `change` unfolded (the `Mul ↥𝒪[K]` instance chain down to `SubsemiringClass.toCommSemiring`,
    then `Subtype.val`) are in neither.
    The unfolding is instance-level, below `.implicit`. Lesson in Part II (*Soft debt: `change`
    that does nothing, and `change` that unfolds an instance*).
  - `#print axioms LocalField.moduleFinite_integer` (reviewer, on the built branch and on the
    `main@3be5401` export): `[propext, Classical.choice, Quot.sound]`.
- *Retired (lcft-u13 `bae8064`; reviewer-confirmed at `45ccece`):*
  `LocalClassFieldTheory.InvariantMap.Order::change::exists_tateTrivial_unitsSubgroup` (1 site,
  lcft-52). The `change ψ ((F s).toRepresentation σ x) τ = ψ x (σ⁻¹ * τ)` after
  `Submodule.linearMap_qext`, in the `Rep.mkIso` compatibility, is now
  `simp -implicitDefEqProofs only [LinearMap.comp_apply, Submodule.mkQ_apply,
  Subrepresentation.subquotient_apply_mk, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
  Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk,
  TateCohomology.indRep_apply, Representation.trivial_apply]`, with a one-line comment on the
  option. The new `@[simp] theorem Subrepresentation.subquotient_apply_mk … := rfl` sits beside
  `subquotient` (the Part IV follow-up, now landed). The reviewer reproduced the minimised rows:
  58 needs before, `Subrepresentation.subquotient` among them; 28 after, a subset, without it.
  The two constants of the `change`'s own set that stay (`Submodule.subtype`,
  `LinearMap.codRestrict`) are carried by the definition of `F`, a step the edit does not touch
  (what-if runs, Part II). The recorded plain `simp only` (the `1ec9460` fix, rated a genuine
  named-lemma replacement at lcft-u0) gives the `change`'s row exactly: every `:= rfl` theorem
  is `@[defeq]` on this toolchain, so `simp` emits no proof and the goal is replaced through the
  same cast. Key deleted; soft 20 → 19 on `bae8064` (17 → 16 on the merge of `main@4ecc80b`).
  Lessons: Part II, *Soft debt*, the bullets *A `simp only` of `:= rfl` lemmas is a `change` in
  disguise* and *A constant of the site's set that stays in the after-row*; the log entries.
- *Retired (lcft-u14 `bfb68e0`; reviewer-confirmed at `f18cfc0`):*
  `LocalClassFieldTheory.InvariantMap.Unramified::change::_root_.groupCohomology.map_id_zsmul_apply`
  (1 site). The annotation key is deleted; soft 18 → 17 on the merged branch (20 → 19 on
  `bfb68e0`, before the lcft-u11 merge). `InvariantMap.Unramified` has no soft site left.
  - The five-line step (`change ((HomologicalComplex.homologyFunctor _ _ i).map
    ((groupCohomology.cochainsFunctor ℤ G).map (n • 𝟙 _))).hom z = _`, then `rw
    [Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zsmul,
    CategoryTheory.Functor.map_id]`) became the one line `rw [← groupCohomology.functor_map,
    Functor.map_zsmul, CategoryTheory.Functor.map_id]`; the closing `rfl` is unchanged.
  - Rows: *Settled at the lcft-u14 review* (above). No constant of the `change` is left in the
    minimised after-row, and the one gained constant is explained.
  - `#print axioms` (reviewer, plain probe importing the root) of it, of its users
    `LocalField.invUnramified_galoisUnitsMap` and `LocalField.normResidueMulEquiv_unramified`,
    and of CFT_clean's `TateCohomology.groupCohomologyFunctor_additive`: `[propext,
    Classical.choice, Quot.sound]`.
- *Retired (lcft-u11 `bdfa889`; reviewer-confirmed at `0a06af7`):*
  `LocalClassFieldTheory.Foundations.Layers::change::layerIndex_eq_finrank` and
  `…::isGalois_fixedField_of_normal` (1 site each). Both annotation keys are deleted; soft 20 → 18.
  - `layerIndex_eq_finrank`: `change (V : Subgroup G_K).relIndex U = _` became `rw [layerIndex]`;
    the rest of the proof is unchanged.
  - `isGalois_fixedField_of_normal`, the `IsGalois F_U L` step: `obtain ⟨σ, rfl⟩ :=
    (fixingSubgroupEquiv F_U).surjective σ` (the same for `τ`); `rw [← map_inv, ← map_mul,
    ← map_mul]`; `rw [IntermediateField.mem_fixingSubgroup_iff, coe_fixingSubgroupEquiv_apply] at
    hσ ⊢`; then normality of `V` in `U` closes it, as before. The two `let`s, `hτU`, `hfix`, `h`,
    `hinv` and the `AlgEquiv.mul_apply` simp are gone (the declaration is 8 lines shorter).
  - Rows (*Settled at the lcft-u11 review*, above): the constants the `change` unfolded are gone
    from the after-row. The only constant gained is `Function.Surjective`, a NOT-A-PI from
    applying `….surjective` in the `obtain`s. It is the same kind as the `Function.Injective` of
    `apply τ'.1.injective` that it replaces, and it sits on a Mathlib definition, which this repo
    does not count. Optional cure, measured: Part II, *Soft debt*.
  - `#print axioms` (reviewer, on the built branch) of both, of `isDiscrete_unitsRep`, and of the
    users `layerIndex_ne_zero`, `layerMulEquiv` and `layerCoeffUnitsHom`: `[propext,
    Classical.choice, Quot.sound]`. The probe's negative control fails.
- *Retired (lcft-93 revision `f184a36`; reviewer-confirmed on the merged tree `bc4c09c`):*
  `LocalClassFieldTheory.Reciprocity::change::brauerInv_injective` and `…::brauerInv_surjective`
  (1 site each, added in `8a64d3c`). The reviewer-verified fixes were applied verbatim: in
  `brauerInv_injective`,
  `replace hx := ZeroMemClass.coe_eq_zero.1 ((brauerLayerInv_apply K U y).symm.trans hx)` then
  `rw [map_eq_zero_iff _ (AddEquiv.injective _)] at hx`; in `brauerInv_surjective`,
  `refine (brauerInv_apply_layer K V _).trans ((brauerLayerInv_apply K V _).trans ?_)` before the
  existing `rw [Iso.inv_hom_id_apply, AddEquiv.apply_symm_apply]`. Both annotation keys are
  deleted. Both proofs are axiom-clean on the merged tree. The lesson, with the measured reason
  `rw` cannot do the same job, is in Part II (*Soft debt: `change` before a lemma application*).
- *Retired (lcft-72 revision `d37cb1d`):* `LocalClassFieldTheory.Compatibility::change::layerInv_inf` (1 site). After `apply Subtype.ext`,
  `change (layerInv K U W _ _ : QModZ) = (layerInv K U V hVU x : QModZ)` only unfolds the
  `ℚ/ℤ`-coercion of `cyclicIncl` (= `AddSubgroup.inclusion`) on the right-hand side. CFT_clean has
  `coe_cyclicMul` but no `coe_cyclicIncl`. **Reviewer-verified removable** (scratch copy of
  `Compatibility.lean`, `lake env lean`, no warnings, `#print axioms` on `layerInv_inf`/`layerInv_res`
  = `[propext, Classical.choice, Quot.sound]`): delete the `change` and open the chain with
  `rw [cyclicIncl, AddSubgroup.coe_inclusion, coe_layerInv, coe_layerInv,
  SeparableClosure.layerCohH2UnitsIso_inf K U V W hWV hVU x]`; `exact inv_inf _ _ _ _` is unchanged.
  Sent back (lcft-72 `request_changes`); applied verbatim in `d37cb1d`, annotation key deleted.
- *Retired (lcft-91 revision, `c8c57f9`):* `LocalClassFieldTheory.Reciprocity::change::normResidueMulEquiv`
  (1 site). In the surjectivity half, the `change` only unfolded the `let`-bound composite `rec_L`
  so that `rw [hι, hw, ModuleCat.inv_hom_apply]` could fire. The revision applied the
  reviewer-verified fix: `hrec` is stated directly in the unfolded form
  `(finiteRec _ _ (isClassModule_units K L) hγ).hom ((groupCohomology.H0Iso _).inv.hom (ι …)) =
  Additive.ofMul a`, and the closing `exact congrArg Additive.toMul hrec` absorbs the `let`.
  Annotation key deleted.

Earlier history of the soft sites (lcft-54's former transient site is retired, see the item after the
lcft-52 list). lcft-41's first submission (`e0f989f`) added five, all in `InvariantMap.Unramified`.
Its revision retired four of them (the first two items below); one is left open:
- *Retired (lcft-41 revision):* `…InvariantMap.Unramified::change::addVal_units_map_algebraMap_of_isUnramified` (3 sites:
  `change Φ m = _` after `set Φ := (addVal N).comp …`, and `change addVal N _ = 0` /
  `change addVal N _ = _` in `hu`/`hπ` to unfold `Φ` again). **Reviewer-verified removable**
  (scratch, lakefile options, no warnings, axiom-clean): drop `Φ`, state `hu`/`hπ` directly about
  `addVal N ((Units.map (algebraMap M N : M →* N)).toAdditive …)`, delete both inner `change`s,
  and open the final chain with `rw [hm, map_add, map_add, map_zsmul, map_zsmul, ← hu', hu, hπ, …]`.
  Sent back (lcft-41 `request_changes`); applied verbatim in the revision, annotation key deleted.
- *Retired (lcft-41 revision):* `…InvariantMap.Unramified::change::invUnramified_galoisUnitsMap` (1 site): the five-line
  `change` unfolds both `invUnramified` coercions to the composite. **Reviewer-verified removable**:
  add the `rfl` lemma `LocalField.coe_invUnramified_apply` (carried lcft-40 follow-up (b)) and replace
  the `change` with `rw [coe_invUnramified_apply, coe_invUnramified_apply]`; the rest of the `rw`
  chain is unchanged. Sent back; applied in the revision, annotation key deleted.
- `…InvariantMap.Unramified::change::_root_.groupCohomology.map_id_zsmul_apply` (1 site):
  unfolds the `abbrev` `groupCohomology.map` to `homologyFunctor ∘ cochainsFunctor` so the
  `Functor.map_zsmul` of two additive functors can fire. Removable, but the measured `change`-free
  form (two `have`s built from `Functor.map_zsmul … |>.trans (by rw [Functor.map_id]; rfl)`, then
  `rw [groupCohomology.map, h, h']; rfl`) is longer and no clearer. **Not requested**; the root fix
  is a Mathlib `(groupCohomology.functor k G n).Additive` instance (then `Functor.map_zsmul` applies
  directly to `functor_map`). Annotated `removable:true`.
  *Retired (lcft-u14 `bfb68e0`; reviewer-confirmed at `f18cfc0`) by that root fix:* the instance
  already existed in CFT_clean (`TateCohomology.groupCohomologyFunctor_additive`, in scope), so
  the step is `rw [← groupCohomology.functor_map, Functor.map_zsmul,
  CategoryTheory.Functor.map_id]; rfl`. Key deleted; see the retired list above.
- *Retired (lcft-40, `e0140c8`):* the three `LocalClassFieldTheory.InvariantMap.Unramified::change::*`
  sites (`mem_cyclicTarget_of_nsmul_eq_zero`, `nsmul_eq_zero_of_mem_cyclicTarget`,
  `invUnramified`). They were retired with the reviewer-verified `rw` unfoldings and the
  `congrArg … |>.trans` term (see the lcft-40 log entries), and their annotation keys are gone.

- *Retired (lcft-57 revision):* `LocalClassFieldTheory.InvariantMap.Basic::change::range_inf_unramifiedOfDegree_eq`
  (lcft-57, `b490152`; 1 site; retired in `b748467`, re-verified by the reviewer). In the closing order argument, `change Nat.card (LinearMap.range …) ≤ …`
  restated the `AddSubgroup.eq_of_le_of_card_ge` goal (stated on `Submodule.toAddSubgroup`) on the
  submodule carrier so that `rw [hcardL, hcardM]` fired. **Reviewer-verified removable**; sent back
  (lcft-57 `request_changes`) and applied verbatim in the revision: the term
  `((hcardL.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)).trans_eq hcardM.symm)` is passed
  directly (`exact` unifies the two carriers at default transparency). Annotation key deleted.

The fourteen outside `InvariantMap.Order` (ten keys: lcft-37's two
and lcft-35's three `UnitsCohomology.Basic` sites plus the nine inherited from `main` under eight
keys) are all removable, each with a reviewer-verified replacement. *Since lcft-u11 (`0a06af7`)
and lcft-u10 (`53a6eb0`) they are eleven under seven keys: the two retired `Foundations.Layers`
items and the retired `Foundations.Basic` item are marked below. Since lcft-u16 (`b52c814`) they
are ten under six: `exists_pow…` is retired, and `frobenius_restrict` is idiomatic, so nine under
five are removable (both marked below). The lcft-u0 re-classification above says which
replacements are relocations:*
- `LocalClassFieldTheory.UnitsCohomology.Basic::change::IsUnramified.norm_units_surjective`
  (lcft-37, `0737f65`; 2 sites). **Reviewer-verified removable** (scratch copy, `lake env lean`
  with the lakefile options, no warnings, proof still axiom-clean):
  - `hv`: `change σ.1 (algebraMap K L ↑↑u) = algebraMap K L ↑↑u` only unfolds the restricted
    `integerUnitsRep` action on `ofMul v`. Delete it and close with
    `exact σ.1.commutes ((u : 𝒪[K]) : K)`.
  - `change … at hw'`: restates `toMul (∑ d, A.ρ d w)` on the `Additive 𝒪[L]ˣ` carrier. A plain
    `rw [toMul_sum] at hw'` **fails**: the sum lives on the `Rep.res` carrier `↑A`, and the motive
    is not type-correct at implicit transparency. Replacement: prove the product identity on the
    `Additive` carrier first, `have hs := congrArg (fun x : 𝒪[L]ˣ => ((x : 𝒪[L]) : L))
    (toMul_sum Finset.univ fun g : (⊤ : Subgroup Gal(L/K)) => (Additive.ofMul (g.1 • w0) :
    Additive 𝒪[L]ˣ))`, `simp only [Units.coe_prod, toMul_ofMul] at hs`, `push_cast at hs`. Then,
    after `apply (algebraMap K L).injective; rw [Algebra.norm_eq_prod_automorphisms]`, finish with
    `exact (Fintype.prod_equiv Subgroup.topEquiv.symm.toEquiv _ _ fun σ => rfl).trans
    (hs.symm.trans hw')`. The carrier defeq is absorbed by `trans` at default transparency. This is
    the same pattern as `FiniteField.tateTrivial_units`.

  Re-verified by the reviewer on the merged tree `8584d58` (scratch copy, `lake env lean` with the
  lakefile options: no errors, no warnings, `#print axioms` = `[propext, Classical.choice,
  Quot.sound]`). In `hv` the whole `refine key _ _ ?_; change …; exact …` collapses to the single
  line `exact key _ _ (σ.1.commutes ((u : 𝒪[K]) : K))`. Open as a worker follow-up.
- `LocalClassFieldTheory.UnitsCohomology.Basic::change::IsUnramified.unitsFiltrationGradedSuccIso`
  (lcft-35, `2ce2add`; 3 sites). They are the kernel, action and residue-action goals of
  `subquotientEquivOfSurjective`. Each `change` restates `unitsFiltrationGradedSuccHom … x` as
  `unitsFiltrationGradedSuccFun … x`, or the subrepresentation action as `σ • ↑x`. A plain `rw`
  with an `_apply := rfl` lemma **fails**. The pinned `LinearMap` carries the
  `CommRing.toCommSemiring.toSemiring ℤ` instance path, but the hom is built over
  `Int.instSemiring`, so the instances do not match under `rw`'s keyed matching (instances
  transparency). **Reviewer-verified removable** (scratch copy, `lake env lean` with the lakefile
  options, no new warnings), because unification at default transparency gets through:
  - kernel:
    `refine (Iff.of_eq (congrArg (· = 0) (h.unitsFiltrationGradedSuccFun_eq K L x a ha))).trans ?_`,
    then `rw [Ideal.Quotient.eq_zero_iff_mem]`;
  - residue action: `exact (galResidueHom_apply_mk K L σ a).symm.trans (congrArg
    (galResidueHom K L σ) (h.unitsFiltrationGradedSuccFun_eq K L x a ha).symm)`;
  - action: `have e : σ • ↑(toMul x.1) - 1 = π ^ i * σ • a := by rw […]` then `exact e`. This one
    only moves the defeq into `exact`. The real fix is a `rfl` lemma for the action of
    `integerUnitsRep`/`Subrepresentation.toRepresentation` on the coerced unit.

  Open as a worker follow-up.
- `LocalClassFieldTheory.Unramified.Basic::convert::frobenius_restrict` (lcft-24, `a16597c`). The
  closing `convert h using 1` turns the goal `⟨algebraMap M N ↑(τ • x - x ^ q ^ f), _⟩ ∈ 𝓂[N]`
  into `h : Frob_{N/L} • ⟨algebraMap M N x, _⟩ - ⟨…⟩ ^ q ^ f ∈ 𝓂[N]`, leaving the element
  equality. Reviewer-verified (scratch copy of `Unramified/Basic.lean`, no warnings): replace
  `convert h using 1` and `apply Subtype.ext` with
  `refine Eq.subst (motive := (· ∈ 𝓂[N])) (Subtype.ext ?_) h`, keep `simp only […]` and
  `congr 1`, and close with
  `exact (AlgEquiv.restrictNormal_commutes ((frobenius L N).restrictScalars K) M (x : M)).symm`.
  Name the automorphism: with `_`, the `.symm` term elaborates before unification and fails to
  synthesize `Algebra L M`. Open as a worker follow-up.
  *Kept and re-classified idiomatic (lcft-u16 `09e05bc`; reviewer decision at `b52c814`):* the
  `Eq.subst` form above was not applied (it is `convert` by hand, and its row crosses three more
  constants). The closing `exact` of the side goal, where the crossing was, became named-lemma
  rewrites instead (`rw` for the `rfl` lemmas; `simp only` with them is a relocation, Part II).
  `removable:false, cause:idiomatic`; rows in *Settled at the lcft-u16 review*, above.
- `LocalClassFieldTheory.Unramified.MaximalUnramified::change::exists_isSplittingField_finrank_eq`
  (lcft-23, `e0cfa29`). In `hx : aeval x f = 0`, after `apply Subtype.ext`,
  `change (𝒪[L]).subtype (eval₂ (algebraMap 𝒪[K] 𝒪[L]) x f) = 0` only unfolds `aeval` and the
  subtype coercion so that `hom_eval₂` can fire. Reviewer-verified (scratch copy of
  `MaximalUnramified.lean`, no warnings beyond the five pre-existing `declaration uses 'sorry'`):
  hoist `hcomp` above `apply Subtype.ext` and replace the `change` + `rw` with
  `rw [aeval_def, ← Subring.coe_subtype, hom_eval₂, hcomp, ← eval₂_map, ← eval_map]`; the closing
  `exact hθF` is unchanged. Open as a worker follow-up.
- *Retired (lcft-u16 `09e05bc`, as recorded here):*
  `LocalClassFieldTheory.Unramified.Basic::convert::_root_.IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete`
  (lcft-21, `2c0c98f`). In the `Nat.le_induction` step of `hf'`,
  `have := add_mem ih (…); convert this using 1; ring` only reassociates the telescoping sum
  `(f n - f m) + (f (n+1) - f n) = f (n+1) - f m`. Reviewer-verified (scratch copy of
  `Unramified/Basic.lean`, no warnings with the lakefile's linter options): replace the three lines
  with `rw [← sub_add_sub_cancel (f (n + 1)) (f n) (f m)]` and
  `exact add_mem (Ideal.pow_le_pow_right (by omega) (hf n)) ih` (summands swapped so the
  identity is `sub_add_sub_cancel`, no `ring`). Applied verbatim in `09e05bc`; key deleted.
- *Retired (lcft-u10 `6ace31c`, as recorded here, with `Subring.coe_mul`):*
  `LocalClassFieldTheory.Foundations.Basic::change::moduleFinite_integer` (lcft-12, `6b7d5b3`). In
  `map_smul'`, `change _ = (r : K) * (c * _)` only unfolds the coercion of the subring product
  `↑(r * ⟨c * b.repr x i, _⟩)`. Reviewer-verified (scratch copy of `Basic.lean`, no warnings with
  the lakefile's linter options): delete the `change` and add `MulMemClass.coe_mul` (or
  `Subring.coe_mul`) to the preceding `simp only` list; the closing `ring` is unchanged.
- *Retired (lcft-u11 `bdfa889`, by a restructure, not by the replacement recorded here):*
  `LocalClassFieldTheory.Foundations.Layers::change::isGalois_fixedField_of_normal`. In the `hinv`
  step, `change x = τ (τ⁻¹ x)` only unfolds `τ'.1` back to `τ`. Replace it and the following
  `rw` with `exact (τ.apply_symm_apply x).symm`. (A relocation; see the retired list above.)
- *Retired (lcft-u11 `bdfa889`, as recorded here):*
  `LocalClassFieldTheory.Foundations.Layers::change::layerIndex_eq_finrank`. Here
  `change (V : Subgroup G_K).relIndex U = _` only unfolds `layerIndex`. Use `rw [layerIndex]`.
- `Foundations.Layers::convert::isDiscrete_unitsRep`: `convert stabilizer_isOpen_of_isIntegral …
  using 1` followed by `ext σ`. This identifies the stabiliser set `{g | (unitsRep K).ρ g a = a}`
  with the stabiliser of the field element `↑(toMul a)`. Soft, **removable**, accepted as is. The
  reviewer measured a convert-free replacement (scratch, compiles with no warnings): state the set
  equality `e : {g | (unitsRep K).ρ g a = a} = (MulAction.stabilizer Gal(Kˢᵉᵖ/K) ↑(toMul a) : Set _)`
  (`ext σ; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, MulAction.mem_stabilizer_iff]`, then the
  same two-direction term), then `rw [e]; exact stabilizer_isOpen_of_isIntegral …`. The group must be
  named explicitly in `MulAction.stabilizer` (with `_` the coercion to `Set` fails to elaborate). The
  replacement is two lines longer and no clearer, so it was not requested; the earlier claim that
  retirement needs a new Mathlib lemma is withdrawn. A Mathlib lemma
  `MulAction.stabilizer_units_eq` (unit vs. value stabiliser under `MulDistribMulAction`) would still
  make it a one-liner. Annotated `removable:true` in `annotations.json`.
  *Update (lcft-u11, measured; reviewer-confirmed at `0a06af7`):* kept. The one-liner does not
  exist, and the `e`-form above is a relocation: its row has the same 14 needs as the `convert`.
  **Where the difficulty lies:** Part II, *`Additive`/`Rep` carriers*, the lcft-u11 bullet.
- `LocalClassFieldTheory.GroupCohomology.Galois::change::FiniteField.tateTrivial_units` (2 sites,
  one per parity). Each `change` restates the last goal of the cyclic-complex step on the
  `Additive ℓˣ` carrier: `N (ofMul y) = ofMul x0` in the even case, `(σ - 1)(ofMul y) = ofMul x0`
  in the odd case. **Reviewer-verified removable at `43006c3`** (scratch copy, axiom-clean):
  even case `exact (LinearMap.sum_apply _ _ _).trans ((ofMul_prod _ _).symm.trans (congrArg
  Additive.ofMul hy))`; odd case `exact (ofMul_div ((σ : Gal(ℓ/k)) • y) y).symm.trans (congrArg
  Additive.ofMul hy)`. `rw`/`simp`/`dsimp` all stall at the `ConcreteCategory.hom (ModuleCat.ofHom
  …)` wrapper (three earlier retests), but `exact` unifies through it at default transparency.
  Open as a worker follow-up (Part II "Soft debt"; Part III `43006c3` entry).

The `InvariantMap.Order` items come from lcft-52 (after the `1ec9460` revision):
- `…::convert::NormalBasisLatticeBound.mul_sub_mem`, `…::inv_mem_normalBasisUnits`,
  `…::exists_normalBasisUnits_limit` (two): four `convert … using 1` + `ring` /
  `linear_combination` closers. They are the idiomatic Mathlib form and are annotated
  `removable:false, cause:idiomatic`. *Re-keyed `::change::` → `::convert::` by the reviewer at
  the lcft-72 revision-2 review.* The keys were written at the first lcft-52 review (`118e2a5`),
  when these declarations still mixed `change` and `convert`. `1ec9460` retired the `change`s,
  but the keys kept the `change` marker, so they matched no live site.
- *Since lcft-u16:* a fifth idiomatic closer, the first outside this module:
  `Unramified.Basic::convert::frobenius_restrict` (*Settled at the lcft-u16 review* and its
  item above).
- *Retired at lcft-u13 (`bae8064`):*
  `LocalClassFieldTheory.InvariantMap.Order::change::exists_tateTrivial_unitsSubgroup` (one):
  `change ψ ((F s).toRepresentation σ x) τ = ψ x (σ⁻¹ * τ)` in the `Rep.mkIso` compatibility.
  The `hsq` + plain `simp only` replacement recorded here compiled, but it was a relocation
  (measured at lcft-u13). The retirement uses `Subrepresentation.subquotient_apply_mk` and
  `simp -implicitDefEqProofs only` (the lcft-u13 item of the open-items list above). The module's
  only soft sites now are the four idiomatic `convert` closers.

- `LocalClassFieldTheory.InvariantMap.Order::change::natCard_H2_units_of_isCyclic` (lcft-54,
  `9e394be`; one site). In `hH1`, `change Nat.card (tateCohomology A ((1 : ℕ) : ℤ)) = 1` restates
  the degree `-1 + 2 * 1` produced by `tateCohomology_periodic_iso … (-1) 1` as `↑1` so that
  `rw` can match `tateCohomologyIsoGroupCohomology A 1`. **Reviewer-verified removable** (scratch
  copy, `lake env lean` with the lakefile options, only the pre-existing `thm:h2-card-dvd` sorry
  warning): compose the isos instead, and let `≪≫` check the degree defeq:
  `Nat.card_congr (e1.symm ≪≫ TateCohomology.tateCohomologyIsoGroupCohomology A 1).toLinearEquiv.toEquiv |>.trans (Nat.card_unique (α := groupCohomology.H1 A))`.
  The same move retires the `rw … ; rfl` in `hH2`:
  `(Nat.card_congr (e2.symm ≪≫ TateCohomology.tateCohomologyIsoGroupCohomology A 2).toLinearEquiv.toEquiv).symm`.
  Sent back to the worker (lcft-54 `request_changes`). **Retired** in the lcft-54 worker revision:
  both `have`s replaced verbatim with the `≪≫` terms; annotation key deleted; soft 18 → 17.

The lcft-53 items (`95b4ad2`: three soft `change`s in `herbrandGDefined_integerUnits` and
`herbrandG_units`) were **retired** in the `f877859` revision with the reviewer-verified
`refine … h.trans ?_` + `rw [unitsShortComplex, …]` replacements; their two `annotations.json`
keys were deleted by the reviewer at the re-review. No lcft-53 debt remains open.

**Unscanned debt (a duplicated Mathlib lemma, two in-file re-proofs of it, and two fragile
normalisations, lcft-96): retired in revision `743b67c`; reviewer-confirmed at the re-review of
`c8e4ca8`.** Found and sent back at the first review (`43f5195`). The scanner counts none of
these, so the item never had an `annotations.json` key.
- *Retired (measured on `c8e4ca8`).* `git diff 8c615b4..743b67c` applies the four
  reviewer-verified fixes below verbatim. Its other proof changes are the optional items (a) and
  (b) (next paragraph, and Part II, *The Artin–Schreier step*):
  - `valuation_one_add_eq_one` and its `\lean{}` entry are gone; its two callers call
    `(valuation K).map_one_add_of_lt` (`one_add_ne_zero_of_valuation_lt_one` L110, `hxv` in
    `relIndex_higherUnitGroup_sup_le` L455);
  - `mem_higherUnitGroup_iff` ends with `simpa using (valuation K).map_one_add_of_lt hlt` (L146),
    and `higherUnitGroup_sup_le_succ` takes `hwv`/`hw0` from `map_one_add_of_lt` and
    `one_add_ne_zero_of_valuation_lt_one` (L548–549);
  - both `push_cast; ring_nf; rw [zpow_one]` are the single `rw [← zpow_natCast, ← zpow_add₀ …,
    show … = 1 by omega, zpow_one]` (`ArtinSchreierCounting` L243–244, `ArtinSchreierSymbol`
    L258–259).

  The worker also took the first review's optional item (a): `valuation_uniformizerUnit_pow_mul`
  (a restatement of `map_mul`/`map_pow`) is deleted with its `\lean{}` entry, and its five uses
  rewrite with `map_mul, map_pow`. Confirmation: the full gate passes on `c8e4ca8`; a plain probe
  importing the root (lakefile options) finds both deleted helpers absent from the environment and
  `[propext, Classical.choice, Quot.sound]` on `one_add_ne_zero_of_valuation_lt_one`,
  `mem_higherUnitGroup_iff`, `valuation_pow_mul_le_of_mem_poleSubgroup`,
  `relIndex_poleSubgroup_succ_ne_zero`, `relIndex_higherUnitGroup_sup_le`,
  `higherUnitGroup_sup_le_succ`, `index_higherUnitGroup_sup_le` and
  `containsNormSubgroup_of_index_eq_charP_of_denseRange`; its sorried negative control gives
  `[sorryAx]`. No `ring_nf` is left in the three modules. Lessons: Part II, *The Artin–Schreier
  step*, revision-1 bullets.
- *Duplicated Mathlib content (as found at `43f5195`).* `LocalField.valuation_one_add_eq_one`
  (`Existence/ArtinSchreierCounting.lean` L115, listed in `def:artin-schreier-filtrations`) is
  `valuation K z < 1 → valuation K (1 + z) = 1`, i.e. Mathlib's `Valuation.map_one_add_of_lt`
  (`Mathlib/RingTheory/Valuation/Basic.lean` L354), already in the import closure. The same file
  re-derives the fact from `map_add_eq_of_lt_left` twice more: `mem_higherUnitGroup_iff`
  (L159–160) and `higherUnitGroup_sup_le_succ` (`hwv`/`hw0`, L566–571; `hw0` also re-proves the
  file's own `one_add_ne_zero_of_valuation_lt_one`). A fourth, pre-existing copy sits in
  `Reciprocity.lean` L783 (`exists_subgroup_isOpen_finiteIndex_notMem`, lcft-94); it is outside
  this diff and not requested. It is now its own open item, with a reviewer-verified fix (next
  item).
- *Fragile normalisation.* `push_cast; ring_nf; rw [zpow_one]` closes an exponent identity in
  `relIndex_poleSubgroup_succ_ne_zero` (`ArtinSchreierCounting` L258–261) and in the `hkill` calc
  of `containsNormSubgroup_of_index_eq_charP_of_denseRange` (`ArtinSchreierSymbol` L261–264). The
  `rw` depends on the exact form `ring_nf` leaves (`v π ^ 1`). The repo's `linter.flexible` does
  not flag it, because only bare `simp`/`simp_all` count as flexible
  (`Mathlib/Tactic/Linter/FlexibleLinter.lean`, `flexible?`).
- **Reviewer-verified fix.** Scratch copies of both modules, compiled with `lake env lean` and the
  lakefile options: no error and no warning; `#print axioms` is `[propext, Classical.choice,
  Quot.sound]` on `index_higherUnitGroup_sup_le`, `mem_higherUnitGroup_iff`,
  `higherUnitGroup_sup_le_succ`, `relIndex_poleSubgroup_succ_ne_zero` and
  `containsNormSubgroup_of_index_eq_charP_of_denseRange`; a negative control in each copy fails.
  - Delete `valuation_one_add_eq_one` and its `\lean{}` entry. Use
    `(valuation K).map_one_add_of_lt hz` in `one_add_ne_zero_of_valuation_lt_one`, and
    `(valuation K).map_one_add_of_lt (hx1 a)` for `hxv` in `relIndex_higherUnitGroup_sup_le`.
  - `mem_higherUnitGroup_iff`: `simpa using (valuation K).map_one_add_of_lt hlt` replaces the two
    lines.
  - `higherUnitGroup_sup_le_succ`: `have hwv : … := (valuation K).map_one_add_of_lt hw` and
    `have hw0 : … := one_add_ne_zero_of_valuation_lt_one K hw` replace the six lines.
  - The normalisations: `rw [← zpow_natCast, ← zpow_add₀ hγ0.ne',
    show ((k + 1 : ℕ) : ℤ) + -(k : ℤ) = 1 by omega, zpow_one]` in `ArtinSchreierCounting`, and the
    same with `show -(k : ℤ) + ((k + 1 : ℕ) : ℤ) = 1 by omega` in `ArtinSchreierSymbol`.

  Sent back (lcft-96 `request_changes`), together with a blueprint re-anchoring (see the log
  entry).
- *Lesson.* Before stating an elementary valuation fact, grep
  `Mathlib/RingTheory/Valuation/Basic.lean` (`map_one_add_of_lt`, `map_one_sub_of_lt`,
  `map_add_eq_of_lt_left`). Once a file has a helper, later proofs in it should call the helper,
  not re-derive it inline.

**Unscanned debt (an inline re-derivation of `Valuation.map_one_add_of_lt`, lcft-94): open, not
requested; reviewer-verified fix measured at the lcft-96 re-review (`c8e4ca8`).** Split out of
the lcft-96 item above, where the first review noted it as outside that diff. The scanner counts
no duplicated content, so it has no `annotations.json` key.
- *Site:* `LocalClassFieldTheory/Reciprocity.lean` L782–785, `hv` inside `hball` in
  `LocalField.exists_subgroup_isOpen_finiteIndex_notMem` (lcft-94). It derives
  `valuation K (y : K) = 1` from `v(y − 1) < 1` through `map_add_eq_of_lt_left` and
  `rwa [add_sub_cancel, map_one]`, which is `Valuation.map_one_add_of_lt` up to the `simp` lemma
  `add_sub_cancel`.
- **Reviewer-verified fix** (scratch copy of `Reciprocity.lean` at `c8e4ca8`, `lake env lean`
  with the lakefile options, rc 0 in 22 s, no warning): replace the four lines of the `have` by
  ```lean
      have hv : valuation K (y : K) = 1 := by
        simpa using (valuation K).map_one_add_of_lt hy
  ```
  the form that landed in `mem_higherUnitGroup_iff` (lcft-96 `743b67c`). `#print axioms` on
  `exists_subgroup_isOpen_finiteIndex_notMem` and `universalNormSubgroup_eq_bot` in the copy is
  `[propext, Classical.choice, Quot.sound]`. Negative control: the same copy with the argument
  replaced by `le_refl (1 : ValueGroupWithZero K)` fails at L783 (application type mismatch), so
  the copy elaborates the block.
- **Not requested**: it is a proved lcft-94 declaration outside every open task's diff. Fold it
  into the next task that touches `exists_subgroup_isOpen_finiteIndex_notMem` (for instance the
  Part IV base-field unit API follow-up, whose `ψ`/`ρ` and Krull sites are in the same proof).

**Unscanned (info, lcft-96): an inline `OpenNormalSubgroup` literal for `L.fixingSubgroup` in
`artinSchreierSymbol_apply_eq_one_of_mem_range_norm`. It is not a re-built witness: measured at
the re-review of `c8e4ca8`, not requested.** `Existence/ArtinSchreierSymbol.lean` L145–149 builds
`{ toSubgroup := L.fixingSubgroup, isOpen' := L.fixingSubgroup_isOpen, isNormal' :=
(InfiniteGalois.normal_iff_isGalois L).2 ‹_› }`, field for field the witness of the repo lemma
`SeparableClosure.exists_openNormalSubgroup_coe_eq` (`InvariantMap/Basic.lean` L806). At lcft-90
the same literal was sent back (the item further below), but there the lemma was in reach. Here
it is not, for two reasons:
- `LocalClassFieldTheory.InvariantMap.Basic` is **not in the import closure** of
  `Existence.ArtinSchreierSymbol`. That closure is `ArtinSchreier`, `ArtinSchreierCounting`,
  `Kummer`, `NormSubgroup`, `Foundations.Basic`, `Foundations.GaloisUnitsMap`,
  `GroupCohomology.{Filtration, Galois}`, `UnitsCohomology.Basic` and `Unramified.Basic`.
  `InvariantMap.Basic` is imported only by `Compatibility`, and importing it here would pull the
  invariant-map stack into a pure field-theory module that sits before `Reciprocity`.
- The lemma is stated for `(F : Type)`, while the `Symbol` section is universe-polymorphic
  (`{K : Type*}`), so it would not apply even if imported.

So the literal is the debt-free route at this generality. Its retirement is the Part IV follow-up
*one home for the Galois-correspondence and bridge helpers*, whose site list now includes it.

**Unscanned (info, lcft-96): a `classical` that is not load-bearing. Measured at the re-review of
`c8e4ca8`, not requested.** `Existence/ArtinSchreierSymbol.lean` L234, the first tactic of
`containsNormSubgroup_of_index_eq_charP_of_denseRange`. A scratch copy of the module without
that line (lakefile options) compiles with rc 0 and no warning, and `#print axioms` on the
theorem is unchanged (`[propext, Classical.choice, Quot.sound]`). The copy re-declares the
theorem without importing the original, so the `#print` shows that it elaborated. Harmless in a
`theorem` (no data can pick up `Classical.propDecidable`), and no linter flags it. **Fix:** delete
the line in the upstream move (M11/M12), or in the next task that touches the file. The other
`classical` in the three modules (`ArtinSchreier.lean` L99, `splits_X_pow_sub_X_sub_C`) is
load-bearing, measured the same way: without it, `DecidableEq E` (for `Finset.image`) fails to
synthesize at L105 and L107.

**Unscanned debt (an unneeded `public import Mathlib.RingTheory.Henselian`, lcft-95): retired in
revision `9c255be`; reviewer-confirmed at the re-review of `4c7a877`.** Found and sent back at the
first lcft-95 review (`dfa57af`). The scanner counts no import, so this item never had an
`annotations.json` key.
- *Retired (measured on `4c7a877`).* The worker deleted the line and changed nothing else in the
  import block. A plain (non-`module`) probe importing the root, compiled with `lake env lean` and
  the lakefile options (its negative control fails, as it must), finds
  `Mathlib.RingTheory.Henselian` absent from `env.header.moduleNames`, `Field.henselian` and
  `HenselianLocalRing.toIsLocalRing` absent from the environment, and none of the 804 project
  constants (auxiliaries included) referencing `HenselianLocalRing.*`, `HenselianRing.*` or
  `Field.henselian`, in the elaborated view or in `env.checked`. So the 16 pre-existing
  `Reciprocity` proofs are back on the standard `IsLocalRing F` path. The full gate passes with
  5165 jobs, one fewer than at `dfa57af`, and `#print axioms` is unchanged on the 16 sorry-free
  new declarations, `normResidueMulEquiv` and `brauerInv_injective`. The `Henselian.olean` that
  the first build wrote into the shared Mathlib (04:49:30) stays there: it is outside the
  worktree, and the lcft-21 item below records it.
- *Lesson.* Certify an import's retirement from the root, not from the edited file (Part II,
  *Import hygiene*).
- *Site (at `dfa57af`):* `LocalClassFieldTheory/Existence/Kummer.lean` L12. No declaration in
  the file needs the module: a scratch copy without the line compiles (lakefile options, rc 0, no warnings) with
  every `#print axioms` unchanged, and a negative control in the same copy (`(1 : ℕ) = 2 := rfl`)
  fails, so the copy is elaborated. In that copy `#check @HenselianLocalRing` is an unknown
  identifier: nothing else in the import closure brings the module in.
- *What it does anyway* (measured on `dfa57af`):
  - it is a `public import`, so `Reciprocity` and the root re-export it;
  - instance search for `IsLocalRing F`, `F` a field, then resolves through
    `HenselianLocalRing.toIsLocalRing (Field.henselian F)` instead of the standard path. The
    elaborated terms of 19 declarations change: `ker_le_range_powMonoidHom` and
    `exists_isGalois_forall_exists_pow_eq` in `Kummer`, and 17 in `Reciprocity`, of which 16 are
    **pre-existing** (lcft-90/91/93): `brauerInv`, `brauerInv_injective`,
    `brauerInv_surjective`, `brauerInv_apply_layer`, `brauerAddEquiv`, `brauerAddEquiv_apply_layer`,
    `tateNakayamaDuality`, `finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff`,
    `localReciprocityMap_apply`, `localReciprocityMap_eq_one_iff`, `denseRange_localReciprocityMap`,
    `mem_universalNormSubgroup_iff`, `coe_layerNorm_quotientUnitsHom`, `mem_normImage_unitsRep_iff`,
    and the defs `localReciprocityMap` and `normResidueMulEquiv` through their `_proof_`
    auxiliaries (22 constants in all, counting auxiliaries). Control: `main`'s `Reciprocity.lean`,
    compiled in the same environment, does not have the module in its closure. Harmless for
    correctness (`IsLocalRing` is a `Prop`, and only proof terms change), but an unrequested change
    to proved declarations outside the task;
  - building it wrote `Mathlib/RingTheory/Henselian.{olean,ilean,ir,c,trace,…}` (16 files,
    2026-11-01 04:49:30) into the **shared** prebuilt Mathlib at `/tmp/reshape-proof`, which
    Part II (*Hensel without `Mathlib.RingTheory.Henselian`*) warned against. Nothing else was
    rebuilt there. The worker reported this side effect in the session summary.
- *Why `#min_imports` did not catch it:* it lists the module as needed, because the elaborated
  terms reference `Field.henselian`. An import used only through an incidental instance path
  looks used to `#min_imports` (and to `shake`). Deleting it and recompiling is the oracle (Part
  II, *Import hygiene*).
- **Reviewer-verified fix:** delete the line. In a full copy of the tree at `dfa57af` with only
  that deletion, `lake build` is green (5165 jobs, one fewer, rc 0, 28 s), the only notice is the
  L904 `sorry`, `Mathlib.RingTheory.Henselian` is out of the root's import closure, and
  `#print axioms` is unchanged on the char-0 theorem, the Kummer and Hensel chain,
  `exists_range_units_map_norm_le` and `brauerInv_injective`. Sent back (lcft-95
  `request_changes`), bundled with a module-docstring fix (see the log entry). Applied verbatim in
  `9c255be`.

**Unscanned debt (a second line-for-line copy of lcft-94's unit-part block, lcft-95; watch
item).** `LocalField.finiteIndex_range_powMonoidHom` (`Existence/Kummer.lean` L319–333 at
`4c7a877`, L317–331 at `dfa57af`) re-builds, line for line, the 13-line `ψ`/`hψapp`/`hψ`/`hι`/`ρ`/`hρ` block of
`exists_subgroup_isOpen_finiteIndex_notMem` (`Reciprocity.lean` L813–828, which also has a
two-line `hψ0` that the copy does not need). The block builds `ρ : Kˣ →* 𝒪[K]ˣ`,
`y ↦ y π^{-v(y)}`, from `MonoidHom.mk'`, `ker_addVal`, `codRestrict` and `MonoidHom.ofInjective`.
No lemma packages it, so this is the duplicated-block class (lcft-58/70/71/93), not the
re-built-lemma class (lcft-90). The lcft-94 review measured the
inline form as the only debt-free route at `L = K` (Part II, *Reusing the `L / K` units API at
`L = K`*). **Not requested** at lcft-95 (re-confirmed at the re-review of `4c7a877`). Two inline copies
are now on the branch, and the
retirement is the Part IV follow-up *a base-field unit API for `Kˣ`* (`LocalField.unitPart`),
whose site list now includes this one. **Trigger:** a third inline copy must extract `unitPart`
instead.
*Update (lcft-96 review, `43f5195`).* lcft-96 adds two *pointwise* unit-part steps, both in
`Existence/ArtinSchreierCounting.lean`: `valuation_eq_zpow_addVal` (L92–96: `x π^{-v_K(x)} ∈
(addVal K).ker`, then `ker_addVal`) and `index_higherUnitGroup_one_sup_le` (L651–656: the same
for `x ((π^q)^p)⁻¹`). Neither builds `ρ` (no `MonoidHom.mk'`, `codRestrict` or
`MonoidHom.ofInjective`), so neither is a third copy of the block, and the trigger does not fire.
Both are added to the Part IV site list. The new `LocalField.valuation_eq_zpow_addVal` (L89) is
itself base-field unit API, which the follow-up should keep and move into the API (beside
`addVal_uniformizerUnit`, not `ker_addVal`: placement corrected at the lcft-u0 review, Part IV).

**Unscanned debt (a re-built repo-lemma witness, lcft-90): retired in revision `ff2b416`;
reviewer-confirmed at the re-review of `ff2b416`.** Found at the first lcft-90 review
(`c2983f1`). The scanner does not count duplicated content, so this item never had an
`annotations.json` key.
- *Retired:* `LocalClassFieldTheory.Reciprocity` · `LocalField.mem_universalNormSubgroup_iff`, the
  `⇐` branch (L85–90 at `c2983f1`). It built the open normal subgroup that fixes a finite Galois
  `L ⊆ Kˢᵉᵖ` as an inline `let U : OpenNormalSubgroup … := { toSubgroup := L.fixingSubgroup,
  isOpen' := L.fixingSubgroup_isOpen, isNormal' := (InfiniteGalois.normal_iff_isGalois L).2 ‹_› }`,
  then closed with `InfiniteGalois.fixedField_fixingSubgroup L ▸ h U`. That literal is, field for
  field, the witness of the repo lemma `SeparableClosure.exists_openNormalSubgroup_coe_eq`
  (`InvariantMap/Basic.lean` L806, lcft-93 `8a64d3c`, anchored in `thm:brauer-split`). The lemma
  was in the import closure, and the same file already called it in `brauerInv_surjective`.
- *Why it slipped through.* Part II (*Maps out of `Br(K)`*) recorded the literal itself as the
  technique and never named the lemma that packages it. The note was corrected at the `c2983f1`
  review.
- **What the worker changed (applied verbatim from the reviewer-verified fix).** `ff2b416`
  replaces the six lines with these four (now L85–88):
  ```lean
    · -- `L = F_U` for `U` the fixing subgroup of `L`, open and normal as `L / K` is finite Galois
      obtain ⟨U, hU⟩ := SeparableClosure.exists_openNormalSubgroup_coe_eq K L
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, ← hU]
      exact h U
  ```
  The term-mode `▸` cast is gone. No signature changed, and no `\uses{}` change was needed (the
  step is Krull's correspondence, `thm:krull-galois`, already in the proof's `\uses`).
- **Reviewer confirmation at `ff2b416`.** The full gate passes. A scratch copy of the HEAD
  `Reciprocity.lean` (lakefile options) compiles with rc 0 in 21 s, with only the two lcft-94
  `declaration uses 'sorry'` notices. `#print axioms` on `mem_universalNormSubgroup_iff`,
  `localReciprocityMap_eq_one_iff` and the reused lemma gives `[propext, Classical.choice,
  Quot.sound]`. Negative control at HEAD: with `← hU` dropped from the `rw`, `exact h U` fails at
  L88 with a type mismatch (`fixedField ↑U.toOpenSubgroup` against `fixedField L.fixingSubgroup`),
  the failure the `c2983f1` review recorded for the proposed patch. So the scratch elaborates the
  branch, and the rewrite is load-bearing.
- **Lesson.** Part II (*Maps out of `Br(K)`*): call the lemma, then move the goal with
  `rw [← InfiniteGalois.fixedField_fixingSubgroup L, ← hU]`. `mem_universalNormSubgroup_iff` is
  now the reference use of that form.

**Unscanned debt (a positional `@ValuativeExtension` ascription, lcft-72): retired in revision 4
`709d3a1`; reviewer-confirmed at the re-review of `709d3a1`.** Found at the post-merge re-review
of `19be492`. All five earlier lcft-72 reviews missed it. The `acc1726` review measured only the
`▸` alternative, and it recorded the `@` form as "the right shape".
- *Retired:* `LocalClassFieldTheory.Compatibility` · `layerInv_res`, then lines 325–333, the
  block proving `ValuativeExtension F_U F_V`. It stated
  `h : @ValuativeExtension F_U F_V _ _ _ (valuativeRelOfFinite F_U F_V) _` with five positional
  placeholders, then ran `rw [hRV] at h` and `exact h`. The `@` hard-coded the arity and order of
  Mathlib's 7-binder class (`A B [CommSemiring A] [Semiring B] [ValuativeRel A] [ValuativeRel B]
  [Algebra A B]`), so any upstream generalisation of the class would have broken it. It was also
  not needed: `letI` *inlines* its value, so `valuativeExtension_valuativeRelOfFinite F_U F_V`
  already has exactly that type.
- **Reviewer confirmation at `709d3a1`.** Revision 4 applied the replacement below verbatim (now
  L325–330: the enclosing `have` plus the four lines); `git diff a92fd5f 709d3a1` touches only
  this block and the task notes. In sequential scratch copies from `/tmp` with the lakefile
  options, the HEAD copy compiles with rc 0 and no warnings, and `#print axioms` on `layerInv`,
  `coe_layerInv_apply`, `layerInv_inf`, `layerInv_res`, `inv_inf` and `inv_res` (and, against
  the built tree, `formationModule` and `isClassFormation`) is `[propext, Classical.choice,
  Quot.sound]`. `#count_heartbeats` on `layerInv_res` is 160,422 at HEAD against 163,650 for a
  same-session control copy of `a92fd5f` (−3,228). Besides the `← hRV` control recorded below,
  a bare `exact h` in place of `rwa [hRV] at h` fails at L330 with the instance mismatch, because
  `h` carries `valuativeRelOfFinite F_U F_V`. So the scratch elaborates the block, and the
  rewrite is load-bearing. **Lesson:** Part II "Moving a Prop-valued class across an equality
  of instances".
- **Reviewer-verified replacement, as landed** (scratch copy, lakefile options, rc 0, no warnings):
  ```lean
    have h := valuativeExtension_valuativeRelOfFinite
      (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
      (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
    rwa [hRV] at h
  ```
  This replaces the seven lines `have h : @ValuativeExtension … := …` through `exact h`. The
  enclosing `have : ValuativeExtension F_U F_V := by` and `hRV` are unchanged. `#print axioms`
  on `layerInv_res`/`layerInv_inf` stays `[propext, Classical.choice, Quot.sound]`, and
  `#count_heartbeats` on `layerInv_res` falls from 163,650 to 160,978. A negative control
  (`rwa [← hRV] at h`) fails with "did not find an occurrence of the pattern", which shows the
  scratch elaborates the block. `rwa` alone, keeping the `@` ascription, also compiles. The
  ascription is the part that matters.
- Sent back (lcft-72 `request_changes` at `19be492`) and applied verbatim in `709d3a1`. No
  lcft-72 item is open any more, apart from the not-requested fixed-field-telescope design
  follow-up recorded below.

**Unscanned debt (a dead instance `have`, lcft-72): retired in revision 3 `c20a79c`;
reviewer-confirmed at the post-merge re-review of `19be492`.** Found at the post-merge re-review
of `0a4130c` by ablating both square proofs line by line. Each scratch copy was compiled with
`lake env lean` and the lakefile `[leanOptions]` passed as `-D` flags. All four earlier lcft-72
reviews missed it; none of them ablated the instance telescopes.
- *Retired:* `LocalClassFieldTheory.Compatibility` · `layerInv_res`, then lines 297–298. Revision
  3 deleted exactly these two lines. On `19be492` the reviewer measured `#count_heartbeats` on
  `layerInv_res` at 163,650 (171,119 before), with no warnings and an axiom-clean proof. The
  deleted line was:
  `have : IsScalarTower K (fixedField U) (fixedField V) := .of_algebraMap_eq fun _ => rfl`. It was
  dead. `fixedFieldAlgebra` is an `abbrev` for
  `(IntermediateField.inclusion _).toRingHom.toAlgebra`, so Mathlib's instance
  `IsScalarTower.of_algHom` already supplies this tower. `trace.Meta.synthInstance` reports the
  instance it finds as `IsScalarTower.of_algHom (inclusion …)`.
- **Reviewer-verified removable** (measured at `0a4130c`). Deleting exactly those two lines
  compiles with no warnings. `#print axioms` on `layerInv_res` and `layerInv_inf` stays
  `[propext, Classical.choice, Quot.sound]`, and `#count_heartbeats` on `layerInv_res` falls from
  171,119 to 164,213.
- **The rest is load-bearing.** The other 32 setup statements of the two proofs are needed: each
  removal fails with a Lean error. In particular, the `F_U → F_V → F_W` tower `have` is **not**
  automatic, because all three algebra structures are local `let`s, so it stays.
- Sent back (lcft-72 `request_changes`) and applied verbatim in `c20a79c`. The same redundant
  restatement occurs at six sites outside lcft-72. They are recorded in Part IV (repo-internal
  follow-up) and were re-located on `19be492`.

**Unscanned debt (a re-proved CFT_clean lemma and a non-standard name, lcft-72): retired in
`b06a82d`.** Found at the post-merge re-review of `acc1726`; both earlier lcft-72 reviews missed
these two points. The worker applied the reviewer-verified replacements verbatim in revision 2.
The reviewer re-verified them at `b06a82d`: full gate PASS, no warnings, and scratch
`#print axioms` on `layerInv`, `coe_layerInv_apply`, `layerInv_inf` and `layerInv_res` gives
`[propext, Classical.choice, Quot.sound]`.
- *Retired:* `LocalClassFieldTheory.Compatibility` · `layerInv_res`. The four-line local
  `have hcast : ∀ {m n : ℕ} (h : m = n) (y : cyclicTarget m), ((h ▸ y : cyclicTarget n) : QModZ) = y`
  (`rintro m n rfl y; rfl`) re-proved CFT_clean's public `ClassFieldTheory.coe_cyclicTarget_cast`
  (`AxiomsSubstrate.lean:548`, next to `coe_cyclicMul`), which has the same type. It is deleted,
  and the chain is now
  ```lean
  apply Subtype.ext
  rw [coe_cyclicMul, coe_cyclicTarget_cast, coe_layerInv_apply K V W hWV,
    coe_layerInv_apply K U W (hWV.trans hVU),
    SeparableClosure.layerCohH2UnitsIso_res K U V W hWV hVU x]
  ```
  with the closing `exact` unchanged. **Lesson:** CFT_clean already strips the `res_square` cast.
  Grep `AxiomsSubstrate.lean` before writing any local cyclic-target lemma (Part II "Reusing
  CFT_clean's abstract core").
- *Retired:* `LocalClassFieldTheory.Compatibility` · `coe_layerInv` → `coe_layerInv_apply`. It
  states `(layerInv K U V hVU x : QModZ) = …`, the value at `x` of an equivalence into a subtype,
  which is Mathlib's `coe_<e>_apply` shape (`LinearEquiv.coe_ofEq_apply`; repo
  `coe_invUnramified_apply`, `coe_invOfRangeEq_apply`, `coe_frobenius_unramifiedOfDegree_apply`).
  The declaration, its four call sites and `def:layer-inv`'s `\lean{}` are renamed, and the
  reflowed `rw` keeps the file within 100 columns (max 99). No `@[deprecated]` alias is owed: the
  old name never reached `main` (absent from both `main@075d185` and `main@0123037`), and
  `#check LocalField.coe_layerInv` now fails. **Lesson:** Part II "Mathlib naming & linters".
- **Open (not requested; design follow-up):** the fixed-field instance telescope (`fixedFieldAlgebra`,
  `finiteDimensional_fixedField`, `valuativeRelOfFinite`, `ValuativeRel.topologicalSpace`,
  `isNonarchimedeanLocalField_of_finite`, `isGalois_fixedField_of_normal`) is spelled out four
  times in `Compatibility.lean`: in the body of `layerInv`, in the statement of
  `coe_layerInv_apply`, and in the proofs of `layerInv_inf` and `layerInv_res` (the last two add
  `W` lines). Still open at `709d3a1`. This is not the lcft-70
  overfield wiring below; it is a separate pattern. **Where the difficulty lies:** the relation on
  `F_U` is the *chosen* `valuativeRelOfFinite K F_U`. A global instance on `↥(fixedField ↑U)` would
  be non-canonical: it would form a diamond with any relation Mathlib later gives intermediate
  fields. The proofs also pass a second relation explicitly on the same kind of carrier
  (`valuativeRelOfFinite F_U F_V` on `F_V` in `layerInv_res`, for the uniqueness argument). The fix
  is a type synonym that carries the local-field instances once (e.g. a `def`
  `SeparableClosure.layerField K U := fixedField U`), or one bundled structure threaded through
  `layerCohH2UnitsIso`. Either touches the lcft-16/17 bridge statements, so it is a cross-node
  follow-up task, not an lcft-72 fix.

**Unscanned debt (duplicated repo content, lcft-58).** The four `LocalField.*_unramifiedOfDegree_of_isAlgClosed`
lemmas (`isSplittingField_`, `finrank_`, `isGalois_`, `isUnramified_`; `InvariantMap/Basic.lean`)
copy their `Unramified/MaximalUnramified.lean` namesakes without the suffix. The last three are
near-verbatim; the splitting-field one replaces `IsSepClosed.splits_codomain` by `IsAlgClosed.splits`. The originals ask for
`[IsSepClosure K Ω]`, but they only use `IsSepClosed Ω` (through `IsSepClosure.sep_closed`), and
`AlgebraicClosure L` (where `inv` builds `Kₙ`) is sep-closed but not a separable closure of `K`
in characteristic `p`. **Retirement:** relax the four `MaximalUnramified` lemmas to
`[IsSepClosed Ω]`. Mathlib's `IsSepClosed.of_isAlgClosed` instance then covers `AlgebraicClosure L`.
Existing callers are unaffected, because `IsSepClosure K Ω` still gives `IsSepClosed Ω`. After that,
delete the four `_of_isAlgClosed` copies. This is a cross-node edit (it touches
`thm:unramified-of-degree`'s decls), so it is a follow-up task and not an lcft-58 fix. The scanner
does not count it, so it is tracked here.

**Unscanned debt (duplicated proof block, lcft-70).** The ~40-line "common finite Galois
overfield" wiring — `ι := IsAlgClosed.lift`, `E := f.fieldRange ⊔ g.fieldRange`, the two
`codRestrict`s, four ad-hoc `Algebra … E` structures and seven `IsScalarTower … E` facts, then the
`galoisUnitsMap_comp` triple — now appears **twice**, near-verbatim: in
`LocalField.inv_eq_invUnramified_of_inf_eq` (`InvariantMap/Basic.lean`, lcft-58, with `N` as the
first factor) and in `LocalField.inv_inf` (`Compatibility.lean`, lcft-70, with `L'` as the first
factor). Both are honest and axiom-clean; the scanner counts no marker. **Retirement:** extract
one helper above `inv_eq_invUnramified_of_inf_eq` that, for a finite Galois `N/K` over `L` and
`y₀` with `infl_{Kₙ→LKₙ} y₀ = infl_{L→LKₙ} x`, delivers a finite Galois `E ⊇ N, Kₙ` with
`infl_{N→E}(infl_{L→N} x) = infl_{Kₙ→E} y₀`. Because the conclusion needs instances on `E`, state
it in continuation-passing form (`(h : ∀ (E : IntermediateField K (AlgebraicClosure N))
[IsGalois K E] [FiniteDimensional K E] [Algebra N E] [IsScalarTower K N E] [Algebra Kₙ E]
[IsScalarTower K Kₙ E], … → P) : P`), or as a `def` of `E` plus named (non-global) algebra
structures. Both callers then shrink to ~10 lines. Cross-module (touches lcft-58's proved decl), so
it is a follow-up task, not an lcft-70 fix. A third caller (e.g. `inv_res` / `layerInv` squares)
should trigger the refactor rather than a third copy.

**Unscanned debt (duplicated proof boilerplate, lcft-58 → lcft-71).** Two in-proof blocks are now
copied between `inv_eq_invUnramified_of_inf_eq` (`InvariantMap/Basic.lean`) and
`inv_res_of_inf_eq` / `inv_res` (`Compatibility.lean`). `inv_inf` (lcft-70, merged alongside) carries
its own copy of the overfield wiring (see the item above).
- *The `Kₙ`-splitting `obtain`* (6 lines: a type-ascribed `obtain ⟨y, hy⟩ : … ∈ LinearMap.range …`,
  then `rw [range_galoisUnitsMap_unramifiedCompositum]; exact ⟨x, rfl⟩`). **Reviewer-verified
  one-liner** (scratch copy of `Compatibility.lean`, `lake env lean` with the lakefile options, no
  new warnings): `obtain ⟨y, hy⟩ := (range_galoisUnitsMap_unramifiedCompositum K L).ge ⟨x, rfl⟩`.
  The same replacement applies verbatim at the lcft-58 site. Not requested at lcft-71, because the
  pattern copies the lcft-58 block that was approved. Apply it in the next task that touches either
  decl (e.g. lcft-70 `inv_inf`).
  **Partly retired (lcft-70 merge `dc5a489`):** `inv_inf` now uses the one-liner (as
  `obtain ⟨y₀, hy₀⟩ := …`), confirmed to build and stay axiom-clean. Still open at two sites:
  `inv_res` (`Compatibility.lean`, lcft-71) and the lcft-58 decls in `InvariantMap/Basic.lean`.
- *The compositum-of-two-subfields setup* (`f₁, f₂, C := f₁.fieldRange ⊔ f₂.fieldRange, g₁, g₂`,
  two `Algebra` lets, four `IsScalarTower`s, `FiniteDimensional`, the four
  `valuativeRelOfFinite`/`topologicalSpace`/`isNonarchimedeanLocalField_of_finite`/
  `valuativeExtension_valuativeRelOfFinite` lines, and `hsup` via
  `IntermediateField.sup_fieldRange_eq_top`). It is about 20 lines, in
  `invUnramified_eq_of_galoisUnitsMap_eq` and `inv_res_of_inf_eq`. **Where the difficulty lies:**
  the block installs *local* instances (`Algebra K' C`, `ValuativeRel C`, …) that later steps
  consume, so it cannot just become a lemma. The retirement is a named
  `LocalField.compositum (f₁ : A →ₐ[K] E) (f₂ : B →ₐ[K] E) : IntermediateField K E` with
  `Algebra A`/`Algebra B` instances and the tower lemmas declared once, plus a
  `theorem IsUnramified.compositum` packaging `IsUnramified.sup` + `sup_fieldRange_eq_top`. The
  `ValuativeRel` on it stays a `let` (it is extended from a chosen base, and `valuativeRelOfFinite`
  is not canonical), but that part is only four lines. This cross-node refactor is a follow-up
  task, not an lcft-71 fix.

**Unscanned debt (duplicated proof block, lcft-93; watch item).** The fact that every class of
`Br(K) = tateProfinite (unitsRep K) 2` lies on some finite layer is re-derived inline twice,
near-verbatim, in about 5 lines. Each copy does `tateProfinite_of_pos`, then
`Concrete.colimit_exists_rep` on `(eqToHom hD).hom x`, then the
`eqToHom_trans`/`eqToHom_refl`/`ModuleCat.id_apply` cancellation, then `Opposite.rec`. The copies
are in `LocalField.brauer_split_unramified` (`InvariantMap/Basic.lean`) and
`LocalField.brauerInv_injective` (`Reciprocity.lean`). CFT_clean inlines the same pattern at its
own sites and names it only in degree 1 (`ContinuousCohomology.exists_eq_layerInfl`).
**Reviewer-verified extraction** (scratch file importing the built tree `bc4c09c`, lakefile
options, `#print axioms` = `[propext, Classical.choice, Quot.sound]`):
```lean
theorem … (x : ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2) :
    ∃ (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
      (y : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
        (U : Subgroup Gal(SeparableClosure K/K))) 2),
      (colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2)
          (Opposite.op U) ≫
        eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom y = x := by
  have hD := ContinuousCohomology.tateProfinite_of_pos (SeparableClosure.unitsRep K) 2 (by decide)
  obtain ⟨⟨U⟩, y, hy⟩ := Concrete.colimit_exists_rep
    (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2) ((eqToHom hD).hom x)
  refine ⟨U, y, ?_⟩
  rw [ModuleCat.comp_apply, hy, ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl,
    ModuleCat.id_apply]
```
The pattern `⟨⟨U⟩, y, hy⟩` destructures the `Opposite` index directly, so the separate
`induction U using Opposite.rec` step goes away. The lemma uses no local-field structure: stated
inside `LocalField`, it trips `linter.unusedSectionVars` (measured). Its home is therefore
`SeparableClosure.*` for any field, or better CFT_clean (`ContinuousCohomology.*`, any `A` and
`i > 0`), as an upstream item for that repo. It was not requested at lcft-93: there are two short
copies, and both were approved in round 1. **Trigger:** a third caller (e.g. a
restriction/corestriction law for `brauerAddEquiv`, or the local Tate–Nakayama duality in degree 2)
should extract this lemma rather than copy the block again.

**Unscanned debt (duplicated CFT_clean content, lcft-92) — retired in `c581eaf`;
reviewer-confirmed at the `c581eaf` re-review.** Inside `LocalField.normResidueMulEquiv_unramified`
(`Reciprocity.lean`), the in-proof `have hL` (12 lines at `c80a684`) re-proved CFT_clean's
`ClassFieldTheory.hOneQModZIsoHom_apply_of` (`…/FiniteReciprocity/Inflation.lean`), which states
`(hOneQModZIsoHom G).hom.hom w (ofMul (Abelianization.of x)) = (H1IsoOfIsTrivial QZMod).hom w (ofMul x)`.
Its inner `have hAb`, closed by `conv_rhs => rw [← (homAbelianizationAddEquiv …).symm_apply_apply ψ]; rfl`,
re-proved `TateCohomology.homAbelianizationAddEquiv_apply_of` (`…/TateCohomology/Transfer.lean`).
Both lemmas were already in the import closure, and `ClassFieldTheory` is open in the file.
- **What the worker changed (applied verbatim from the reviewer-verified fix).** All 12 lines of
  `hL` are deleted. The closing chain names the library lemma where `hL` used to be:
  `rw [hIapp, hinv, hH2, map_zsmul E.symm, hOneQModZIsoHom_apply_of, ofMul_zpow, map_zsmul]`. The
  following `exact congrArg (n • ·) (E.symm_apply_apply _)` is unchanged.
- **Verified.** The reviewer re-ran the gate on `c581eaf`: PASS, with the same 6 own-module
  `declaration uses 'sorry'` notices and none in the edited proof. An independent
  `#print axioms` still gives `[propext, Classical.choice, Quot.sound]` for the theorem.
- **Lesson.** The library lemma `rw`s directly on the `.hom.hom` spelling this repo uses, so no
  bridging `change` or `show` is needed. Before unfolding any CFT_clean iso by hand, grep for its
  `_apply` / `_apply_of` lemmas (Part II, *Reusing CFT_clean's abstract core*).

No open item is left on this branch, and the entry stays here as the record of the retirement. It
never had an `annotations.json` key, because the scanner does not count duplicated content.

**Unscanned debt (duplicated Mathlib content, lcft-21).** `IsLocalRing.eq_of_pow_eq_self_of_sub_mem`
and `IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete` (`Unramified/Basic.lean`) re-prove
special cases of Mathlib's `IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub` and
`IsAdicComplete.henselianRing` / `HenselianLocalRing.is_henselian`
(`Mathlib/RingTheory/Henselian.lean`). The source file is in the pinned Mathlib checkout, but the
shared prebuilt Mathlib at `/tmp/reshape-proof` has **no `Henselian.olean`** (reviewer-checked), so
importing it would compile into the shared build tree. Not a scanner category; tracked here.
Retire once `Mathlib.RingTheory.Henselian` is in the prebuilt set (Part II "Hensel without
`Mathlib.RingTheory.Henselian`").
*Update (lcft-95 review, `dfa57af`):* the precondition now holds by accident. The lcft-95
worker's build wrote `Henselian.olean` into the shared tree (2026-11-01 04:49:30), through an
import the review sent back as unneeded (item above). Retiring this item is still a decision for
its own task, for a measured reason: a `public import` of the module re-routes every downstream
`IsLocalRing F` (`F` a field) through `Field.henselian`, and `Unramified/Basic.lean` sits low in
the import graph, so the import would change the elaborated terms of most of the repository.
That is harmless (`IsLocalRing` is a `Prop`), but it should be chosen, not inherited.
*Update (lcft-95 re-review, `4c7a877`):* the unneeded import is gone (`9c255be`), so nothing in the
repository imports the module. The olean stays in the shared tree, so the precondition still
holds, and the decision above is unchanged.

(The lcft-16 soft `convert` `Foundations.Layers::convert::_root_.groupCohomology.isIso_map_of_mulEquiv`
was retired by the lcft-17 worker revision (`78f9ab5`): the reviewer-measured
`exact (groupCohomology.mapIso e.symm φe he n).isIso_hom`; its annotation key is deleted.)

(The two lcft-01 soft `change`s were retired in `a4f39be`, and the three lcft-11 soft `change`s
(`Foundations.Basic::change::isNonarchimedeanLocalField_of_finite`) in `8285f7a`; the lcft-50 soft
`change` (`GroupCohomology.Galois::change::mem_unitsInvariants_iff`) was retired by the lcft-32
worker at the merge with `main` `fa5823d`, using the reviewer-verified
`exact Additive.toMul.injective (Units.ext (hx h.1 h.2))`; see Part II "Soft debt".)

`Foundations.Basic::change::ker_addVal` (×2, soft, added by lcft-10 `bca7fc6`) was retired in the
lcft-10 revision (`2fdf523`): both `change`s replaced by the reviewer-verified bare `rw`/`exact`
terms, and its `dashboard/annotations.json` entry removed.

**Retired at `30c09a5`:** `Foundations.Layers::change::unitsRepInvariantsEquiv` and
`Foundations.Layers::change::unitsRepInvariantsEquivFixedField` (see the lcft-13 re-review log entry).

**Linter (non-sorry) warnings on own modules:** 0 at `30c09a5`. The `unusedVariables` warning on
`hU` in `unitsRepInvariantsEquivFixedField` is gone (binder dropped). The reviewer re-checked with
`lake env lean` on `Foundations/Layers.lean` using the lakefile's `leanOptions`
(`-DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`):
only `declaration uses 'sorry'` lines remain.

The two soft `change`s in `LocalClassFieldTheory.Foundations.GaloisUnitsMap::change::galoisUnitsMap_comp`
(introduced by `58e7547`) were retired by `3b6ee2a`; see the lcft-15 re-review log entry.

Not debt, though it looks like a seam: `@[instance_reducible]` on `LocalField.valuativeRelOfFinite` is Mathlib's standard tag for a `def` of class type used through `letI` (e.g. `UniformSpace.ofFun`). The scanner does not count it, and that is correct. The gate's "standard-linter notices" (95 at `a4f39be`, 94 at `3b6ee2a` and `69f0a77`, 89 at `f532524` and `92fc565`, 88 at `87b56ea`, 90 at `5d9571b`/`8285f7a`, 84 at `bd13775`, 85 at `2bdd2c6`, 87 at `1347c05`, 82 at the lcft-50 × lcft-11 merge, 81 at `68f3fa8`, 83 at `b7f7f9a` on the lcft-34 branch, 81 at `b6ba42b`, 80 at `8db428b`, 78 at `8c95b25` on the lcft-13 branch, 77 at `e6faafd`, 88 at `db02880`, 83 at `fc9bba6` on the lcft-32 branch, 80 at the lcft-32 × lcft-34 merge, 76 at `7dcbdf4` (lcft-32 × lcft-13 merge), 76 at `79466a9` on the lcft-10 branch, 73 at `4b17706` after the seventh lcft-10 merge, 72 at `dd8eb1a` (lcft-32 × lcft-10 merge), 71 at `c1464cc` on the lcft-30 branch, 70 at the lcft-30 × lcft-32 merge; on the lcft-51 branch 89 at `92fc565`/`cd1deda`, 88 at `fb7bcba`, 83 at `993fcec`, 81 at `80f350d`, 80 at `e15d210`, 79 at `4370aec`, 76 at the lcft-13 merge, 71 at `9b15ec8` (lcft-51 × lcft-32 merge), 69 at the lcft-51 × lcft-30 merge; on the lcft-20 branch 80 at `8db428b`, `25baa20` and `5de9f8b`, 79 at `e97044c`, 78 at `f870708`, 75 at `e75d673`, 71 at `be0aa4d`, 70 at `b3e6382`, 68 at the lcft-20 × lcft-30 merge, 67 at `28ba111` (lcft-20 × lcft-51 merge); 64 at `ad20ec5` on the lcft-16 branch; 63 at `471022f` on the lcft-60 branch; 54 at `2c0c98f` on the lcft-21 branch, 53 at `d65f57b` (lcft-21 × lcft-31 merge), 51 at `03bd7fb` (lcft-21 × lcft-17 merge); 46 at `6b88aff` on the lcft-22 branch, 44 at `a16597c` on the lcft-24 branch; on the lcft-52 branch 80 at `17a71f6`, 71 at the lcft-52 × lcft-32 merge, 69 at the lcft-52 × lcft-30 merge, 68 at the lcft-52 × lcft-51 merge, 66 at `fcd3c6b` (lcft-52 × lcft-20 merge), 63 at `a22d948` (lcft-52 × lcft-16 merge); 62 at the lcft-52 × lcft-60 merge, 56 at the lcft-52 × lcft-12 merge, 53 at `868f841` (lcft-52 × lcft-17 merge), 45 at the lcft-52 × lcft-22 merge, 41 at `270dbc8` (lcft-52 × lcft-23 merge), 39 at the lcft-52 × lcft-24 merge; on the lcft-35 branch 43 at `2ce2add`, 39 at `22eb3aa`, 37 at `ee7995e` (lcft-35 × lcft-24 merge), 36 at `a3dda6e` (lcft-35 × lcft-52 merge); on the lcft-36 branch 34 at `205563b`; 36 at `b7ba12e` on the lcft-25 branch, 34 at the lcft-25 × lcft-52 merge, 31 at the lcft-25 × lcft-35 merge, 29 at the lcft-25 × lcft-36 merge; 12 at `5cd1219`, the lcft-70 × lcft-59 merge; 4 at `7b44d1c` (lcft-80); 2 at `c2983f1` and `ff2b416` on the lcft-90 branch) are all `declaration uses 'sorry'`, the frontier's echo. They are not linter debt.
At `30c09a5` (lcft-13) the own-module `warning:` lines were likewise all `declaration uses 'sorry'`.

**What earns a place here.** Only things that would change what someone does next time: a rule, a
trap, a measured cost, a method that worked, a failure and the rule taken from it. If an entry
cannot be read as "next time, do X" or "next time, watch for Y", it belongs in a commit message.

---

# Part I — Playbook

## 1. What counts as debt here

The dashboard scanner (`dashboard/generate.py`) counts, per module and in total:

- **sorries** (`sorry` / `admit` / `sorryAx`) — the **proof frontier**, a first-class metric of its
  own. Blueprint-first means a statement lands sorried *before* it is proved; the sorry census is
  therefore not failure, it is the measured size of the remaining work. The only rule on it is
  **monotone non-increasing**: a change may not raise it (the gate enforces this).
- **`respectTransparency` flags** (`set_option backward.isDefEq.respectTransparency[.types|…] false`)
  — the **headline** code-quality debt, inherited pathology from CFT_clean's dependency. Each is
  *removable* until `annotations.json` proves otherwise (§4).
- **other scoped `set_option`s** — `maxHeartbeats`, `maxRecDepth`, and any other `set_option … in`.
- **`erw`** (counted per rewrite), **`native_decide`**, **reducibility seams**
  (`@[implicit_reducible]`, `attribute [local implicit_reducible]`, `local instance`,
  `local irreducible`). These are *markers*. A **term-level seam** (CFT_clean Part II §20: a
  stored proof term that typechecks only because a plain `def` unfolds at default transparency)
  carries no marker, so the scanner cannot count it. On one of this repo's own definitions it is
  hidden debt in CFT_clean's sense, and CFT_clean's seam checker does not flag it as such either
  (its "ours" is `CFT.*`). It is measured, not yet counted: Part II, *Soft debt*, the
  project-definition seam bullet.
- **`change` / `convert`** — **soft** debt (restates a goal up to defeq); excluded from the strict
  total but tracked, because a `change` often marks where a cleaner spelling exists.

Comments are stripped before counting (a `sorry` in a `--` line or `/- … -/` block does not count).

## 2. Principles

1. **Blueprint before proof, statement before tactic.** A declaration earns its sorry only once its
   *statement* is settled and anchored to a blueprint node (`\lean{}`/`\uses{}`). We never write a
   proof whose statement we would not defend. This is the whole point of the frontier metric: it
   measures real remaining mathematics, not churn.
2. **Upstream-ready from day one.** Strict Mathlib naming, no umbrella/root namespace, the Mathlib
   standard linter set on. The target is code that could be PR'd into Mathlib by *moving files*. A
   name or a layout we would have to rewrite to upstream is debt we are choosing to take on — don't.
3. **Catch debt at introduction — this is our advantage over CFT_clean.** CFT_clean inherited its
   flags from a verbatim port and swept them afterward over dozens of PRs. We are not porting; every
   flag, `erw`, or `change` we add, we add *knowingly*, and the reviewer records it the moment it
   lands (§III log + `annotations.json`), with the reason. A flag added silently and found later is
   the expensive case we are built to avoid.
4. **The honesty bar is ABSOLUTE.** These are inviolable, inherited verbatim from CFT_clean because
   they were learned the hard way there:
   - **A green build is NOT proof a debt is gone.** Removing a flag and seeing the tree still
     compile proves nothing on its own — the flag may have been load-bearing for *elaboration* in a
     way a different code path now covers, or the removal may have silently weakened a statement.
   - **No sorry-in-disguise.** Never convert a counted `sorry` into an *uncounted* escape: a
     `native_decide` on a false-ish goal, an axiom, an `example` that drops the real statement, a
     definition that is secretly `Classical.choice` of the thing to be proved. A sorry-free
     declaration must be **axiom-clean**: `#print axioms` shows only the whitelist
     `{propext, Classical.choice, Quot.sound}`.
   - **No hiding.** Never turn a *counted* flag into an *uncounted* hidden failure (e.g. hide a
     `respectTransparency` need behind a `with_reducible`/`exact` that the scanner cannot see). The
     opposite lie is also forbidden: never mark a genuinely removable flag non-removable to retire
     it from the removable count. Tracked debt beats hidden debt, always.
   - **Verify before claiming.** Before reporting a debt removed, run the honesty test for its kind
     (for a `respectTransparency` `exact`-tail removal, the authoritative oracle is a seam-check of
     the stored proof term at `.implicit` transparency — a green build does not substitute). Prefer
     a *mechanical* gate check to a human judgement call.
5. **Prefer no debt to tracked debt, and tracked debt to hidden debt.** In that order. If a proof
   can be written without the flag, write it without the flag. If it genuinely needs the flag,
   *keep the flag visible in source and count it* — do not launder it into a side-file or a hidden
   tactic. Only an item that is genuinely irremovable in budget becomes *justified* (§4), and even
   then it stays visible and counted in the strict total.
6. **When a debt cannot be removed in budget, record WHERE the difficulty is — concretely.** This is
   Edison's standing requirement and the reason Part II and `annotations.json` exist. A note that
   says "hard, gave up" is worth nothing. A note that says *"the `calc` step fails because
   `TateCohomology.δ` is typed on the functor-image spelling and composing the compatible-pair isos
   unfolds Mathlib's `quotientToInvariantsFunctor`; the fix is an upstream reducible
   `_obj` lemma (Part IV M?)"* lets the next attempt start where this one stopped. Every
   `removable:false` annotation must carry a note of that quality, and the hardest should graduate
   into a Part IV Mathlib TODO.
7. **Fix bottom-up, by dependency level, and bundle by root cause.** A `respectTransparency` flag
   usually marks one plain `def` sitting between two spellings of one object; the cure is a
   reducibility seam or an API lemma *at that def*, which then unblocks every downstream flag with
   the same root cause. One PR that installs the seam and drops the flags it unblocks tells a
   reviewable story; N scattered one-flag PRs do not. (CFT_clean Part I §4, §6 — carried over.)
8. **Prefer deletion by upstreaming.** The cheapest debt is debt that leaves the repo. If the real
   fix is a Mathlib change (a reducible accessor, a missing lemma, a degree-general API), write the
   Part IV TODO and open the PR; our flag disappears and everyone benefits. "Upstream" means what
   Mathlib should change so our problem becomes easy *and* others gain — not where we stage our
   lemmas.

## 3. Workflow (per contribution)

1. Author or extend the blueprint node; land the Lean statement sorried, anchored to it.
2. Prove in blueprint-dependency order; keep every intermediate green.
3. **Before merge, the reviewer runs the gate** (build green · sorry census non-increasing ·
   axiom-clean on every sorry-free decl · blueprint-anchored · Mathlib-naming lint) and
   **regenerates the dashboard** (`python3 dashboard/generate.py`). **If the diff touches
   `blueprint/src/`, the reviewer also builds the PDF blueprint** from a `/tmp` copy
   (`latexmk -pdf -interaction=nonstopmode -halt-on-error print.tex`). The final-pass `print.log`
   must have no undefined control sequence and no undefined reference; `macros/print.tex` turns
   every `\uses{}` label into an invisible `\ref`, so this also checks the DAG edges. The gate
   does not compile the blueprint. An undefined `\Tr` from lcft-52 broke the PDF on `main` for
   39 merges, until lcft-80 found it.
4. The reviewer reads CFT_clean's `TechDebt.md` for the technique when a debt resembles one solved
   there, records any *new* debt this contribution introduces (with its reason, in
   `annotations.json` and — if it taught us something — Part II), and appends a dated Part III log
   entry. Dashboard and this file move **with** the contribution, never after. Cite a Part II
   bullet by its bold title, never by position ("the previous bullet", "the first two after
   …"): a merge interleaves both sides' bullets and silently re-points a positional reference
   (lcft-u13 revision 1). After a worker resolves conflicts here, re-read every positional
   reference in the merged hunks; a line-multiset check proves no line was lost, not that a
   reference still points where it did. Before committing the ledger, run
   `git merge-tree --write-tree origin/main HEAD` against the *current* `main`: two log entries
   appended at the same point (the end of Part III) always conflict, and the conflict sends the
   branch back to its worker. Place the entry where unchanged lines separate it from `main`'s
   insertions, and record that in a *Placement* line (lcft-u20, lcft-u31, lcft-u43, lcft-u10
   revision 1).

---

# Part II — Field notes

*Lean/Mathlib techniques that cost us something to learn. Add an entry the first time a technique
costs real time — a reducibility seam that worked, a defeq spelling that fought back, a naming
convention Mathlib's linter insisted on, a CFT_clean API whose shape was non-obvious. Group by
topic. Empty at bootstrap; the swarm fills it.*

### Reusing CFT_clean's abstract core

CFT_clean uses its own **profinite** layer-cohomology stack, not Mathlib's finite-group Tate
cohomology — targeting the wrong stack is the first trap to avoid. Shapes recorded while reviewing
the blueprint (task `lcft-00-blueprint`, checked with `#check` against the pinned CFT_clean build):

- **`FormationModule` normality is relative.** Every field quantifies over `V ≤ U` with
  `[((V : Subgroup G).subgroupOf U).Normal]` — `V` normal *in `U`*, not in `G`. So the local
  `inv_{U/V}` must exist for every finite Galois `F_V/F_U` with an arbitrary finite base `F_U`, i.e.
  the whole invariant-map theory must be stated over an arbitrary local field and re-instantiated
  at `F_U`. `res_square` carries a `layerIndex_mul hWV hVU ▸` cast on the `inv U W` side; match it
  exactly rather than restating.
- **`groupCohomology.herbrandG`, `herbrandG_mul`, `cyclic_periodicity`, `herbrandG_eq_one_of_finite`
  need `[CommGroup G]`** plus an explicit generator `σ` (`∀ g, g ∈ zpowers σ`) and, for periodicity,
  a generator `χ` of `Ĥ²(G, ℤ)`. `Gal(L/K)` is only a `Group`: a cyclic Galois group must be given a
  `CommGroup` (e.g. `IsCyclic.commGroup`) *compatibly with its `Group`*, or the statement must be
  transported. Decide this once, in the scaffold, before stating `herbrandG_units`.
  **Decided (lcft-00 revision, `rem:lean-conventions`):** hypothesis `[IsCyclic Gal(L/K)]`, local
  `letI := IsCyclic.commGroup (α := Gal(L/K))`, `χ = groupCohomology.chi0 σ hσ` (`span_chi0`).
  Checked against the pinned build: `herbrandG (Rep.ofAlgebraAutOnUnits K L)` elaborates under that
  `letI` and `herbrandG_eq_one_of_finite` applies (Mathlib's `IsCyclic.commGroup` is built from the
  existing `Group`). The `FiniteCyclic.HerbrandG` / `FiniteCyclic.Periodicity` modules are **not**
  re-exported by `CFT.NumberTheory.ClassFieldTheory.ClassFormations`; import them explicitly.
- **Tate-triviality bridges already exist** — do not re-prove them:
  `groupCohomology.tateTrivial_of_groupCohomology_vanishing` (positive-degree vanishing on every
  subgroup ⇒ `TateTrivial`, all `q : ℤ`), `groupCohomology.tateTrivial_of_isInduced`,
  `groupCohomology.tateTrivial_of_twoConsecutiveDegrees`, `cohomologicallyTrivial_iff_tateTrivial`.
- **The cyclic-target API already exists, so do not re-prove it (lcft-72).** It lives in
  `CFT/NumberTheory/ClassFieldTheory/ClassFormations/AxiomsSubstrate.lean`:
  - `coe_cyclicMul`: `↑(cyclicMul a q _ _ x) = a • ↑x`;
  - `coe_cyclicTarget_cast`: `↑(h ▸ t) = ↑t` along an index equality `m = n`, which is the
    `res_square` cast;
  - `cyclicTarget_cast_cast`, `cyclicTarget_dvd_le` and `cyclicMul_surjective`.

  There is no `coe_cyclicIncl`. Because `cyclicIncl` is `@[implicit_reducible]`,
  `rw [cyclicIncl, AddSubgroup.coe_inclusion]` unfolds it. To compare the two sides of
  `inf_square`/`res_square`, apply `Subtype.ext` and rewrite both sides to `ℚ/ℤ` values with these
  lemmas. CFT_clean's own `invMap_cor_square` does this in a single
  `simp only [cyclicIncl, AddSubgroup.coe_inclusion, coe_cyclicMul, coe_cyclicTarget_cast, …]`.
  Before you write a local cast or coercion lemma about `cyclicTarget`, grep that file. CFT_clean
  itself still carries two private copies, `coe_cyclicTarget_cast_res` and
  `coe_cyclicTarget_cast_defl`. They are CFT_clean's debt, not a pattern to copy.
- **Proving `TateTrivial` from an explicit induced structure (lcft-33, `69f0a77`).** The shape
  that worked for `IsGalois.tateTrivial_ofAlgebraAut`, with no `change`/`erw`/flag:
  `groupCohomology.tateTrivial_of_isInduced ⟨Rep.trivial ℤ G A, ⟨Rep.mkIso (.mk e fun g ↦ ?_)⟩⟩`,
  where `e : M ≃ₗ[ℤ] (G → A)` is a coordinate equivalence (here
  `(normalBasis K L).equivFun.restrictScalars ℤ`). The goal left is `ext x τ` plus a pointwise
  equivariance lemma: the `τ`-coordinate of `g • x` is the `g⁻¹τ`-coordinate of `x`. Prove that
  lemma separately, by `Fintype.sum_equiv (Equiv.mulLeft g)` on the basis expansion. The import is
  `CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.HomTensor`; `…Triviality.Basic`
  does not export `tateTrivial_of_isInduced`. Next time (e.g. `Rep.ofAlgebraAut` restricted to a
  subgroup, or another coinduced module), reuse this shape and do not unfold `TateCohomology.ind`.
- **Specialising `rec_denseRange`/`rec_ker` to `rec_K : Kˣ →* G_Kᵃᵇ` (lcft-90).**
  - *Unfold `localReciprocityMap` once, through `LocalField.localReciprocityMap_apply`, then
    `rw`.* That lemma is proved by `simp only [localReciprocityMap, MonoidHom.coe_mk,
    OneHom.coe_mk]`. Never close a goal about `localReciprocityMap K x` with `rfl`, `Iff.rfl` or a
    bare library term that needs the coercion unfolded. The reviewer measured this at `c2983f1`,
    in scratch files importing the built tree with `set_option profiler true`:
    - `rfl` for the `_apply` statement costs 3.16 s of elaboration and 48 ms of kernel. The
      `simp only` proof stays under the profiler's 0.1 s threshold.
    - `toMul_eq_one` as the whole proof of
      `localReciprocityMap K x = 1 ↔ rec (formationModule K) v = 0` costs 3.12 s of elaboration
      and **40.3 s in the kernel**.

    The worker's diagnosis is that the elaborator and the kernel unfold `recMul`/`rec` before the
    `MonoidHom` coercion (cf. CFT_clean Part II §17 on lazy delta reduction). The landed proofs
    go through `localReciprocityMap_apply` and
    `rw [localReciprocityMap_apply, recMul, toMul_eq_one, rec_ker, …]`, and the whole of
    `Reciprocity.lean` compiles in 21 s. For a range statement, rewrite `⇑rec_K` with
    `funext (localReciprocityMap_apply K)`, fold it with `← Function.comp_def`, then apply
    `Function.Surjective.range_comp`. The worker measured 19 s of kernel for a stated
    `⇑rec_K = f ∘ g` hypothesis instead.
  - *Universal norms, layer by layer.* `rec_ker` and `mem_universalNorms` reduce `rec v = 0` to
    `↑v ∈ normImage (unitsRep K) U` for every open normal `U`.
    `SeparableClosure.mem_normImage_unitsRep_iff` turns each layer condition into membership in
    `N_{F_U/K}(F_Uˣ)`, and `LocalField.mem_universalNormSubgroup_iff` rewrites
    `universalNormSubgroup K` as the same `∀ U`. The comparison of layer norm and field norm
    (`coe_layerNorm_quotientUnitsHom`) chains three library facts with `congrArg … |>.trans`:
    `Rep.norm_comm_apply` for the equivariant bridge `quotientUnitsHom`, then `Equiv.sum_comp`
    along `normalAutEquivQuotient` to reindex `G_K/U` as `Gal(F_U/K)`, then Mathlib's
    `groupCohomology.norm_ofAlgebraAutOnUnits_eq`. The `.trans` chain absorbs the `Rep.res`
    carrier defeq at default transparency, which is the pattern of *Soft debt: `change` before a
    lemma application* (below).
- **`ClassFieldTheory.rec`/`recMul` need `G : Type`** (universe 0) and
  `[IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]`; the domain is
  `ClassFieldTheory.classInv A` (an `abbrev`), not `A.ρ.invariants` spelled by hand.
- **Shared-build trap.** The CFT_clean checkout at `/tmp/reshape-proof` does *not* have every Mathlib
  module prebuilt: `Mathlib.NumberTheory.LocalField.Basic`, `Mathlib.FieldTheory.Galois.NormalBasis`
  and `Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90` had no `.olean` at
  2026-10-30. Neither did the modules behind the reused ramification / Frobenius nodes:
  `Mathlib.RingTheory.RamificationInertia.Basic` (`sum_ramification_inertia_eq_finrank`),
  `…RamificationInertia.Inertia`, `Mathlib.RingTheory.Frobenius` (`arithFrobAt`) and
  `Mathlib.RingTheory.Invariant.Basic` (`stabilizerHom_surjective`).
  `RamificationInertia.Ramification`, `Unramified.LocalRing`/`Locus` and `Ideal.Over` are
  prebuilt (reviewer re-checked the `.olean`s, 2026-10-30). The first scaffold import of the
  missing ones triggers a Mathlib build inside the shared package — budget for it (and never
  `lake clean` there).
- **Evaluating CFT_clean's character isos: use its `_apply_of` lemmas, do not unfold (lcft-92).**
  - `ClassFieldTheory.hOneQModZIsoHom_apply_of` (`FiniteReciprocity/Inflation.lean`):
    `(hOneQModZIsoHom G).hom.hom w (ofMul (Abelianization.of x)) = (H1IsoOfIsTrivial QZMod).hom w (ofMul x)`.
  - `TateCohomology.homAbelianizationAddEquiv_apply_of` (`TateCohomology/Transfer.lean`): the
    `Gᵃᵇ`-factorisation step it is built on.
  - `TateCohomology.hOneQModZIsoHom_apply`: the `rfl` unfolding to `homAbelianizationAddEquiv`.

  The first one `rw`s directly on the `.hom.hom` spelling this repo uses (measured at lcft-92). The
  `ConcreteCategory.hom` spelling on its right-hand side is absorbed by the following
  `ofMul_zpow`/`map_zsmul` and the closing `exact`. lcft-92 re-derived it inline with a
  `conv_rhs => rw [← e.symm_apply_apply ψ]; rfl` trick. That was sent back, and revision
  `c581eaf` retired it by naming the lemma in the closing `rw` chain (−12 lines). Before unfolding
  any CFT_clean iso by hand, run `grep -rn "<isoName>_apply" /tmp/reshape-proof/CFT`.
- **Evaluating `finiteRec` against characters: abstract the normaliser (lcft-92).** Prove the
  characterising identity once, for an abstract additive `I : H²(G, C) →+ ℚ/ℤ` with
  `I([c]) = 1/#G`. The lemma is `ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv`:
  `χ(rec_G(a)) = I(f_a* δχ)` for `f_a = Rep.intHomOfInvariant C a : ℤ → C`. Then specialise.
  The steps:
  - CFT_clean's `invTop` agrees with any such `I` by cyclicity: `isFundamentalClass_iff` +
    `AddSubgroup.mem_zmultiples_iff`, then `map_zsmul` and `invTop_tateClass`. So a concrete
    `inv_{L/K}` plugs in without unfolding CFT_clean's `inv`.
  - The cup-product step `f_*(1) ∪ β = f_*(β)` is `tateCup_isTateCup.functorial` with the square
    `(f ⊗ 𝟙) ≫ trivPairing C = trivPairing ℤ ≫ f`. That square is `rightUnitor_naturality f` after
    `tensorHom_id`. Then apply `tateCup_left_unitor`.
  - `ρ(rec(a))` is the class of `a`: unfold `finiteRec`/`recProjection`/`reciprocityIso`/`rhoNormQuot`
    and close with `Iso.inv_hom_id_apply`.

  CFT_clean states its finite-reciprocity API under `Fintype G`. A lemma that takes `[Finite G]`
  must install `let : Fintype G := Fintype.ofFinite G`. That `let` is load-bearing: removing it
  breaks instance synthesis at three sites (measured at lcft-92).
- **`1 • x = x` on a `Rep ℤ G` / `ModuleCat ℤ` carrier: name the carrier's module instance
  (lcft-92).** The scalar action of `ℤ` on the carrier of `C : Rep ℤ G` comes from `C.hV2`, and on
  `X : ModuleCat ℤ` it comes from `X.isModule`. Both are opaque structure fields, so neither is
  defeq to the canonical `zsmul` action that instance search picks
  (`instMulActionIntOfSubtractionMonoid`, the action behind `AddCommGroup.toIntModule`); they are
  only propositionally equal, because `Module ℤ` is a subsingleton. As a result the generic lemmas
  fail. The two failures, measured at the `c581eaf` re-review in scratch copies of
  `Reciprocity.lean`:
  - `exact one_smul ℤ _` fails with *synthesized type class instance is not definitionally equal to
    expression inferred by typing rules*: Lean synthesizes `instMulActionIntOfSubtractionMonoid`
    but the goal carries `C.hV2.toMulAction`.
  - `exact one_zsmul _` fails as well: the instance problem is stuck, or the type does not match at
    the `DistribMulAction.toDistribSMul` instance.

  What works is passing the instance: `exact @one_smul _ _ _ C.hV2.toMulAction _`, or for a
  `ModuleCat` vertex `exact @one_smul _ _ _ (tateCohomology (𝟙_ (Rep ℤ G)) 0).isModule.toMulAction _`.
  Both sites are in `hOneQModZIsoHom_finiteRec_H0Iso_inv`. The explicit `@` is **not debt**: it is
  neither a seam nor a transparency flag, and the scanner rightly ignores it. It is the same root
  cause as lcft-93's `AddMonoidHom.toIntLinearMap` trap (*Maps out of `Br(K)`*, below). Next time,
  write the `@` form at once and do not search for an instance-free spelling.

### Lake / repository layout

- **An empty `lean_lib` source directory must be tracked.** `lakefile.toml` uses
  `globs = ["LocalClassFieldTheory", "LocalClassFieldTheory.+"]`. Git does not track empty
  directories, so a fresh clone has no `LocalClassFieldTheory/`, and the `.+` glob then fails:
  `lake build` stops with `error: no such file or directory … /LocalClassFieldTheory` and
  `build failed`. The reviewer reproduced this on 2026-10-30 by deleting the directory in a fresh
  clone. `LocalClassFieldTheory/.gitkeep` (commit `711788a`) prevents it. Keep it until the first
  content module lands; deleting it then is optional and harmless. Next time: test the gate from a
  `git clone`, not only in the working tree, after any change to a `lean_lib` glob.
- **Do not run `lake` commands in parallel here (lcft-96 review).** Every `lake` call rewrites
  each shared package's `remote.origin.url` in its `.git/config` (see *Fixed-field scalar towers,
  and how to ablate an instance telescope*). Concurrent calls race for `.git/config.lock`: two of
  three parallel `lake env lean` scratch compiles died before elaborating, with `error: could not
  lock config file .git/config: File exists` and exit 1. No stale lock was left. Run probes
  serially, in one background job that loops over them.
- **Create the scratch directory in its own command (lcft-96 review).** A rejected tool call runs
  nothing, so a `mkdir` chained into it never happens; the next `cd` into the missing directory
  fails, and a heredoc then writes the probe into the worktree. The generator and the aggregator
  check scan only `LocalClassFieldTheory.lean` and `LocalClassFieldTheory/`, so a stray root-level
  `.lean` cannot move the gate, but it dirties the tree the pre-merge gate sees. Run
  `git status --short` after every probe batch.

### Scaffolding: sorry-valued data must be *pinned*

- **A sorry-valued `def` is only as honest as the spec that pins it.** Task lcft-01 allowed
  "definitions whose value is the deliverable" to be `:= sorry`, provided the type is faithful.
  The type alone does not encode a blueprint node that *defines* the object as a specific
  composite ("the transport of `inv_{F_V/F_U}` along the bridge", "evaluation at Frobenius",
  "induced by the compatible pair"). Ask of every sorry-valued def: *which anchored theorem
  determines its value uniquely?* A compatibility square is not enough on its own. Any
  automorphism that commutes with the square still satisfies it. Negation, for example,
  commutes with `cyclicIncl` and `cyclicMul`, so `-layerInv` satisfies `layerInv_inf` and
  `layerInv_res` too, and the reciprocity sign is then undetermined. Two sorry-valued defs
  related only to each other are worse still:
  `galMaximalUnramifiedEquivZHat_frobenius` is satisfied by setting
  `frobeniusMaximalUnramified := equiv.symm 1`.
- **Prefer "real data + sorried `Prop` obligation" to sorry-valued data.** The lcft-01 scaffold
  already does this well in places: `groupCohomologyUnitsIso` is
  `asIso (map v_L) sorry`, and `unitsRepInvariantsEquiv` is `AddEquiv.ofBijective <explicit map>
  sorry`. The value is then fixed by construction, and the hole is only the property. Use this
  pattern whenever the blueprint says *defined as*. Keep a bare `:= sorry` value only for a
  genuinely existential deliverable (`valuativeRelOfFinite`, pinned by its uniqueness theorem).
  Also allowed: a value fully determined by a spec lemma (`addVal`, pinned on generators by
  `addVal_integer`).

- **Patterns that pinned the lcft-01 values (revision `a4f39be`). Reuse them:**
  - *Iso induced by a compatible pair*: `(@asIso _ _ _ _ (groupCohomology.map f φ n) sorry).symm`.
    Here `f` is the explicit group map and `φ` the explicit coefficient morphism, with
    equivariance proved (`layerCoeffUnitsHom`, `quotientUnitsHom`). Only `IsIso` stays open.
  - *Map induced on a quotient*: `MulEquiv.ofBijective (QuotientGroup.lift N f hker) sorry`.
    Prove the kernel condition `hker` when it is cheap (`layerMulEquiv` does), and leave only
    bijectivity sorried.
  - *Composite landing in a subgroup*: `AddEquiv.ofBijective (AddMonoidHom.codRestrict f S sorry)
    sorry` (`invUnramified`). The landing obligation and bijectivity become two honest holes.
  - *Transport along an equality of indices*: `AddEquiv.addSubgroupCongr (congrArg cyclicTarget h)`
    (`layerInv`). This is better than `▸`, because it leaves a named, rewritable equivalence.
  - *A cocycle representing a class*, for APIs such as `finiteRec` that take a cocycle: use
    `(ModuleCat.epi_iff_surjective (H2π A)).1 inferInstance u`, then `.choose`. Transfer the
    class-level hypothesis with `rw [← hc.choose_spec] at h` (`normResidueMulEquiv`).
  - *Sorry-free bridge from CFT_clean*: `H2TrivialIntAddEquiv` is built from
    `TateCohomology.hTwoZIsoHOneQModZ ≪≫ H1IsoOfIsTrivial`. Building it from that exact `δ` is
    what made the reciprocity sign check (`rem:sign-convention`) a definitional matter and not a
    comparison of two connecting maps. Next time, build on the `δ` of the CFT_clean identity you
    will later have to match.
- **Existential sorry-valued data that is still open (honest, but watch it).** These have a bare
  `:= sorry` value (`addVal` is no longer on this list: lcft-10 built it, see the "Soft debt"
  and Part III lcft-10 notes): `inv`, `brauerAddEquiv`. Each is pinned by an anchored
  spec: `inv_eq_invUnramified_of_inf_eq`,
  `brauerAddEquiv_apply_layer`. (`frobeniusMaximalUnramified` and `galMaximalUnramifiedEquivZHat`
  left this list at lcft-25, `b7ba12e`: the first is the explicit glueing of the compatible
  `Frob_{Kₙ/K}` by `Subalgebra.iSupLift`, the second the inverse of the continuous bijection
  `Ẑ → Gal(Kⁿʳ/K)`, `k ↦ Frob ^ k`, from `ProfiniteCompletion.lift`.) (`valuativeRelOfFinite` left this list at lcft-11, `5d9571b`: it is now the
  explicit relation `x ≤ᵥ y ↔ N_{L/K} x ≤ᵥ N_{L/K} y`, with spec `vle_valuativeRelOfFinite_iff :=
  Iff.rfl`. That is the right way to retire existential data. Give the blueprint's formula as the
  value, put the hard property, here the ultrametric inequality, into a `Prop` field, and the spec
  lemma becomes `Iff.rfl`.) `IsUnramified.unitsRepIsoBiprod` and the two `unitsFiltrationGraded*Iso` have a
  docstring formula (`x ↦ (xπ^{-v(x)}, v(x))`, `1+πⁱx ↦ x̄`) that the value does not carry. Only
  the iso's *existence* is used downstream (cohomology computations), so the statement is
  honest. But the proof task for `thm:units-split` / `thm:units-filtration-graded` should build
  the docstring's map, or drop the formula from the docstring (task follow-up (c)).

- **A numeral in a pinned statement can elaborate in the wrong type (lcft-25).** The scaffold
  pinned `galMaximalUnramifiedEquivZHat_frobenius` as `… = etaFn (GrpCat.of (Multiplicative ℤ))
  (Multiplicative.ofAdd 1)`. The expected argument type `↑(GrpCat.of (Multiplicative ℤ))` unifies
  with `Multiplicative ?α` at `?α := ↑(GrpCat.of (Multiplicative ℤ))`, so `1` is the *group
  identity* `ofAdd 0`, and the right-hand side is `1 ∈ Ẑ`. The statement then says `Frob = 1`,
  which is false (`frobeniusMaximalUnramified_ne_one`). The reviewer confirmed this with
  `pp.explicit` (`@OfNat.ofNat ↑(GrpCat.of …) 1 (One.toOfNat1 instOneMultiplicativeOfZero)`), and
  a scratch disproof compiles. The census counted it as an honest hole for the whole scaffold
  lifetime. *Next time:* in any statement that feeds a numeral to `Multiplicative.ofAdd`/
  `Additive.ofMul` (or any `Equiv` between type synonyms), ascribe the numeral's type
  (`Multiplicative.ofAdd (1 : ℤ)`). When reviewing a scaffold, `#check` the statement with
  `set_option pp.explicit true` for every numeral sitting under a type-synonym coercion.
  *Re-review addendum (`d19f1f3`).* With the ascription, `pp.explicit` shows
  `@Multiplicative.ofAdd ↑(GrpCat.of (Multiplicative ℤ)) (1 : ℤ)`: `?α` is still the carrier, and
  the raw `1 : ℤ` is accepted at `↑(GrpCat.of (Multiplicative ℤ))` only by the defeq
  `Multiplicative ℤ = ℤ`. The value is the generator, so the statement is correct. The proof
  closes by `zpow_one` after `toAdd (ofAdd (1 : ℤ)) = 1`. It still crosses the synonym by defeq. A
  cleaner spelling, if the statement is touched again, is `etaFn _ (Multiplicative.ofAdd 1 :
  Multiplicative ℤ)`, which should elaborate at `?α := ℤ`. Not sent back: the review authorised
  this exact pin. Optional follow-up only.

### Soft debt: `change` before a lemma application

- **Removal vs relocation: the bar for retiring a soft site (adopted at lcft-u0, 2026-11-01;
  CFT_clean Part II §8 and §20).** A `change`/`convert` is retired only when the step then holds
  without the restatement: `rw`/`simp only` with a named lemma (an existing one, the definition's
  equation lemma, or a new `rfl` `_apply`/`coe_…` lemma shipped beside the definition), or the
  deletion of a `change` that does nothing. A term that typechecks only because unification
  unfolds the same definition at default transparency (`exact`/`refine` of a `.trans` chain,
  `Eq.subst (motive := …)`, `▸`, `show`, an ascription, `have h : <restated type> := …`) removes the
  scanned marker but not the crossing: a *relocation*, i.e. hidden debt (Part I §2.4, *No
  hiding*). Several bullets below describe their fix as unification up to defeq (lcft-01's bare
  `exact`s, lcft-10's term, lcft-15's `LinearMap.ext … Units.ext`, lcft-93's `.trans`), and so do
  the lcft-54 (`≪≫`) and lcft-57 (a term passed to `exact`) retirements in the mirror. By this bar
  each is a relocation unless its crossing is reducible, and none has been measured. They stay
  retired (no scanned marker) and are not re-opened unmeasured; a seamcheck sweep of those
  declarations would settle each (not filed). *The oracle* (as the Track A tasks state it since
  lcft-u0 revision 1, `8ccb064`): the **minimised** seam-checker row of the touched declaration,
  before and after. Take it on a built tree with CFT_clean `scripts/seamprobe.py`, calling
  `probe(module, decls)` from Python (it returns `(rows, output, timed_out)`; its own `main` cuts
  rows at 400 characters). Compare `needs`, not `needs_ours`, since only `CFT.*` counts as "ours".
  A retirement stands when no constant the site unfolded is left in `needs`, and any constant the
  after-row gained is explained: a minimised set is minimal, not unique, so a crossing can move to
  a sibling constant. Measured costs: 4 to 86 s per module for the touched declarations. A
  whole-module `dashboard/tools/seamcheck.py --repo . --jobs 1 --cache none --upstream superset`
  run is the overview only: a row with no `CFT.*` constant is not minimised there, so a constant
  absent from it is settled and a present one is not (`ConcreteCategory.hom` is in
  `FiniteField.tateTrivial_units`' 87-constant superset row and not in its 37-constant minimised
  row). **Print `captured` and `default` with every row.** A `captured: false` row (NOT-CAPTURED:
  the superset check of the recorded set failed) has an unminimised trace for `needs`. A
  heartbeat `DEFAULT-FAIL` row (`default_hb`) records only a prefix, so an absence proves nothing
  (CFT_clean §20, slab 13). Neither row is evidence for a retirement: take it to the reviewer.
  NOT-CAPTURED rows are common here: 3 of the 14 FAIL rows of `Foundations.Basic`
  (`ker_addVal`, `addVal_integer`, `addVal_surjective`; superset run at `8ccb064`). The snippet
  in the Track A tasks prints only `name`, `status` and `needs`, so add the two fields. A
  tactic-level `with_reducible` probe is a pre-filter only: CFT_clean §20 (*Oracles
  that do not work*) measured that the tactic-level `with_implicit` probe misses seams in
  application arguments, where the elaborator raises transparency (`exact ⟨…, rfl⟩`,
  `rw [show … from rfl]` and `obtain` pass it and fail the term-level check), and `with_reducible`
  is a probe of the same kind (CFT_clean Part III §G9: a `with_reducible exact` probe passed a
  removal that seamcheck failed). A `def` has no row (the checker takes Prop-typed constants and
  skips the `_proof_i` auxiliaries holding a definition's obligations); state the step as a named
  theorem beside the definition to measure it. Next time a replacement is "reviewer-verified",
  record which of the two kinds (removal or relocation) it is, with its row.
- **Measure the constant a relocation crosses before naming it (lcft-u0 revision 1).** The
  `FiniteField.tateTrivial_units` note said its replacements unify through "the
  `ConcreteCategory.hom (ModuleCat.ofHom …)` wrapper". The minimised row has no wrapper constant;
  it has `Rep.norm`, `Representation.norm` and `Rep.applyAsHom`, the maps the `change`s restate.
  A root-cause lemma aimed at the wrapper would have missed. Read the row first, then look for the
  `_apply` lemma of the constant it names.
- **A `simp only` of `:= rfl` lemmas is a `change` in disguise; `simp -implicitDefEqProofs only`
  is not (lcft-u13, measured; reviewer-reproduced at `45ccece`).**
  - *Mechanism (Lean v4.35 source).* Every theorem whose body is written `:= rfl` is tagged
    `@[defeq]` (`Elab/MutualDef.lean`, `view.markDefEq`). The tag is validated by
    `validateDefEqAttr` at `.default`/`.all` only (`DefEqAttrib.lean`). So
    `Subrepresentation.subquotient_apply_mk` is `@[defeq]` (`#print` shows it), although its
    sides are not defeq at `.implicit`: `subquotient` is semireducible. With simp's default
    `implicitDefEqProofs := true`, a rewrite by a `@[defeq]` lemma emits no proof
    (`Simp/Rewrite.lean`, `useImplicitDefEqProof`). When every lemma of a call is `@[defeq]`,
    the call is definitional and replaces the goal through the same `id` cast as a `change`.
  - *Measured at `exists_tateTrivial_unitsSubgroup`* (minimised rows, `captured`, `default-ok`):
    the `change` gives 58 needs. The recorded plain `simp only` of nine `@[defeq]` lemmas gives
    the same 58, in the same order, `Subrepresentation.subquotient` included. With
    `simp -implicitDefEqProofs only [same list]` the row has 28 needs, a subset, without
    `subquotient`. The option makes simp put each lemma's proof into the term (`Eq.mpr (id h) b`,
    `h` built from the nine lemma applications). Each defeq then sits in its own lemma's `rfl`,
    beside its definition, which is the bar for a retirement.
  - *The spelling of the lemma is not the fix.* The lcft-u13 worker measured the lemma proved
    `by rfl` (no tag) with plain `simp only`: 55 needs. Only `subquotient`,
    `Representation.quotient` and `Submodule.mapQ` leave the row, because Mathlib's `@[defeq]`
    lemmas in the chain (`quotEquivOfEq_mk`, `quotKerEquivOfSurjective_apply_mk`, `mkQ_apply`, …)
    still enter as casts. The option covers every lemma of the call, and it still does if
    lean4#13557 lands (CFT_clean M43: no auto-tag on `:= rfl`).
  - `dsimp` is definitional by construction. So a `dsimp`/`dsimp only` replacement of a `change`
    that crosses a definition at default transparency is always a relocation. `rw [foo_apply]`
    is not affected: `rw` always puts `foo_apply` into the term.
  - To check a tag, use `Lean.defeqAttr.hasTag env n`, or `#print`. `:= (rfl)`, `by rfl` and
    `Eq.refl _` get no tag (CFT_clean Part II, *`@[defeq]` vs `@[backward_defeq]`*).
  - A scan of every constant's value (`getUsedConstants`) cannot see a `@[defeq]` lemma that
    `simp`/`dsimp` used with implicit proofs. So the scan under-reports a simp lemma's users.
  - The option is Mathlib's: 5 uses at the pin, and `NumberTheory/Padics/HeightOneSpectrum.lean`
    L272 has the same `simp -implicitDefEqProofs only […]` form. It is not scanned and is not
    debt, because it makes the stored term name its lemmas. Comment it at the site, as lcft-u13
    did. CFT_clean's ledger does not have this trap yet.
  - **Next time:** a Track A retirement through `simp`/`dsimp` with `rfl` lemmas needs the
    after-row like any other. If the row still holds the constant, add `-implicitDefEqProofs`
    and re-measure before keeping the site.
- **A constant of the site's set that stays in the after-row: locate its carrier with an
  `assume` what-if (lcft-u13 review).** A minimised row is the union over the whole proof, so a
  constant that the site shares with another step stays after an honest retirement. To tell
  "moved" from "shared", probe the after-tree again with
  `seamprobe.probe(module, [decl], assume)`, where `assume` is the after-row minus that one
  constant. The row's `err` then names the first application that still fails, i.e. the step
  that needs the constant. Read only `err`: the `needs` of such a run still lists the assumed
  constants. At `exists_tateTrivial_unitsSubgroup`, withholding `Submodule.subtype` fails at
  `hx : x ∈ Submodule.comap V.toSubmodule.subtype … ≠ Additive.toMul ↑x ∈ S s`, and withholding
  `LinearMap.codRestrict` fails at `fun σ x hx => hSσ s σ ↑x hx`. Both are the field of the
  definition of `F`, which the edit does not touch, so the crossing at the site is gone, not
  moved. Cost: 91 s per run there.
- **A named lemma at the site is necessary, not sufficient: the row must lose the constant
  (lcft-u11; the reviewer reproduced every row below).** In `isGalois_fixedField_of_normal`,
  `change x = τ (τ⁻¹ x)` unfolded `τ'.1 = ((fixingSubgroupEquiv F_U).symm τ).1` back to `τ`.
  - *The local swap was a relocation.* Replacing it with Mathlib's
    `rw [coe_fixingSubgroupEquiv_symm_apply, ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]` compiles and removes the scanned marker, but the minimised row stays
    identical to the before-row: 15 needs, with all of `IntermediateField.fixingSubgroupEquiv`,
    `MulEquiv.symm` and `AlgEquiv.restrictScalars`. The same unfolding is also crossed by
    sibling steps (`hσV` reads `σ'.1 y = y` off `σ y = y`, and the final `exact h`), so fixing
    one step moved nothing.
  - *What worked: one forward identification for hypothesis and goal.* Write the group elements as
    images of the *forward* equivalence (`obtain ⟨σ, rfl⟩ := e.surjective σ`, the same for `τ`).
    Fold the conjugate into one image with `rw [← map_inv, ← map_mul, ← map_mul]`. Then
    `rw [mem_fixingSubgroup_iff, coe_fixingSubgroupEquiv_apply] at hσ ⊢` does the
    identification by an `rfl` lemma, and no `symm` is left. The row went from 15 to 8 needs.
  - *The equation lemma of an `implicit_reducible` def.* `layerIndex_eq_finrank`'s `change`
    unfolded only `layerIndex`. That is not a seam (the row is the same before and after, and
    `layerIndex` is in neither), and `rw [layerIndex]` retires the marker.
  - *A NOT-A-PI gained by `obtain ⟨x, rfl⟩ := e.surjective y`, and its cure (optional).*
    Applying a `Function.Surjective` proof to an argument unfolds the plain def
    `Function.Surjective` at default transparency (CFT_clean Part II §8, the membership-as-function
    bullet). The reviewer measured CFT_clean's cure here, on a `/tmp` copy (not committed):
    `have he := (fixingSubgroupEquiv F_U).surjective`, then
    ```lean
    refine (InfiniteGalois.normal_iff_isGalois L).1
      ⟨he.forall.2 fun σ hσ => he.forall.2 fun τ => ?_⟩
    beta_reduce at hσ ⊢
    ```
    with the rest unchanged. It compiles, and the row drops `Function.Surjective` (7 needs, all
    already in the before-row). Not requested: the crossing is of a Mathlib def, of the same kind
    as the `Function.Injective` it replaced; the `obtain` form is the Mathlib idiom; and this repo
    counts no Mathlib-def seams. The probe did not check whether `beta_reduce` is needed. Use
    the cure where an `ours` seam is at stake.
  - Next time: if the proof keeps unfolding `e.symm x`, write the elements as `e`-images and use
    the forward `coe_…_apply` lemma. Compare the full row before and after; a missing marker is
    not evidence.
- **An `abbrev` that is a functor's `map`: fold it with the functor's `@[simps]` `_map` lemma,
  and `#synth` the instance before writing one (lcft-u14; every claim below reviewer-reproduced
  at `f18cfc0`).** `groupCohomology.map_id_zsmul_apply` restated `groupCohomology.map
  (MonoidHom.id G) (n • 𝟙 A) i` (an `abbrev` for `homologyMap (cochainsMap …) i`) as
  `(homologyFunctor _ _ i).map ((cochainsFunctor ℤ G).map (n • 𝟙 _))`, so that the
  `Functor.map_zsmul` of two additive functors could fire.
  - *What worked.* `rw [← groupCohomology.functor_map, Functor.map_zsmul,
    CategoryTheory.Functor.map_id]`, then the old closing `rfl`. Mathlib's `@[simps]` lemma
    `functor_map : (functor k G n).map φ = map (MonoidHom.id G) φ n`, read backwards, folds the
    `abbrev` into one functor, so one additive functor does the work of two. Row: 3 needs → 1.
  - *The crossing left is inherent, and minimal.* The after-row keeps `groupCohomology.functor`:
    `functor_map` is stated at `(functor k G n).obj A ⟶ (functor k G n).obj A`, while the goal's
    `ModuleCat.Hom.hom` sits at `groupCohomology A i`, the type of `z`. So the rewrite's motive
    crosses the `obj` field (`functor_obj`, `rfl` by `@[simps]`). No `rw` retypes `z`, so every
    elementwise use of the functor API at `z : groupCohomology A i` pays this: one projection of
    a Mathlib structure, against three definitions before. The same mismatch blocks named lemmas
    after the rewrite: `rw […, ModuleCat.hom_zsmul]` finds no instance of its pattern, and Lean
    says the target "is not type-correct under the `implicit` transparency level"; `simp
    [← groupCohomology.functor_map, Functor.map_zsmul]` stops at `(n • 𝟙 ((functor ℤ G i).obj
    A)).hom z = n • z`. So the closing `rfl` stays, as in the old proof.
  - *Check for the instance before writing it.* The lcft-u0 text, and the lcft-u0 reviewer's
    flag-free measurement (Part III, the lcft-u0 entry), asked for a new
    `(groupCohomology.functor k G n).Additive`. Mathlib at the pin has only
    `PreservesZeroMorphisms` (`Functoriality.lean` L542–544, under Mathlib's flag). But CFT_clean
    already declares exactly this instance, flag-free and at Mathlib generality:
    `TateCohomology.groupCohomologyFunctor_additive` (`CFT/RepresentationTheory/Homological/
    TateCohomology/ChangeOfGroup.lean` L68–73, docstring "Single home for this instance"). It is
    in scope in `InvariantMap.Unramified` through the existing imports: `#synth
    (groupCohomology.functor ℤ G 2).Additive` returns it, and the new proof's term uses it. A
    second instance would duplicate CFT_clean API. Its own row (CFT_clean; not counted here)
    carries the defeq at the definition, where it belongs: `groupCohomology`,
    `groupCohomology.functor`, `groupCohomology.cochainsFunctor` (reviewer-reproduced). Next
    time a task says "add an instance", `#synth` it first, in the target module with its
    imports. A scratch `instance` that compiles proves nothing here: Lean accepts a second
    instance of a class that already has one, so the lcft-u0 measurement could not see this.
    Search CFT_clean as well as Mathlib: here `grep -rn "functor k G' n).Additive"
    /tmp/reshape-proof/CFT` finds it, at `ChangeOfGroup.lean` L69.
  - *Name trap.* Under `open CategoryTheory`, the short `Functor.map_id` elaborates to the root
    monad law `(fun x => id <$> x) = id`, and the rewrite fails with no occurrence of `fun x =>
    id <$> x`. Write `CategoryTheory.Functor.map_id`. `Functor.map_zsmul` has no root twin and
    may stay short.
  - *Seamcheck blind spot: the top-level judgement.* The `strict` walk re-checks application
    arguments (and `let` values) only; it never checks the stored value's type against the
    declared type. A morphism-level helper `map (MonoidHom.id G) (m • 𝟙 A) n = m • map (MonoidHom.id
    G) (𝟙 A) n := (groupCohomology.functor ℤ G n).map_zsmul` gets an `OK` row, and so does its user
    `by simp [that helper]`. Yet the helper's term matches its statement only by unfolding
    `functor`: `isDefEq (← inferType v) ci.type` is false at `.reducible` and `.implicit`, true at
    `.default`. That is a relocation the checker cannot see. Whenever a proof is a bare term,
    check the top-level judgement too, with a plain probe. Read the value as seamcheck does,
    by matching `.thmInfo t => t.value`: at this toolchain `ConstantInfo.value?` returns `none`
    for a theorem (measured; `getConstInfo` and `env.find?` alike). The kept `rw` proof passes
    the check at all three transparencies, because the `Eq.mpr` of the `rw` carries the goal.
- **`rw`, not `simp only`, for `rfl` lemmas; and isolate a `convert` before judging it
  (lcft-u16; every row below reviewer-reproduced at `b52c814`).** `frobenius_restrict` closed the
  side goal of its `convert h using 1` with `exact AlgEquiv.restrictNormal_commutes _ M (x : M)`,
  which unifies through `τ = restrictNormalHom M (restrictScalarsHom K Frob)` and through `h`'s
  `MulSemiringAction.toAlgHom`.
  - *`simp only [rfl lemma]` is a relocation.* With the same named lemmas (the equation lemma of
    `restrictNormalHom`, `MonoidHom.mk'_apply`, `restrictScalarsHom_apply`,
    `restrictScalars_apply`, …) in one `simp only`, the full row has 22 needs, 13 more than the
    `rw` form (the `MulSemiringAction.to*` chain, three `symm`s, `MulAction.toPerm` among them).
    Simp applies an `rfl` lemma as a dsimp step, so no proof of it enters the term, and the
    checker charges the unfolding. Measured with `getUsedConstants`: the `rw` term contains
    `AlgEquiv.restrictNormalHom.eq_1`, `restrictScalarsHom_apply` and `restrictScalars_apply`,
    the `simp only` term none of them. This is CFT_clean §20's rule (re-learned by many tasks
    there), measured here for the first time. One exception, measured: an `rfl` lemma whose defeq
    is at instance transparency costs nothing under `simp only`. `coe_smul_integer` restates the
    `smul` field of our instance `integerMulSemiringAction`; it is in neither term, and the
    closer's isolated row is `OK` with it in the `simp only`.
  - *A soft `convert` need not be the crossing.* Isolated as a lemma (hypothesis `h`, conclusion
    the goal), the old closer FAILs with 9 needs, and the new one is `OK` under `convert h using 1`
    and under the hand-written `Eq.subst (motive := (· ∈ 𝓂[N])) (Subtype.ext ?_).symm h` alike.
    The crossing was the closing `exact`. Once named lemmas close the side goal, the `convert` is
    a congruence closer, and the key was re-classified idiomatic. Next time a soft `convert` is in
    question, isolate it first: state the step as a lemma whose proof keeps a goal around it
    (`convert`/`rw`/`Eq.mpr`), never a bare `exact`, whose top-level judgement the checker does not
    see (the lcft-u14 bullet above).
  - *A Mathlib gap behind the `rw [AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply]`.* Mathlib's
    `AlgEquiv.restrictNormalHom_apply` is stated only for `E : IntermediateField F K₁`. For a
    normal `E` with `[Algebra E K₁]` the step must unfold the Mathlib definition by its equation
    lemma, as Mathlib's own `restrictNormalHom_comp`/`restrictNormalHom_id` proofs do. A general
    `restrictNormalHom E σ = σ.restrictNormal E` (`rfl`) would make it one named step here and in
    `galoisUnitsMap_comp`. Part IV candidate, not numbered here (numbers through M18 are reserved
    by lcft-u40..u44, and lcft-u44 assigns them).
- **Seams on this repo's own definitions are measured, not counted (lcft-u0 revision 1 re-review,
  `8ccb064`).** The scanner counts seam *markers* (Part I §1), and seamcheck counts a constant as
  "ours" only when it is declared under `CFT`. A proof term that crosses one of our own plain `def`s
  at default transparency is therefore invisible to both counts. It is hidden debt by CFT_clean's
  standard (§20), though ordinary in Mathlib. The rows identify such constants:
  `needs_modules` maps each need to its declaring module, so select the needs declared in a
  `LocalClassFieldTheory.*` module. Measured so far:
  - `LocalField.exists_isSplittingField_finrank_eq` (`Unramified/MaximalUnramified.lean`):
    minimised and captured, so load-bearing. It needs `LocalField.inertiaDeg`
    (`Foundations/Basic.lean` L469, `:= (𝓂[L]).inertiaDeg 𝒪[K]`). The visible candidate is
    `hfin := (Ideal.inertiaDeg_eq_of_isMaximal 𝓂[K] 𝓂[L]).symm`, used at type
    `… = inertiaDeg K L`. That is not lcft-u17's site.
  - `Foundations.Basic` (superset run): `ker_addVal` (`LocalField.addVal`) and
    `addVal_surjective` (`LocalField.addValFun`, `LocalField.addVal`) are NOT-CAPTURED, so their
    trace decides nothing. `addValFun_div` (`LocalField.addValFun`) and
    `ramificationIdx_mul_inertiaDeg` (`LocalField.ramificationIdx`, `LocalField.inertiaDeg`) are
    unminimised superset rows, so a present constant is not settled.
  - `LocalField.exists_tateTrivial_unitsSubgroup` (`InvariantMap/Order.lean`; lcft-u13 review,
    `45ccece`): minimised and captured, before and after the lcft-u13 edit. It needs three
    plain `def`s of its own module: `LocalField.normalBasisLattice` (L79),
    `LocalField.NormalBasisLatticeBound` (L96) and `LocalField.normalBasisUnits` (L366). A
    what-if that withholds all three (the bullet *A constant of the site's set that stays in
    the after-row*, above) fails first at `hSanti` (L548–549). There `hu : x ∈ S t` is
    passed where `normalBasisLattice_antitone` wants
    `↑↑x - 1 ∈ normalBasisLattice K L ϖ (N + t)`. The cure is `mem_normalBasisUnits.1 hu`, the
    `Iff.rfl` lemma at L372. The other carriers were not located. The row's own err head is a
    different crossing: the statement's `Additive.ofMul u ∈ V` (`SetLike.instMembership` at the
    carrier `↑(integerUnitsRep K L)` against `Additive 𝒪[L]ˣ`). Not filed; lcft-u35 rewrites a
    different step of this proof (`hopen`).
  The cure, where one is wanted, is the definition's equation lemma (`rw [inertiaDeg]`) or a
  `_def`/`_eq` lemma beside the definition, the same bar as for soft sites. **Where the
  difficulty lies:** no census exists. Seamcheck needs an "ours" set for this repo's modules (or a
  post-filter on `needs_modules`), and its NOT-CAPTURED rows must be settled one by one. Not filed:
  such a census is outside lcft-u0's Tracks A–D (an operator decision).
- **Unfolding a `codRestrict`/`ofBijective` equivalence in a *later* proof: write the `rfl`
  `coe_…_apply` lemma, don't `change` (lcft-41).** `invUnramified_galoisUnitsMap` needs both sides
  of `↑(invUnramified … x)` as the composite `H2TrivialIntAddEquiv (v_* x) (ofMul Frob)`. A
  five-line `change` does it once; `theorem coe_invUnramified_apply … := rfl` (stated with
  `(groupCohomology.functor ℤ G 2).map (unitsShortComplex K L).g`, so `groupCohomologyUnitsIso`'s
  `asIso` is already unfolded) does it for every client, and `rw [coe_invUnramified_apply]` then
  runs. Reviewer-verified. Next time a def is built as `AddEquiv.ofBijective (codRestrict …)`,
  ship its `coe_apply` `rfl` lemma in the same commit.
- **When `rw` with the `rfl` `_apply` lemma cannot fire, chain it with `.trans` instead of
  `change` (lcft-93).** `brauerInv_injective`/`_surjective` each restated a goal or hypothesis
  about `(brauerInv K).hom (…)` in the unfolded form `↑(inv K F_U (quotientCohH2UnitsIso … x))`
  with a 2–3-line `change`. *Why `rw` fails* (measured at the re-review, scratch copy of
  `brauerInv_surjective`): after `rw [brauerInv_apply_layer]` the goal reads
  `((brauerInvCocone K).ι.app (op V)).hom …`, so the pattern `brauerLayerInv ?K ?U ?x` does not
  occur syntactically. The target is also ill-typed at implicit transparency (`↑r : QModZ` against
  the vertex `↑(brauerInvCocone K).pt`), and the error says exactly that. `.trans` unifies at
  default transparency, so it crosses both seams. On a goal:
  `refine (brauerInv_apply_layer K V _).trans ((brauerLayerInv_apply K V _).trans ?_)`. On a
  hypothesis: `replace hx := ZeroMemClass.coe_eq_zero.1 ((brauerLayerInv_apply K U y).symm.trans hx)`.
  Both were applied verbatim in `f184a36` and are axiom-clean on the merged tree. Next time a map
  is a composite (`colimit.desc`, `ofBijective`, `{ f with … }`), ship its `rfl` `_apply` lemma
  with it and use it through `.trans` wherever the goal is in the cocone or `ModuleCat` spelling.
- **Don't `set Φ := f.comp g` and then `change` back and forth (lcft-41).** `set` cannot fold
  `f (g m)` into `(f.comp g) m` (not syntactic), so the worker needed `change Φ m = _` and later
  `change f _ = …` to unfold again. State the helper facts about `f (g …)` directly and use one more
  `map_add`/`map_zsmul` in the final `rw`; three `change`s vanish.
- **Pushing a coercion through `aeval` on a subring: `rw [aeval_def, ← Subring.coe_subtype,
  hom_eval₂]`, no `change` (lcft-23).** To show `aeval x f = 0` for `x : 𝒪[L]` from a fact in `L`,
  `apply Subtype.ext` leaves `↑(aeval x f) = ↑0`. `rw [aeval_def]` exposes `eval₂`, and
  `← Subring.coe_subtype` rewrites the coercion to the ring hom `(𝒪[L]).subtype` so `hom_eval₂`
  matches. The trailing `↑0` vs `0` closes by `exact` (defeq). Same lesson as below: no need to
  restate the goal by hand.
- **Beta-reducing after `Nat.pow_right_injective`: `beta_reduce`, not a bare `simp only`.**
  `refine Nat.pow_right_injective h ?_` leaves `(fun x => q ^ x) a = (fun x => q ^ x) b`. A bare
  `simp only` (no lemmas) works as a beta step, but `beta_reduce` says what it does and isn't a
  mid-proof `simp`. Reviewer-verified in lcft-23 (`exists_isSplittingField_finrank_eq`); not
  scanner-tracked.
- **`ext x; exact <lemma>` usually needs no `change`.** Both `change`s in lcft-01 restated a goal
  only so that the closing lemma's statement was visible. The reviewer checked that
  `exact AlgEquiv.restrictNormal_commutes _ _ _` (in `galoisUnitsMap`) and
  `Subtype.ext <| map_smul σ (r : K) (x : L)` (in `integer_smulCommClass`) elaborate unchanged
  without them, by unification up to defeq. Next time, try the bare `exact` first and add
  `change` only if unification actually fails. **Confirmed at `a4f39be`:** the worker applied
  both terms verbatim, the build stayed green, and the soft count went to 0.
- **Unfolding a composite `MonoidHom` application: `simp only`, not `change` (and not `dsimp`).**
  In `galoisUnitsMap_comp` (lcft-15) the goal after `ext σ x; apply (algebraMap M N').injective`
  is an application of `(restrictNormalHom M).comp (restrictScalarsHom K)`. `rw` cannot see
  `restrictNormal` through it, so the worker restated the goal with `change`. Retire it with
  `simp only [MonoidHom.comp_apply, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply,
  AlgEquiv.restrictScalarsHom_apply]` (the `rw` chain then runs unchanged). Or, terminally:
  `rw [IsScalarTower.algebraMap_apply M N N']` followed by `simp only [MonoidHom.comp_apply,
  AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply, AlgEquiv.restrictScalarsHom_apply,
  AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply,
  ← IsScalarTower.algebraMap_apply]`. Trap the reviewer measured: `dsimp only` with the same
  lemma list unfolds `restrictNormalHom` to `MonoidHom.mk' …` but does **not** fire
  `MonoidHom.mk'_apply`, so the goal stays stuck. Use `simp only`. Mathlib's own
  `AlgEquiv.restrictNormalHom_comp` proof uses the same `simp only` set.
  *Correction (lcft-u16 review, measured at `b52c814`):* by the Track A bar this `simp only` is a
  relocation (the lcft-u16 bullet above). `galoisUnitsMap_comp`'s minimised row is FAIL,
  `captured`, `default-ok`, 24 needs, and they contain all 13 constants of the `simp only [rfl
  lemma]` signature measured at lcft-u16 (`AlgEquiv.restrictNormalHom`,
  `AlgEquiv.restrictScalarsHom`, `AlgEquiv.restrictScalars`, `AlgEquiv.symm`, `RingEquiv.symm`,
  `MulEquiv.symm`, `MulAction.toPerm`, `MulAction.toPermHom`, the three `MulSemiringAction.to*`,
  `DistribMulAction.toAddEquiv`, `DistribSMul.toAddMonoidHom`), plus carrier constants, one of
  them ours (`groupCohomology.galoisUnitsMap`). The attribution to the `simp only` step is by that
  match, not by isolation. No marker is scanned there, so nothing is counted. The cure would be
  the same lemmas through `rw` (untested here). Not filed.
- **`LinearMap.ext` on a `Units.map` coefficient map closes by term, no `change`.**
  `refine LinearMap.ext fun x => Units.ext (IsScalarTower.algebraMap_apply M N N' _).symm`
  elaborates directly. The `Additive.ofMul`/`toMul` wrappers are defeq and unification sees
  through them, so neither the `change` nor the `congrArg Additive.ofMul` is needed. This is the
  same lesson as the bullet above: try the bare term first. **Confirmed at `3b6ee2a`:** the worker
  applied the mid-proof `simp only` variant and the `LinearMap.ext … Units.ext` term verbatim; the
  module elaborates with no warnings and the soft count returned to 0.

- **The same lesson again in lcft-10, with two more spellings.** `ker_addVal` used `change` twice,
  and both can go:
  - *Kernel/`toAddSubgroup` membership.* `x ∈ f.ker ↔ …` for `f : Additive G →+ ℤ` against
    `Subgroup.toAddSubgroup H` unfolds with
    `rw [AddMonoidHom.mem_ker, Additive.mem_toAddSubgroup]`. (`Subgroup.mem_toAddSubgroup` does not
    exist; the simp lemma is `Additive.mem_toAddSubgroup`. Its `'` twin is for
    `Subgroup (Multiplicative A)`.)
  - *`𝒪[K].subtype` against `algebraMap 𝒪[K] K`.* After `rw [← hab]`, where `hab` comes from
    `IsFractionRing.div_surjective`, the goal is `𝒪[K].subtype ↑u = algebraMap a / algebraMap b`.
    `rw [eq_div_iff hbK]` then fails, because `hbK : (b : K) ≠ 0` uses the coercion, not
    `algebraMap`. The fix is to apply the lemma by term,
    `exact (eq_div_iff hbK).2 (congrArg ((↑) : 𝒪[K] → K) hu')`, which unifies up to defeq. A
    `change` to the coercion spelling is not needed.
  Next time: when `IsFractionRing.div_surjective` supplies the representative, expect `algebraMap`
  in the goal. Close with a term-mode lemma application rather than a `change` to `↑`.

### Building a homomorphism out of a choice of representative

- **lcft-10 pattern (`LocalField.addVal`).** The extension of `IsDiscreteValuationRing.addVal` to
  `Kˣ = Frac(𝒪[K])ˣ` is built with `AddMonoidHom.mk'`. Its value is computed on
  `(IsFractionRing.div_surjective x).choose`. Well-definedness, `a/b = c/d → v a - v b = v c - v d`,
  is a separate lemma (`addVal_sub_addVal_eq`). The general spec `addVal_div` (any representative)
  then makes every downstream proof independent of the choice. This is honest data, not
  `Classical.choice` of the deliverable: the value is fixed by `addVal_div`.
- **Quality trap seen in review.** Inside `map_add'`, the proof restated the whole defining
  expression (the `let h := …; v h.choose - v h.choose_spec.choose` body) as an `∃`-witness
  equation. Next time, name the raw function once, as an auxiliary `def` or by proving
  `addVal_div` first for the bare function. Then `map_add'` is three `rw [addVal_div …]`s.
  **Applied in the lcft-10 revision (`2fdf523`).** The raw function is now `LocalField.addValFun`
  (a `let`, not `letI`, since the bound value is a `Prop` proof). Its representative-independence
  lemma is `addValFun_div`. With those in place, `map_add'` is `rw [addValFun_div …] ×3`, then
  `addVal_mul`, `ENat.toNat_add`, `push_cast` and `ring`. Two `private` helpers replace repeated
  local `have`s: `dvrAddVal_ne_top`, which says the DVR `addVal` is finite off zero, and
  `exists_div_eq`, which gives a unit as a quotient of nonzero integers.
  Reusable shape: **raw function → `_div` spec on an arbitrary representative → `mk'`**.
- Mathlib's `Ring.ordFrac` (`OrderOfVanishing`) would give the same map, but its `.olean` is not
  prebuilt in the shared package (worker note, lcft-10). It is a candidate for later
  deduplication against Mathlib, Part IV.

- **Unfolding a definition: use `rw [foo]`, and use the `apply_symm_apply` family for equivalence
  coercions.** lcft-14 added two soft `change`s, one of each kind. `change (V).relIndex U = _`
  only unfolds CFT_clean's `layerIndex`. `change x = τ (τ⁻¹ x)` only rewrites the coercion of
  `(fixingSubgroupEquiv F).symm τ` back to `τ`. The reviewer checked both replacements against
  the lcft-14 build: `rw [layerIndex]` for the first, and `exact (τ.apply_symm_apply x).symm` for
  the second, which also drops a `rw` step. Next time, before writing `change`, ask whether the
  goal differs only by a definition (then `rw [def]` or `unfold`) or only by an
  `Equiv.symm`/coercion round trip (then `apply_symm_apply`/`symm_apply_apply`).

- **A `change` onto `Additive ℓˣ` after a `ModuleCat` cyclic-complex iso can carry weight (lcft-32).**
  `Rep.FiniteCyclicGroup.groupCohomologyIsoEven/Odd` (Mathlib) turn `Hⁿ(H, A) = 0` into exactness
  of `normHomCompSub`/`subCompNormHom`. After `ShortComplex.moduleCat_exact_iff`, the goal is
  `ConcreteCategory.hom (ModuleCat.ofHom (Rep.norm A).hom.toLinearMap) (Additive.ofMul y) = …`.
  With `A = Rep.res H.subtype (Rep.ofAlgebraAutOnUnits k ℓ)`, `Additive.ofMul y : Additive ℓˣ` is
  in `A`'s carrier only up to semireducible unfolding. So `rw [ModuleCat.ofHom_apply]` fails ("not
  type-correct under the implicit transparency level"), and `simp only [Rep.norm, Rep.hom_ofHom,
  Rep.sub_hom, Rep.applyAsHom, …]` stops at the `ModuleCat.ofHom` wrapper. The worker's
  `change (∑ g : H, Representation.ofMulDistribMulAction … g) (ofMul y) = ofMul x0`, followed by
  `LinearMap.sum_apply` and `Representation.ofMulDistribMulAction_apply_apply`, is the shortest
  route the reviewer found. This is the same trap as CFT_clean's "`simp` rewrites a `Rep` carrier
  before it looks up your lemma": state element lemmas over the reduced carrier. Next time a node
  uses this iso pair on `ℓˣ`/`Lˣ` (lcft-53 Herbrand units, lcft-54 `h2-card-cyclic`), first add
  `@[simp]` apply lemmas for `(Rep.ofAlgebraAutOnUnits K L).norm` and `applyAsHom` stated on
  `Additive Lˣ`, and check them with `#lint only simpNF`. If they work, both lcft-32 `change`s
  become `simp only`. **Superseded at `43006c3`:** the `change`s did *not* carry weight. Three
  retests tried `rw`/`simp`/`dsimp` and all stalled at the wrapper. The fourth built the closing
  term with `exact`, and it elaborated: `exact (LinearMap.sum_apply _ _ _).trans ((ofMul_prod _
  _).symm.trans (congrArg Additive.ofMul hy))` (even) and `exact (ofMul_div (σ • y) y).symm.trans
  (congrArg Additive.ofMul hy)` (odd). Lesson: when a rewrite fails with "motive is not type
  correct"/"not type-correct at implicit transparency" on a `ModuleCat.ofHom`/`Rep` carrier, the
  goal is usually still closable by a term whose type matches up to defeq — try `exact` with a
  `.trans` chain of the lemmas you wanted to `rw` with *before* concluding the `change` is needed.
- **`Rep` carriers block `simp`/`ext`, but not `exact`.** For `Rep.ofAlgebraAutOnUnits K L`
  (`= Rep.ofMulDistribMulAction Gal(L/K) Lˣ`), the goal `(A.ρ.comp H.subtype) h x = x` lives in the
  carrier `↑A`. That carrier is defeq to `Additive Lˣ`, but `ext` finds no extensionality lemma for
  it. `simp` also leaves `(ρ.comp H.subtype) h x` unreduced, because Mathlib's
  `Rep.ofMulDistribMulAction_ρ_apply_apply` is stated over `Additive G` and does not fire through
  the `MonoidHom.comp`. lcft-50 used a `change` to get past this. The reviewer checked a term
  that elaborates without it: `exact Additive.toMul.injective (Units.ext (hx h.1 h.2))`. Here
  `Units.ext` takes the field-level equation `σ x = x` directly, by defeq. Next time: if the goal
  is an equation in a `Rep` carrier, build the term
  `Additive.toMul.injective (Units.ext _)` (or `Subtype.ext _`) and let unification do the
  unfolding. Do not restate the goal.

- **A set-builder `def` needs its `mem_` iff lemma, or every use costs a `change`** (lcft-52).
  `LocalField.normalBasisUnits ϖ n := {u | (u : L) - 1 ∈ normalBasisLattice K L ϖ n}` was shipped
  without `mem_normalBasisUnits`. That led to three `change ((… : 𝒪[L]) : L) - 1 ∈ …` restatements
  (`inv_mem_normalBasisUnits`, `exists_normalBasisUnits_limit`, `exists_tateTrivial_unitsSubgroup`
  `hwS`). The reviewer checked, in a scratch copy of `Order.lean`, that adding
  `theorem mem_normalBasisUnits : u ∈ normalBasisUnits ϖ n ↔ ((u : 𝒪[L]) : L) - 1 ∈ … := Iff.rfl`
  lets the first two become `rw [mem_normalBasisUnits]`. The third becomes
  `mem_normalBasisUnits.2 (by rwa [hw, add_sub_cancel_left])`, which also works where the goal is
  `w ∈ S s` for a `Subgroup` whose carrier is the set, because `exact` unifies through the carrier.
  This is Mathlib's convention (`Subgroup.mem_carrier`, `Set.mem_setOf_eq`). Next time: write the
  `mem_` lemma in the same commit as any `def … : Set _ := {x | …}`.
- **`(Subgroup.toAddSubgroup H).index`: rewrite the term, not the goal.** Proving `FiniteIndex` of
  `V.toSubmodule.toAddSubgroup`, where `V` wraps `(S 0).toAddSubgroup.toIntSubmodule`, does not
  need `change @AddSubgroup.index (Additive _) _ … ≠ 0`.
  `exact ⟨Subgroup.index_toAddSubgroup.trans_ne Subgroup.FiniteIndex.index_ne_zero⟩` elaborates.
  The `toIntSubmodule`/`toAddSubgroup` round trip is defeq, and `exact` handles it
  (reviewer-verified, lcft-52).
- **Subquotient compatibilities: state the `_apply_mk` fact by `rfl`, then `simp only`.**
  (lcft-52 re-review.) After `Submodule.linearMap_qext`, the `Rep.mkIso` compatibility goal is a
  composite `((e ∘ₗ (F s).subquotient (F (s+1)) σ) ∘ₗ mkQ) x τ = ((indRep _ σ ∘ₗ e) ∘ₗ mkQ) x τ`.
  The worker found that `Representation.quotient_apply` does not fire under `simp` (because of
  the local `Module ℤ (F s).toSubmodule`), and that `rw` with it times out in `isDefEq`. So the
  worker kept a `change`. The reviewer checked in a scratch copy at `1ec9460` (clean, no
  warnings, axioms whitelist-only) that this replacement for the `change` line works:
  ```
  have hsq : ∀ y, (F s).subquotient (F (s + 1)) σ (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((F s).toRepresentation σ y) := fun _ => rfl
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hsq, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, TateCohomology.indRep_apply,
    Representation.trivial_apply]
  ```
  The existing `rw [hψ, hψ, …]` tail then closes the goal unchanged. The reason it works: the
  apply-lemma is stated at the repo's `subquotient` with the *ambient* instances, so `simp`
  matches it syntactically. The general lemma is stated at `Representation.quotient` and has to
  unify through instances. Next time, write `Subrepresentation.subquotient_apply_mk` (`rfl`)
  in `GroupCohomology/Filtration.lean` next to `subquotient`, and the `hsq` goes away.
  **Landed at lcft-u13 (`bae8064`), with one correction.** The lemma is in place and `hsq` was
  never added. The plain `simp only` above compiles but is *not* a retirement on this
  toolchain. All nine lemmas are `@[defeq]`, so the call emits no proof and leaves the `change`'s
  cast in the term: its minimised row is the `change`'s (58 needs, `subquotient` in). The landed
  form is `simp -implicitDefEqProofs only [same list]` (28 needs, `subquotient` out). See
  *Soft debt*, the bullet on `simp only` of `:= rfl` lemmas.
- **`convert h using 1` followed by `ring`/`linear_combination` is not worth retiring.** Here the
  goal and `h` differ only by a ring identity inside `∈ lattice`. The alternatives (a separate
  `have : a = b := by ring` plus `rw`, or `(congrArg (· ∈ _) …).mpr`) are longer and no more
  robust. Annotate these as soft-but-idiomatic. Do not send them back.

### Finite-group cohomology counting (`GroupCohomology/OrderBound.lean`, lcft-51)

- **CFT_clean already has corestriction and the Sylow toolkit.** Do not re-add a transfer or
  cor∘res helper. `TateCohomology.cor_res_apply_of_open` gives `cor ∘ res = [G : H]` on ordinary
  `groupCohomology`. `res_injOn_primaryComponent_of_open` gives injectivity on the `p`-primary
  part for `p ∤ [G : H]`, and `eq_zero_of_smul_eq_zero_of_primaryComponent_trivial` gives the
  "torsion with all primary parts zero ⇒ zero" step. All three are in
  `CFT.RepresentationTheory.Homological.TateCohomology.Sylow`. Degree-`n` inflation–restriction,
  with vanishing in degrees `1..n-1`, is `TateCohomology.infResComplexHigher_mono` / `_exact` in
  `…TateCohomology.InflationRestriction`. That is the form to use when the vanishing hypothesis
  is stated on `groupCohomology` and not on `Ĥ`.
- **`Mathlib.GroupTheory.Nilpotent` / `IndexNormal` have no `.olean` in the shared build.** To
  get a normal index-`p` subgroup of a `p`-group without them, take
  `Sylow.exists_subgroup_card_pow_prime`. Then `Sylow.prime_pow_dvd_card_normalizer` shows its
  normalizer is all of `P`, and `Subgroup.normalizer_eq_top_iff` gives normality (worker's
  route, `natCard_H2_dvd_of_isPGroup`).
- **`N.subgroupOf P` vs `N` cohomology.** Transport `H^n(N.subgroupOf P, res A)` to
  `H^n(N, res A)` with `groupCohomology.mapIso (Subgroup.subgroupOfEquivOfLe h)
  (LinearEquiv.refl ℤ _) (fun _ => rfl)`. The compatibility is `rfl`, so no seam and no flag is
  needed. Reuse this pattern; the private `resSubgroupOfIso` is a candidate to make public if a
  second file needs it.
- **Exactness → cardinality.** `ShortComplex.Exact.moduleCat_range_eq_ker` gives the
  `LinearMap.range = ker` form. From there, the private `natCard_dvd_of_exact` turns
  `0 → X → Y → Z` into `|Y| ∣ |X|·|Z|` via `AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup`
  and `quotientKerEquivRange`. The reviewer found no Mathlib lemma of this shape at the pin. It is
  a small Part IV candidate, but not a debt.

### Group cohomology by hand (inhomogeneous cocycles)

- **To prove `IsZero (groupCohomology A (m+1))`, go to cocycles with
  `groupCohomology.isZero_groupCohomology_succ_iff`** (lcft-34, `GroupCohomology/Filtration.lean`).
  It rewrites vanishing as "every inhomogeneous `(m+1)`-cocycle is `d` of an `m`-cochain". The
  chain is `HomologicalComplex.exactAt_iff_isZero_homology`, then `exactAt_iff'` at
  `m, m+1, m+2`, then `ShortComplex.moduleCat_exact_iff`. Mathlib (pin `b5d0cc06b3`) has only the
  one-way `isZero_groupCohomology_succ_of_subsingleton`. Reuse this lemma for any vanishing
  argument that must handle cocycles, e.g. the units-filtration graded pieces in `lcft-35`/`lcft-36`.
- **Moving cochains along equivariant maps:** `groupCohomology.d_comp_linearMap` takes a plain
  `k`-linear map with a pointwise equivariance hypothesis, not a `Rep` morphism. That lets one
  lemma cover the subrepresentation inclusion `F.toSubmodule.subtype` and the quotient `N.mkQ`,
  where both equivariance proofs are `rfl`. Packaging them as `Rep` homs in order to use
  `cochainsMap` would cost more than it saves.
- **`d` of `d` on a concrete cochain:**
  `simpa using ConcreteCategory.congr_hom (inhomogeneousCochains.d_comp_d (A := M) (n := m)) b`.
- **Successive approximation in Lean.** Define the approximating cocycles as a dependent `Nat.rec`
  into the subtype "cocycle valued in `Fᵢ`", with the step lemma turned into a function by one `choose` up front. Then prove
  `f - d(∑_{i<j} cᵢ) = seqⱼ` by induction (`Finset.sum_range_succ`), and get Cauchy-ness from
  `Finset.sum_Ico_eq_sub`. Convergence is needed only *pointwise* in the cochain argument, so
  `[Finite G]` is not used. This is why `isZero_of_isComplete_filtration` carries an unused
  `[Finite G]` (kept because the statement is pinned; see the lcft-34 log entry).

- **An iso on cohomology from a group iso and a bijective coefficient map** (lcft-16,
  `groupCohomology.isIso_map_of_mulEquiv` in `Foundations/Layers.lean`). Mathlib's
  `groupCohomology.mapIso e e' he n` wants a `LinearEquiv` of carriers and a commuting square
  against `e`. Build the `LinearEquiv` with `LinearEquiv.ofBijective φ.hom.toLinearMap hφ`, then
  close with `exact (mapIso e.symm φe he n).isIso_hom`. It is defeq to `IsIso (map e φ n)`.
  `rw` cannot match it syntactically, but `exact` unifies it, so `convert`/`map_congr` is not
  needed (measured in the lcft-16 post-merge re-review). Reuse this lemma for every
  later "the bridge is an iso" obligation; do not re-derive it.
- **`Rep.res` actions unfold through `Rep.res_obj_ρ`.** `(Rep.res f A).ρ g` is `A.ρ (f g)` only up
  to defeq. To rewrite with `e.apply_symm_apply` inside it, use
  `simp only [Rep.res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
  MulEquiv.apply_symm_apply] at hx`. Do not restate the goal with `change`.
- **Fixed units lift to the fixed field, once.** "A unit of `Kˢᵉᵖ` fixed by `H` is a unit of `F_H`"
  is a single fact. Prove it once as a lemma
  (`∃ w : (fixedField H)ˣ, ((w : fixedField H) : Kˢᵉᵖ) = v`, a one-term proof via
  `mem_fixedField_iff` and `Units.val_inv_eq_inv_val`/`map_inv₀`) and use it in every surjectivity
  argument. lcft-16 first pasted the 14-line argument from `unitsRepInvariantsEquivFixedField` into
  two new lemmas (see the lcft-16 log entry); the revision added
  `SeparableClosure.exists_units_fixedField_eq` and all three call sites now use it. Inside the
  `AddEquiv.ofBijective` surjectivity branch of `unitsRepInvariantsEquivFixedField`, destructuring
  it with `obtain ⟨w, hw⟩` hits a `whnf` heartbeat timeout; `(… ).elim fun w hw => ⟨…⟩` is instant.

- **Commuting squares through a bridge `(asIso (map e φ n)).symm`** (lcft-17,
  `layerCohH2UnitsIso_inf/_res`). Prove the square at the `groupCohomology.map` level first:
  `(map_comp …).symm.trans (map_congr ?_ ?_ n)).trans (map_comp …)`, then check the group-hom
  equality on `QuotientGroup.mk σ` (`QuotientGroup.monoidHom_ext`, `AlgEquiv.ext`, `Subtype.ext`)
  and the coefficient equality by `ext; rfl`. A spec lemma `layerMulEquiv_mk_apply`
  (`layerMulEquiv (mk σ) y = σ y` in `Kˢᵉᵖ`, a one-term `AlgEquiv.restrictNormal_commutes`) does
  the pointwise work. **Do not** elaborate `(layerCohH2UnitsIso ..).hom ≫ galoisUnitsMap ..` or a
  `CommSq.horiz_inv` on the concrete bridge isos: the reviewer measured both — `MulAction
  (fixedField U) (fixedField W)` synthesis and `isDefEq` time out. Pass the `map`-level square
  to an *abstract* lemma on `ModuleCat` isos (`I.inv ≫ f = g ≫ J.inv → J.hom (f x) = g (I.hom x)`)
  instead; abstracting the isos keeps unification cheap. State that lemma **once**, top-level, not
  as an in-proof `have` per call site (see the lcft-17 log entry).
- **Scratch-checking a module needs the lakefile options.** `lake env lean File.lean` without
  `-DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`
  fails on the *unchanged* `Foundations/Layers.lean` (typeclass timeout on the `galoisUnitsMap`
  statement of `layerCohH2UnitsIso_inf`). `maxSynthPendingDepth = 3` is load-bearing there; pass
  the options before concluding a scratch edit broke anything.

### Local fields as complete normed fields (spectral-norm route, lcft-11)

- **A local field gets its norm from `IsRankLeOne`, locally.** Mathlib (pin `b5d0cc06b3`) has no
  global `NontriviallyNormedField K` for `[IsNonarchimedeanLocalField K]`. The recipe that works
  (lcft-11, and Mathlib's own `NumberTheory/LocalField/Basic.lean` three times) is:
  `let := IsTopologicalAddGroup.rightUniformSpace K`, `have := isUniformAddGroup_of_addCommGroup`,
  `let hr : Valued.v.RankOne := { hom' := IsRankLeOne.nonempty.some.emb.comp
  ValueGroup₀.embedding, … }`, `let := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)`,
  `have := Valued.instIsUltrametricDist …`, then `hK : a ≤ᵥ b ↔ ‖a‖ ≤ ‖b‖` from
  `Valued.toNormedField.norm_le_iff`. Keep these as **`let`s inside the proof**. A global
  instance would put a second topology/uniformity on `K` next to the valuative one (a diamond).
  The cost is that the block is duplicated wherever it is needed (three times in
  `Foundations/Basic.lean` since lcft-12: `exists_spectralNorm_of_finite`,
  `isNonarchimedeanLocalField_of_finite`, `exists_mul_repr_mem_integer`). The real fix is upstream
  (Part IV M1). A local factoring would have to touch lcft-11's decls, which a proof task's
  "keep edits local" rule forbids; the next *refactor* task on `Foundations/Basic.lean` should do
  it (a `private` `def` for the `RankOne` structure plus a `norm_le_norm_iff_vle` lemma).
- **`Module.Finite 𝒪[K] 𝒪[L]` without separability (lcft-12).** Mathlib's
  `IsIntegralClosure.finite` needs `Algebra.IsSeparable`. The route that works for any finite
  `L/K`: under `spectralNorm.normedField`/`normedSpace`, `𝒪[L]` is the closed unit ball
  (`spectralNorm_pow_finrank` + `pow_le_one_iff_of_nonneg`); the coordinate map
  `b.equivFun.toContinuousLinearEquiv` is bounded by its `opNorm`, so `π^m · b.repr x i ∈ 𝒪[K]`
  for `‖π‖^m < (C+1)⁻¹` (`exists_mul_repr_mem_integer`); then `Module.Finite.of_injective` into
  `𝒪[K]ⁿ` (Noetherian). Reuse it for any later "integers are finite/free over `𝒪[K]`" need.
- **One prime over `𝓂[K]` (lcft-12).** For `Ideal.sum_ramification_inertia_eq_finrank`, build
  `Unique ((𝓂[K]).primesOver 𝒪[L])` from `Ideal.primesOver.isMaximal` + `IsLocalRing.eq_maximalIdeal`,
  then `Fintype.sum_unique`. Rank: `IsFractionRing.finrank_eq 𝒪[K] K 𝒪[L] L`. Unramified:
  `Algebra.FormallyUnramified.iff_map_maximalIdeal_eq` for the local map `𝒪[K] → 𝒪[L]`.
- **Mathlib's spectral norm does all of node 0.** For complete ultrametric `K` and finite `L/K`,
  `spectralNorm K L` is multiplicative (`spectralAlgNorm_mul`) and nonarchimedean
  (`isNonarchimedean_spectralNorm`), extends `‖·‖_K` (`spectralNorm_extends`), and satisfies
  `‖x‖^[L:K] = |N(x)|` (new `spectralNorm_pow_finrank`, which goes through
  `spectralNorm_eq_norm_coeff_zero_rpow` and `Algebra.norm_eq_norm_adjoin`). Hensel's integrality
  is `spectralValue_le_one_iff`. `spectralNorm.normedField`/`normedSpace` with
  `FiniteDimensional.proper` give local compactness. To identify the norm topology with the
  valuative one, use `IsValuativeTopology.of_zero` + `Metric.mem_nhds_iff`, then
  `Valuation.toTopologicalSpace_eq`.
- **Uniqueness without `spectralNorm_unique`.** Any extension `R` agrees with the spectral one,
  because `f u ≤ 1 ⇒ u` is integral over `𝒪_K` ⇒ `u ≤_R 1`
  (`ValuativeRel.vle_one_of_eval_eq_zero`). The converse is an archimedean power trick against a
  `π` with `0 < |π| < 1`. This route avoids having to put a norm on an arbitrary `R`.
- **Shared-build trap, continued.** The spectral-norm imports
  (`Analysis.Normed.Unbundled.SpectralNorm`, `RingTheory.Norm.Transitivity`,
  `Topology.Algebra.Valued.NormedValued`, `Analysis.Normed.Module.FiniteDimension`) needed 14
  Mathlib modules that were not prebuilt (one-off, about 15 s; worker's measurement).

- **Degree mismatch after periodicity: compose the isos, don't `change` the index (lcft-54).**
  `groupCohomology.tateCohomology_periodic_iso … A j i` lands in `tateCohomology A (j + 2 * i)`,
  while `TateCohomology.tateCohomologyIsoGroupCohomology A n` starts at `tateCohomology A (n : ℤ)`.
  The two indices are defeq (closed `Int` arithmetic) but not syntactically equal, so `rw` will
  not chain them and the tempting fix is `change … ((1 : ℕ) : ℤ) …` or a trailing `rfl`. Instead
  build the composite `e.symm ≪≫ tateCohomologyIsoGroupCohomology A n`: `≪≫` unifies the middle
  object up to defeq, and `Nat.card_congr (…).toLinearEquiv.toEquiv` gives the cardinality
  equation in one term. CFT_clean's own `cyclic_low_degree_*` corollaries use the explicit
  alternative `eqToIso (by congr 1; ring) ≪≫ e`, which is also fine.

- **Rebasing a cohomology layer onto an intermediate field: no casts, no `change` (lcft-55).**
  To use a theorem stated over the base `K` (here `natCard_H2_units_of_isCyclic`) for a layer
  `N ≤ H ≤ Gal(L/K)`, put the base at `F = Lᴴ` (`fixedField H`). Give `F` its local-field structure
  with `let := valuativeRelOfFinite K F`, `let := ValuativeRel.topologicalSpace F`,
  `have := isNonarchimedeanLocalField_of_finite K F`, and move the group along
  `IntermediateField.subgroupEquivAlgEquiv H : H ≃* Gal(L/F)`. The quotient goes along
  `QuotientGroup.congr N' (N'.map eH) eH rfl`. The coefficients go along `LinearEquiv.ofEq` of the
  two invariant submodules, which are the same subgroup of `Lˣ` (proved by `ext` + `mem_map`).
  `groupCohomology.mapIso e φ hφ n` then takes the compatibility `hφ` by
  `QuotientGroup.induction_on` + `ext; rfl`, because both actions are literally `σ • x`.
  `Nat.card_congr (…).toLinearEquiv.toEquiv` turns each iso into an equation of cardinals. The
  index bookkeeping `relIndex = index (subgroupOf) = Nat.card (H ⧸ N')` is plain `rw`. No soft or
  strict marker is needed anywhere in the chain. Apply the same template to the remaining node-4
  tasks (lcft-57 rebases over `Lᴴ` too).

### Soft debt: `change` that does nothing, and `change` that unfolds an instance (lcft-11)

- **`change` before an `exact` that unifies by defeq does nothing.** In
  `isNonarchimedeanLocalField_of_finite`, `change spectralNorm K L z < ε` restated `‖z‖ < ε` under
  `spectralNorm.normedField`. The closing `exact hz.trans hm` already unifies the two, so the line
  can be deleted. The same holds for `change … at hz` before `exact hz`. The reviewer confirmed
  both with a scratch build. This is the lcft-01 lesson again: try the bare `exact` first.
- **To expose a `def`-instance in the goal before a `rw`, use `unfold`, not a hand-written
  `change`.** `letI := ValuativeRel.topologicalSpace L` puts an opaque instance in the goal.
  `unfold ValuativeRel.topologicalSpace` turns it into `(valuation L).subgroups_basis.topology`,
  so `rw [← Valuation.toTopologicalSpace_eq (_t := …)]` matches. The scanner does not count
  `unfold`, and that is honest: `unfold` does not restate the goal by hand, so a later edit to the
  instance cannot leave it silently stale.
- **Confirmed at `8285f7a`:** the worker applied all three fixes verbatim, the build stayed green
  (gate PASS), and the soft count went 3 → 0. Second time in this repo (after lcft-01) that a
  reviewer-verified replacement, handed over as exact text, was applied in one round. Next time,
  keep handing over the exact replacement, not just "remove this `change`".
- **A `change` that only unfolds the coercion of a subring operation: add the subobject's `coe_…`
  simp lemma, and let the row be the evidence (lcft-u10; reviewer-reproduced).** In
  `moduleFinite_integer`'s `map_smul'` field, `change _ = (r : K) * (c * _)` rewrote
  `↑(r * ⟨c * b.repr x i, _⟩)` to `↑r * (c * b.repr x i)`. Appending `Subring.coe_mul` to the
  preceding `simp only` does the same step by name, and the closing `ring` is unchanged.
  - *Check that the `change` is load-bearing first.* Deleting it alone makes `ring` fail, since
    `↑(r * ⟨…⟩)` is an atom to it. So a named lemma is needed; a bare deletion is not enough.
  - *Pick the lemma with `simp?` on the goal the `change` saw.* It answers
    `simp only [Subring.coe_mul]` (`𝒪[K]` is `Valuation.integer`, a `Subring K`). The generic
    `MulMemClass.coe_mul` also compiles, but Mathlib tags it `simp low` so that the
    structure-specific lemma fires first. Prefer the specific one.
  - *An `rfl` simp lemma leaves no trace in the term.* `simp` uses `Subring.coe_mul` (proved by
    `rfl`) definitionally. The stored term of `moduleFinite_integer` uses the same 198 constants
    before and after (`Expr.getUsedConstants` on both builds), neither lemma name among them, and
    there is no auxiliary declaration. So a diff of the term's constants cannot tell a removal from
    a relocation here, and the minimised row can. It is unchanged (4 needs, none of the coercion's
    constants), because the coercion unfolds at instance transparency, below `.implicit`. The
    worker's pre-filter agrees: `with_reducible change` fails, `with_reducible_and_instances
    change` passes. The superset overview of the module is also unchanged, except that
    the row's `weak_markers` loses `change`.
  - Next time: when the constants a `change` unfolds are absent from the before-row, expect an
    instance-level unfolding. The retirement is then the named `rfl` lemma plus an after-row that
    gains nothing; do not look for a term-level difference.

### `Additive`/`Rep` carriers: destructure with a type-ascribed `let`

- **`let v : (SeparableClosure K)ˣ := Additive.toMul y` beats `change … at y; obtain ⟨v, rfl⟩ :=
  Additive.ofMul.surjective y`.** Here `y` lives on the carrier of `unitsRep K`, and
  `classInv (Rep.res U.subtype …)` is defeq to `Additive (Kˢᵉᵖ)ˣ`, but not syntactically.
  The worker measured that `obtain ⟨v, rfl⟩` on the `Rep.res` carrier **times out in whnf**. The
  reviewer measured that the ascribed `let` needs no preceding `change` and works on both the
  `G_K`-carrier and the `Rep.res`-carrier (lcft-13). Next time, start with the ascribed `let`.
- **`rw [toMul_sum]` on a `Rep.res` carrier fails; instantiate the lemma on the `Additive` carrier
  and `trans` it in (lcft-37).** In `norm_units_surjective`, `hw' : ↑↑(toMul (∑ d, A.ρ d w)) = …`
  has its sum on `↑A`. `rw [toMul_sum] at hw'` reports "motive is not type-correct at implicit
  transparency", so the worker restated `hw'` with a 3-line `change`. Reviewer-verified
  alternative: `have hs := congrArg (fun x : 𝒪[L]ˣ => ((x : 𝒪[L]) : L)) (toMul_sum Finset.univ
  fun g => (Additive.ofMul (g.1 • w0) : Additive 𝒪[L]ˣ))`, then `simp only [Units.coe_prod,
  toMul_ofMul] at hs; push_cast at hs`, and close with `….trans (hs.symm.trans hw')`. Default-
  transparency unification in `trans` crosses the carrier seam. This is the same mechanism as the
  `FiniteField.tateTrivial_units` replacement (`exact (LinearMap.sum_apply …).trans …`).
- **Why `isDiscrete_unitsRep` keeps its `convert`: the `Rep.ofAlgebraAutOnUnits` carrier
  (lcft-u11, measured; reviewer-confirmed at `0a06af7`).** The `convert … using 1; ext σ`
  identifies `{g | (unitsRep K).ρ g a = a}` with `MulAction.stabilizer G_K ↑(toMul a)`. Its row
  (14 needs) holds the ρ chain of `Representation.ofMulDistribMulAction`, `Units.map`,
  `Function.Injective`, `MonoidHom.mk'` and the carrier constants (`Rep.ofAlgebraAutOnUnits`,
  `Rep.ofMulDistribMulAction`, `Additive`). The worker measured three alternatives, and none clears
  the carrier: (a) the set-equality `have e …; rw [e]` form keeps the same 14 needs; (b) going
  through `MulAction.stabilizer_units_eq` in hypothesis form leaves 11; (c) adding to (b) an `rfl`
  apply lemma for `ρ` leaves `Additive`, `Rep.ofMulDistribMulAction` and
  `Rep.ofAlgebraAutOnUnits`, at the cost of two new declarations and a longer proof. The
  obstruction:
  - `Rep.ofAlgebraAutOnUnits` (a `@[simp] def`) and `Rep.ofMulDistribMulAction` (a plain `def`,
    `Rep.of …`) are not reducibly `Additive Sˣ`. So `Additive.toMul a` for `a : unitsRep K`
    crosses the carrier on every route, the `convert`'s own term included.
  - Mathlib's `Rep.ofMulDistribMulAction_ρ_apply_apply` is stated for `a : Additive G`, so it
    cannot fire on this goal: `simp only [Rep.ofAlgebraAutOnUnits,
    Rep.ofMulDistribMulAction_ρ_apply_apply]` after `intro a` reports "`simp` made no progress"
    (reproduced by the reviewer).
  - `MulAction.stabilizer_units_eq` in its `MulDistribMulAction` form is stated for
    `Units.mulDistribMulActionRight` (`Mathlib/Algebra/Group/Action/Units.lean` L150, an `abbrev`
    and not an instance). The `AlgEquiv` action on `Aˣ` is a separate instance with
    `smul := fun f => Units.map f` (`Mathlib/Algebra/Algebra/Equiv.lean` L730). So `rw` finds no
    occurrence.
  - Mathlib's own `stabilizer_isOpen_of_isIntegral` (`Mathlib/FieldTheory/KrullTopology.lean`
    L261) ends with the same `convert …; ext g` idiom.

  **The fix, not filed:** a carrier-typed equivalence `unitsRep K ≃+ Additive (Kˢᵉᵖ)ˣ`, which
  is what Mathlib's `Rep.toAdditive` is for `ofMulDistribMulAction`, together with its `ρ` lemma.
  It would have to be used file-wide, because the `Additive.toMul (show Additive (Kˢᵉᵖ)ˣ from z.1)`
  crossings in `Layers.lean` are of the same kind. Upstream candidate (not measured): Mathlib states
  the `Rep.ofAlgebraAutOnUnits` API through `Rep.toAdditive`. Until one of these lands, the
  `convert` is the honest form.
- **Units out of fixed points.** To lift a fixed unit `v` of `Kˢᵉᵖ` to `Kˣ` (or `F_Uˣ`), prove `v`
  and `v⁻¹` fixed (`Units.val_inv_eq_inv_val, map_inv₀`), lift both
  (`InfiniteGalois.mem_range_algebraMap_iff_fixed`, or `mem_fixedField_iff`), and build the unit
  from the two lifts. `algebraMap` injectivity transports `a * b = 1`. This pattern recurs in every
  `layerCoeff` identification.

### Hensel without `Mathlib.RingTheory.Henselian` (Teichmüller lifts, lcft-21)

- **The prebuilt Mathlib lacked `Henselian.olean` until 2026-11-01.**
  `Mathlib/RingTheory/Henselian.lean` (with `IsAdicComplete.henselianRing` and
  `IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub`) is in the source tree but was never built in
  the shared `/tmp/reshape-proof` Mathlib, and importing it would write into that shared build.
  Check with
  `ls /tmp/reshape-proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/RingTheory/Henselian.olean`
  before reaching for it. *Since lcft-95 the file exists* (written 2026-11-01 04:49:30 by that
  worker's build, through an import the review measured as unneeded and sent back; the revision
  `9c255be` deleted the import, and the olean stays). The `ls` no
  longer tells you whether importing is wise. What decides is the next point.
- **Importing `Mathlib.RingTheory.Henselian` changes instance paths downstream (lcft-95,
  measured).** `Field.henselian` makes every field a `HenselianLocalRing`, so after the import
  `IsLocalRing F` for a field `F` resolves through `HenselianLocalRing.toIsLocalRing
  (Field.henselian F)`. At `dfa57af` that changed the elaborated terms of 16 pre-existing
  `Reciprocity` declarations (counting two defs whose `_proof_` auxiliaries changed). It is
  harmless (`IsLocalRing` is a `Prop`), but import the module only where a declaration needs it,
  and never "just in case".
- **`xⁿ = u` when the residue characteristic divides `n` (lcft-95).** Simple Hensel fails here:
  `Xⁿ − u` has derivative `n`, which is not a unit if `p ∣ n`. Rescale instead. With `c = nπ`
  and `u = 1 + n²πs` (so `m = v(n²π)`), the binomial theorem gives `(1 + cY)ⁿ = 1 + ncY + c²h(Y)`
  with `h = Y² ∑ᵢ C(n, i + 2) cⁱ Yⁱ` (`add_pow` + two `Finset.sum_range_succ'`). So `x = 1 + cy`
  is an `n`-th root of `u` as soon as `y = s − π h(y)`. That fixed point exists in any
  `I`-adically complete ring with `c ∈ I`, for any `h ∈ R[X]`, no monic polynomial needed
  (`IsAdicComplete.exists_eq_add_mul_eval`, `Existence/Kummer.lean`). Iterate
  `yₖ₊₁ = t + c h(yₖ)` with `Nat.rec`, so that `y (k + 1) = …` is `rfl`. The Lipschitz step is
  `sub_dvd_eval_sub` (`h(a) − h(b) = (a − b) d`), then `IsPrecomplete.prec'` and
  `IsHausdorff.haus'`. This is the lcft-21 Teichmüller argument with a general `h`; Part IV M9
  proposes it for Mathlib.
- **For `X ^ N - X` with `N ∈ 𝔪` you don't need general Hensel.** The derivative `N x^(N-1) - 1`
  is a unit, so roots are simple mod `𝔪` (`Polynomial.binomExpansion` + `linear_combination`).
  `lim a^(N^k)` is a root lifting `a`, and `x ≡ y (mod 𝔪^j) ⇒ x^N ≡ y^N (mod 𝔪^(j+1))` makes it
  Cauchy: factor `x^N - y^N = (x - y) · Σ xⁱ y^(N-1-i)` with `geom_sum₂_mul`, and the sum is
  `≡ N y^(N-1) ≡ 0` mod `𝔪`. `IsPrecomplete.prec'` gives the limit and `IsHausdorff.haus'` gives
  uniqueness. `SModEq` against `I ^ n • ⊤` becomes `x - y ∈ I ^ n` via
  `SModEq.sub_mem, smul_eq_mul, Ideal.mul_top`.
- **Getting `IsAdicComplete 𝓂[L] 𝒪[L]` for a local field.** Mathlib's instance needs a uniform
  structure, so first install
  `let := IsTopologicalAddGroup.rightUniformSpace L; have := isUniformAddGroup_of_addCommGroup (G := L)`.
- **`#𝓀[L] = #𝓀[K] ^ f`:** `Ideal.cardQuot_pow_inertiaDeg 𝓂[K] 𝓂[L]` with `Submodule.cardQuot_apply`.
  **Degree of a lift ≥ degree of the residue:** `minpoly.isIntegrallyClosed_eq_field_fractions`
  (minpoly over `𝒪[K]` maps to minpoly over `K`), then `minpoly.dvd` after reducing mod `𝓂[K]`.
- **Telescoping in an ideal without `convert … ; ring`:**
  `rw [← sub_add_sub_cancel a b c]; exact add_mem hab hbc`. Put the summands in
  `sub_add_sub_cancel` order (`a - b + (b - c)`) and no `ring` is needed.

### Inflation–restriction for Galois units (`InvariantMap/Basic.lean`, lcft-57)

- **Degree-2 inf–res for units over an abstract tower.** `k ⊆ F ⊆ E`, `E/k` finite Galois,
  `F/k` normal: take `H = ker(galoisRestrictHom k k F E)` and feed CFT_clean's
  `TateCohomology.infResComplexHigher_{mono,exact} A H 2` the Hilbert-90 vanishing
  `H¹(H, Eˣ) = 0`, obtained from Mathlib's `H1ofAutOnUnitsUnique` by transporting along
  `IntermediateField.subgroupEquivAlgEquiv H` with `groupCohomology.mapIso … (LinearEquiv.refl …)
  (fun _ => rfl)`. Then identify CFT_clean's `inf`/`res` with `galoisUnitsMap` by
  `rw [TateCohomology.inf, ← groupCohomology.map_comp]; exact groupCohomology.map_congr
  (MonoidHom.ext fun _ => rfl) rfl 2` (same for `res`), composing with `groupCohomology.map` along
  `QuotientGroup.kerLift r` (quotient ≅ `Gal(F/k)`) / `codRestrict` (`Gal(E/F) ≅ H`), both bijective
  by `groupCohomology.map_bijective_of_bijective`.
- **`map` along bijections is bijective:** rewrite `groupCohomology.map f φ n` to
  `(groupCohomology.mapIso e e' he n).hom` with `e := (MulEquiv.ofBijective f hf).symm` via
  `groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) rfl n`; bijectivity is then
  `.toLinearEquiv.bijective`. `simpa only […] using hc` does **not** replace
  `simp only […] at hc; exact hc` there (simp also reshapes the `∘ₗ` goal).
- **`(Eˣ)ᴴ = Fˣ`:** `IsGalois.mem_range_algebraMap_iff_fixed (F := F)` on the underlying field
  element, then `Units.mk0` (non-zero because a unit is non-zero).
- **Exactness → `range = ker`:** `hex.moduleCat_range_eq_ker` is phrased with
  `infResComplexHigher`'s `f`/`g` and does not close `range inf = ker res` syntactically; bridge
  at membership level with `congrArg (x ∈ ·)` and `Subtype.ext_iff`.
- **Order comparison of submodules:** for `Submodule.toAddSubgroup_injective` +
  `AddSubgroup.eq_of_le_of_card_ge`, pass a `Nat.card (LinearMap.range …)` inequality built with
  `trans_le`/`trans_eq` directly — `exact` unifies the submodule and `toAddSubgroup` carriers, so no
  `change` is needed (this retired lcft-57's soft site).
- **Split ∧-lemmas.** Prove the conjoint result once as a `private` core and expose the two halves
  (`injective_galoisUnitsMap_two`, `range_galoisUnitsMap_two_eq_ker`), matching CFT_clean's
  `injective_tateInflation_two` / `range_tateInflation_two_eq_ker_res`.

### Maps out of `Br(K) = tateProfinite (unitsRep K) 2` (`Reciprocity.lean`, lcft-93)

- **Build the map as a cocone, then pin it on layers.** Define the layer maps
  (`brauerLayerInv K U : H²(G_K/U, C_K^U) →ₗ[ℤ] QModZ`). Get naturality from the finite-layer
  compatibility (`inv_inf`, transported along the bridge by `quotientCohH2UnitsIso_inflationMap`).
  Then set `brauerInv := eqToHom (tateProfinite_of_pos …) ≫ colimit.desc _ cocone`. The layer
  spec is `colimit.ι_desc_apply` once the two `eqToHom`s cancel
  (`rw [← ModuleCat.comp_apply, eqToHom_trans]; rfl`). The `≃+` is then `AddEquiv.ofBijective` of
  that explicit map. This is an explicit construction, not an arbitrary iso: it is what
  "sorry-valued data must be pinned" (above) asks for. Typing the map's codomain as
  `(brauerInvCocone K).pt` rather than `ModuleCat.of ℤ QModZ` kept `rw` steps type-correct (worker
  report).
- **`AddMonoidHom.toIntLinearMap` is the wrong instance here.** For a ℤ-linear map out of
  `groupCohomology … n`, `toIntLinearMap` uses `AddCommGroup.toIntModule`, which is not the
  `homologyData.left` module instance that `ModuleCat.ofHom` expects in the cocone. Build it as
  `{ f with map_smul' := fun n x => (congrArg f (int_smul_eq_zsmul _ n x)).trans (map_zsmul f n x) }`.
  For the same reason, `@[simps]` on the cocone generates an ill-typed `ι_app` lemma. Both were
  measured at the first lcft-93 review.
- **Finite Galois `E ⊆ Fˢᵉᵖ` gives an open normal subgroup: call
  `SeparableClosure.exists_openNormalSubgroup_coe_eq F E`.** It lives in `InvariantMap/Basic.lean`,
  holds for any field `F` and needs `[FiniteDimensional F E] [IsGalois F E]`. It returns `U` with
  `↑U = E.fixingSubgroup`.
  - Recover `F_U = E` with `rw [hU]; exact InfiniteGalois.fixedField_fixingSubgroup E`.
  - Move a goal about `E` to `F_U` with `rw [← InfiniteGalois.fixedField_fixingSubgroup E, ← hU]`.
  - Do not re-build its witness (`{ toSubgroup := E.fixingSubgroup, isOpen' := …, isNormal' :=
    (InfiniteGalois.normal_iff_isGalois E).2 ‹_› }`) inline. An earlier version of this note gave
    only that literal, and lcft-90 re-built it in `mem_universalNormSubgroup_iff` (sent back at the
    `c2983f1` review). The revision `ff2b416` replaced it with the `rw` form above, so that
    lemma's `⇐` branch (`Reciprocity.lean`) is now the reference use. The other callers are
    `brauer_split_unramified` (`InvariantMap/Basic.lean`) and `brauerInv_surjective`
    (`Reciprocity.lean`).

  Likewise, `F_{U ⊓ V} = F_U ⊔ F_V` for open `U, V` is `SeparableClosure.fixedField_inf` (same
  file). Its proof rewrites `InfiniteGalois.fixedField_fixingSubgroup (F_U ⊔ F_V)` by
  `IntermediateField.fixingSubgroup_sup` and `InfiniteGalois.fixingSubgroup_fixedField`
  (closedness from `OpenSubgroup.isClosed`). In the other direction, `F_U` is finite, and Galois
  for normal `U`, by `SeparableClosure.finiteDimensional_fixedField` and `isGalois_fixedField`
  (`Foundations/Layers.lean`).
- **Over budget? Split the proof instead of raising `maxHeartbeats`.** The worker kept the
  `thm:brauer-split` proof under the default heartbeat budget, with no `set_option`, by cutting it
  in two. The *field form* (`exists_galoisUnitsMap_fixedField_inf_eq`) installs the three
  local-field structures and applies `range_inf_unramifiedOfDegree_eq`. The *colimit form*
  (`exists_inflationMap_inf_eq`) only transports that across `quotientCohH2UnitsIso`. Each half
  elaborates in budget. If a half still runs over, first profile it with the per-tactic heartbeat
  method of CFT_clean Part II §15 to find the tactic that owns the cost. Do not reach for
  `set_option maxHeartbeats` first.

### Fixed-field scalar towers, and how to ablate an instance telescope (lcft-72)

- **`IsScalarTower K F_U F_V` is automatic for `fixedFieldAlgebra`.**
  `SeparableClosure.fixedFieldAlgebra K h` is an `abbrev` for
  `(IntermediateField.inclusion _).toRingHom.toAlgebra`. Instance search unfolds it and applies
  Mathlib's `IsScalarTower.of_algHom`; the traced instance is
  `IsScalarTower.of_algHom (inclusion …)`. So after `let := fixedFieldAlgebra K h`, the line
  `have : IsScalarTower K F_U F_V := .of_algebraMap_eq fun _ => rfl` is dead. Do not restate it.
- **Towers over local algebra structures are not automatic.** For the tower `F_U → F_V → F_W`,
  all three algebra structures are local `let`s, so no instance applies. State it with
  `.of_algebraMap_eq fun _ => rfl`.
- **Ablate long instance telescopes before approving them.** No linter flags an unused
  `this`-named instance `have`.
  - In a scratch copy, delete one statement at a time and recompile.
  - Treat a statement as load-bearing only if its removal fails with an actual Lean error.
  - At lcft-72 this found one dead statement (two lines) among 33.
- **Scratch builds must pass the lakefile `[leanOptions]`.** Plain `lake env lean` does not apply
  them. Without `-DmaxSynthPendingDepth=3`, even an *unmodified* copy of `Foundations/Layers.lean`
  fails at L491 (`failed to synthesize MulAction ↥(fixedField ↑U) ↥(fixedField ↑W)`, typeclass
  timeout). Use
  `lake env lean -DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true <file>`,
  and compile an unmodified control first.
- **Parallel `lake env` runs can fail before Lean starts.** Each invocation rewrites the package
  remotes ("remote URL changed"), and concurrent runs can collide. The symptom is `rc=1` with no
  Lean error.
  - In a parallel ablation, re-run every failure that printed no Lean error, sequentially.
  - Such a failure can hide a removable line. It cannot invent one, because a "removable"
    verdict needs `rc=0`.
  - *In seamcheck the failure is silent (lcft-u0 revision 1).* At `--jobs 8` over the eight
    Track A modules, five came back `completed: false, checked: 0` with no script error. The
    cause was reproduced with eight concurrent `lake env printenv LEAN_PATH`: lake's `git` call
    fails with "could not lock config file .git/config: File exists" in the shared
    `.lake/packages/*` checkouts. Run seamcheck at `--jobs 1`, with no probe or `lake build`
    alongside, and read `completed` and `checked` before any row. A seamprobe run that hits the
    lock returns no row, and the snippet prints the lock error.
  - *Skip `lake` for scratch compiles (lcft-u43).* Capture the path once
    (`lake env printenv LEAN_PATH > /tmp/<task>-leanpath.txt`), then run `lean` with `LEAN_PATH`
    set from that file and the lakefile options as `-D` flags (the bullet above). No scratch
    compile then starts `lake`, so none can take the lock. The lcft-u43 worker and reviewer
    compiled every scratch file this way, the reviewer while the gate's own `lake` calls ran.
  - *A Mathlib module with no `.olean` in the shared tree (lcft-u43).* A directory holding only
    that olean does not help: Lean resolves the `Mathlib` root to the *first* `LEAN_PATH` entry
    that has a `Mathlib/` directory and looks for every `Mathlib.*` module there. Make a symlink
    copy of the Mathlib build tree (`cp -rs`), build the module into the copy, and put the copy
    first on `LEAN_PATH`. Afterwards check that the shared build directory gained no file and that
    `git status` in the Mathlib checkout shows nothing new. lcft-u43 built
    `Mathlib/FieldTheory/KummerExtension.lean` this way (3 s).
- **Heartbeat headroom (lcft-72, `#count_heartbeats`).** `layerInv_res` is close to the default
  200,000, so a later Mathlib bump could force a `maxHeartbeats` bump (strict debt). Trim its
  setup before reaching for the option. Figures re-measured by the reviewer on `709d3a1`, against
  a same-session control copy of `a92fd5f`:
  - `layerInv_res`: 160,422, about 80% of the budget. It was 171,119 before revision 3 deleted
    the dead `have`, and 163,650 before revision 4 dropped the `@ValuativeExtension` ascription
    (the control reproduced the `19be492` figure of 163,650 exactly).
  - `layerInv_inf`: 117,305.
  - `coe_layerInv_apply`: 37,220.
  - Counts of the same code drift by a few hundred heartbeats between sessions. For the
    post-revision-3 `layerInv_res`, the reviewer at `19be492` measured 163,650, the worker
    163,825, and the `0a4130c` reviewer 164,213. Compare against a control run in the same
    session, not against a logged number.
- **Moving a Prop-valued class across an equality of instances (lcft-72).** You have
  `hR : R₁ = R₂` between two `ValuativeRel L` structures and a lemma `foo` whose type pins `R₁`.
  - `hR ▸ foo` fails ("does not contain the expected result type"). The structure is an
    instance-implicit argument of the expected type, which `▸` does not abstract.
  - Do **not** restate the class with `@C _ _ _ R₁ _` and positional placeholders. That
    hard-codes the class's binder list.
  - When `foo`'s statement is `letI := R₁; C A L`, its type is already `@C … R₁ …`, because
    `letI` inlines its value. So `have h := foo args` followed by `rwa [hR] at h` is enough, and
    the explicit-argument call is what pins the structure.
  - Measured in `layerInv_res` (landed in revision 4 `709d3a1`): 7 lines become 4, and the proof
    costs about 3.2k fewer heartbeats (163,650 → 160,422 against a same-session control).

### Auditing a node's `\uses{}` against its Lean proof (lcft-94)

The PDF build (Part I §3) checks that every `\uses{}` label *exists*. Nothing checks that the edges
are the *right* ones: the README rule is that a proof's `\uses{}` lists what the proof needs, and
the scheduler reads these edges. Two reviews have now found a `\leanok` proof whose `\uses{}` omits
nodes its Lean proof calls directly (lcft-92 at `c80a684`, lcft-94 at `bc942a0`; both sent back,
both fixed in the next round; for lcft-94 the walk was re-run on the revision `814fbcc` and every
project constant now maps to a direct proof edge). Read the edges off the proof term, not the
source:

- **Walk a scratch copy, not an import.** Under the module system an importing file sees only the
  exported interface, where a theorem has no body. A walk from an importing file reports only the
  constants of the *type*.
  *Measured at the lcft-95 re-review (`4c7a877`):* this holds for a probe that is itself a
  `module` (`module`, then `import LocalClassFieldTheory`): `value? (allowOpaque := true)` is
  `none` for a theorem in both `env.find?` and `env.checked`. A plain probe file with no `module`
  header that imports the root sees every body, identically in both views. Positive control:
  `Algebra.norm_norm`, which occurs only in proofs, is found in exactly its three users. So a
  plain import probe can scan the whole repository at once (iterate `env.constants.map₁`); a
  scratch copy is still needed to re-elaborate edited source.
- **Close the module's `@[expose] public section`** (`end`) before the probe, and run the walk
  under `withoutExporting`.
- **Read the kernel environment,** `env.checked.get.find? c`, as `Lean.collectAxioms` does (v4.35).
- **`ConstantInfo.value?` hides theorem bodies** unless called with `allowOpaque := true` (v4.35
  `Lean/Declaration.lean` L483–488: `| .thmInfo {value, ..} => if allowOpaque then some value
  else none`). Three runs at lcft-94 came back type-only before this was found.
- **Recurse into same-file internal names** (`_private.….<decl>._proof_1_1`, `_simp_…`), not only
  names that extend the declaration's: the private proof auxiliaries do not.
- Map each project constant to the node whose `\lean{}` lists it, and check that node is in the
  **transitive** `\uses{}` closure of the target. lcft-70 left a missing-but-reachable edge as info
  only; lcft-92 and lcft-94 sent back edges that were not reachable.
- **Inverted anchors (lcft-96 review).** The walk also finds a declaration of an *earlier* node
  that uses a declaration anchored at a *later* one. At `43f5195`,
  `fixingSubgroup_le_ker_artinSchreierChar` (node `def:artin-schreier-character`) used
  `artinSchreierChar_apply_eq_one_iff` (node `thm:artin-schreier-character`, whose statement
  `\uses` the def). The missing edge cannot be added, because it would close a cycle; the lemma
  has to move to the earlier node. Anchor a helper at the earliest node whose Lean declarations
  use it. For the owner mapping, strip `_private.<module>.0.` and internal suffixes: at
  `43f5195` every `_private` hit was the walked declaration's own auxiliary.
- **Aux-cache artifacts (lcft-96 re-review).** Lean shares a `_proof_i` auxiliary between the
  declarations of one module when they need a proof of the same proposition. So a walk can report
  `Y uses X._proof_3` when `Y` does not depend on `X` at all (at `c8e4ca8`:
  `tateNakayamaDuality`, `universalNormSubgroup` and `brauerAddEquiv` all "use"
  `localReciprocityMap._proof_1`). An unreachable edge that only `_proof_i` auxiliaries of
  another declaration carry is an artifact, not a missing `\uses`. Classify it before you send it
  back. An edge carried by a *declaration* (an instance, a lemma) is real.
- **The whole blueprint in one probe (lcft-96 re-review).** A plain probe that imports the root,
  holds the walk above, and loops over every `\lean{}` name (432 at `c8e4ca8`) runs in about 5 s
  with `lake env lean` and the lakefile options. Parse `content.tex` into `label → (\lean{},
  statement \uses, proof \uses)` and classify each edge as same-node, direct, reachable-only or
  unreachable. For each unreachable pair, also test whether the reverse path exists (the source
  node is in the closure of the target's node): if it does, the edge would close a cycle, the
  anchor is inverted, and the helper must move instead. The triage of the 23 pre-existing pairs
  is the Part IV follow-up *repair the pre-existing `\uses` edges*.

The probe as run at lcft-94 (appended after the module text of a `/tmp` copy, compiled with
`lake env lean` and the lakefile options, about 22 s for `Reciprocity.lean`):
```lean
end

open Lean Meta in
partial def reviewerProjectUses (n : Name) : CoreM (Array (Name × String)) := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let rec go (todo : List Name) (seen : NameSet) (acc : Array (Name × String)) :
      CoreM (Array (Name × String)) := do
    match todo with
    | [] => return acc
    | c :: rest =>
      if seen.contains c then go rest seen acc else
      let seen := seen.insert c
      let some info := env.checked.get.find? c | go rest seen acc
      let used := info.type.getUsedConstants ++
        (((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[])
      let mut todo' := rest
      let mut acc := acc
      for u in used do
        if (n.isPrefixOf u && u != n) ||
            ((env.getModuleIdxFor? u).isNone && u.isInternal) then
          todo' := u :: todo'
        else if acc.any (·.1 == u) then
          pure ()
        else
          match env.getModuleIdxFor? u with
          | some idx =>
            let m := mods[idx.toNat]!
            if (`LocalClassFieldTheory).isPrefixOf m then acc := acc.push (u, toString m)
          | none => if u != n then acc := acc.push (u, "(this file)")
      go todo' seen acc
  withoutExporting (go [n] {} #[])

#eval do
  for (u, m) in ← reviewerProjectUses `LocalField.exists_subgroup_isOpen_finiteIndex_notMem do
    IO.println s!"{u} [{m}]"
```
The same scratch is the right place to re-prove a consumer with the sorried hole as an explicit
hypothesis. If that version is axiom-clean, `sorryAx` enters only through the anchored hole, and
the reduction is genuine (lcft-94: both consumers).

**Walking several declarations at once** (lcft-94 re-review). To check every new or changed
declaration in one compile, loop over the names. A bare `#eval do` with a `for d in [...]` loop
elaborates in `IO`, so `← reviewerProjectUses d` (a `CoreM` action) fails with "Type mismatch
… `Lean.CoreM (Array (Lean.Name × String))` … expected to have type `IO ?m`". The single-name
form above escapes this only because Lean infers the monad from the one call. Pin the monad
explicitly:
```lean
#eval show Lean.CoreM Unit from do
  for d in [`LocalField.exists_subgroup_isOpen_finiteIndex_notMem,
      `LocalField.universalNormSubgroup_eq_bot, `LocalField.localReciprocityMap_injective] do
    IO.println s!"== {d}"
    for (u, m) in ← reviewerProjectUses d do
      IO.println s!"   {u} [{m}]"
```
A sorried hole's walk lists only the project constants of its *type*, because its body is
`sorryAx`. `exists_range_units_map_norm_le` is stated in Mathlib terms only, so its walk is empty.
A consumer's walk lists the hole by name. That is the quickest way to confirm that the consumer's
proof `\uses{}` names the hole's node.

**The committed walk (lcft-u20).** The whole-blueprint probe is now
`scripts/blueprint_uses_walk.py`: stdlib only, under `scripts/`, not a `module`, and **not** in
the gate (wiring it in is an operator decision, Part IV). From the repository root,
`lake build && python3 scripts/blueprint_uses_walk.py --deep` prints `BLUEPRINT USES WALK PASS`
and exits 0. It exits 1 on a real unreachable pair, a cycle, an undefined `\uses` label, a name
that two nodes anchor, or a `\lean{}` name that is not a constant, and 2 on a parse or probe
error. One run takes about 5 s on a built tree. Measured and learned at the lcft-u20 review
(`e822d01`):
- **Run the negative control on the old graph.** Keep one probe output (`--dump PATH`) and
  re-classify it with `--from-dump PATH --content <copy of the merge base's content.tex>`; this is
  sound while the Lean side changes only in comments. At `e822d01` the control reproduced the
  `c8e4ca8` baseline exactly (582/717/508/55/69; 23 pairs = 17 real + 6 artifacts, 3 inverted)
  and exited 1. An independent re-implementation over the same dump (its own `content.tex` parser
  and closure) gave the same counts on both graphs.
- **Run `--deep` too.** In an importing probe every project constant lives in another module, so
  the "same-file internal names" recursion above never fires: `_private` auxiliaries count as
  same-node hits through the owner mapping (next bullet), and an unanchored helper is a leaf.
  `--deep` walks every node-owned constant, through unanchored helpers (their dependencies count
  for each anchored user), and it also classifies the upstream names that `\lean{}` lists anchor
  (`krullTopology`, `ClassFieldTheory.QModZ`, `ContinuousCohomology.tateProfinite`, ...). At
  lcft-u20 it found five real pairs that the default walk cannot see: one through two unanchored
  normal-basis helpers, four through upstream anchors in a declaration's type or a def body.
- **Owner mapping.** Strip `_private.<module>.0.`, cut the name at its first `_` component, then
  take the longest dotted prefix that some `\lean{}` list names. So `X.eq_1`, `X.congr_simp` and
  `X.instFoo` belong to `X`'s node, and so do unlisted lemmas in an anchored structure's
  namespace: 13 at `e822d01` (9 `NormalBasisLatticeBound.*`, 4 `unramifiedCompositum.*`), each
  serving its structure's node. Such a lemma is checked against that node, never as an
  unanchored helper.
- **Print an artifact's type before you accept it.** All 14 carriers of the six artifact pairs
  are instance proofs: `SubsemiringClass (IntermediateField K _) _`, `IsScalarTower K K _`, and
  `IsTopologicalGroup`, `CompactSpace`, `TotallyDisconnectedSpace` of `Gal(Kˢᵉᵖ/K)` (a plain probe
  importing the root, under `withoutExporting`: `forallTelescope ci.type`, then `ppExpr`).
- **Where a moved helper goes.** The valid homes are the nodes that every user node reaches and
  whose closure holds every node that the helper's body uses. Take that set *reflexively*: a user
  node that all the other users reach is itself a candidate, the "earliest node whose Lean
  declarations use it" of the inverted-anchor bullet above. The Part IV triage took strict
  ancestors only. For `SeparableClosure.exists_units_fixedField_eq` it named `def:units-rep` and
  `thm:krull-galois` and missed `thm:units-invariants`, whose statement (the `U`-invariants of
  `C_K` are `F_U^×`) is what the helper proves; both walks pass with it there (measured). Among
  the valid homes, prefer the node whose statement the helper serves. For a generic fact used
  across a subtree (`finite_integer_quotient_maximalIdeal`), prefer an upstream common ancestor
  to one particular user. No node mixes project and upstream `\lean{}` names (27 nodes are
  upstream-only at `e822d01`): keep it that way.
- **Statement or proof `\uses`.** A carrier in a declaration's type or in a definition's body
  goes to the statement `\uses`, one met only in a proof to the proof `\uses`. A node without a
  proof environment (`def:inv`) takes it in the statement, because adding a proof environment
  would change non-list lines. The script prints this suggestion for every real pair.

### Reusing the `L / K` units API at `L = K` (lcft-94)

The units API in `UnitsCohomology/Basic.lean` is stated for an extension `L / K`. This covers
`unitsSplitAux` and `IsUnramified.unitsRetraction` (`x ↦ x π^{-v_L(x)}`), `unitsFiltration` and
`eq_zero_of_forall_mem_unitsFiltration` (Krull). Only part of it specialises to the base field
(measured at lcft-94, scratch importing the built tree):
- `FiniteDimensional K K` and `ValuativeExtension K K` synthesize (the second via the repo
  instance `_root_.ValuativeExtension.refl`, `InvariantMap/Basic.lean`).
- `IsUnramified K K` does **not**. It unfolds to `Algebra.Unramified ↥𝒪[K] ↥𝒪[K]` at Mathlib's
  `Valuation.HasExtension.instAlgebraInteger` (`RingTheory/Valuation/Extension.lean` L134), which
  is not reducibly `Algebra.id`. So Mathlib's `FormallyUnramified R R` instance does not fire.
  `@Algebra.Unramified.mk _ _ _ _ _ inferInstance inferInstance : IsUnramified K K` fails with
  "failed to synthesize `Algebra.FormallyUnramified ↥𝒪[K] ↥𝒪[K]`". The same `mk` at `Algebra.id`
  succeeds, and so does `Algebra.Unramified ℤ ℤ`. The obstruction is the instance, not a missing
  Mathlib fact. Getting past it would need a new lemma that transports along the instance equality
  (e.g. by `Algebra.algebra_ext`); this was not attempted. So `IsUnramified.unitsRetraction` (and
  `unitsSplitAux_mem`) cannot be used at `L = K` as things stand. Even with the lemma, every
  statement would carry `Units.map (algebraMap K K)` wrappers.
- The filtration half needs no `IsUnramified` and **does** instantiate. This compiles:
  `eq_zero_of_forall_mem_unitsFiltration K K (Additive.ofMul u) fun i =>
  (mem_unitsFiltration_iff K K i _).2 (h i)` (then `congrArg Additive.toMul`). It saves two lines
  over the direct Mathlib call (`Submodule.mem_iInf` + `Ideal.iInf_pow_eq_bot_of_isLocalRing`), but
  makes a base-field fact depend on `integerUnitsRep K K`, a `Gal(K/K)`-representation.

So lcft-94 built `ρ : Kˣ →* 𝒪[K]ˣ` inline (`codRestrict` + `MonoidHom.ofInjective` with `.symm`,
the pattern of `unitsRetraction`), which is the only debt-free route today. It also kept the direct
four-line Krull call, a defensible choice that was not sent back. The clean fix for both is a
base-field API that the relative one specialises (Part IV, *a base-field unit API for `Kˣ`*).

**Removed in the revision `4a19807`: the `hu ▸` cast. Substitute, don't transport.** The ball
lemma `hball` gives `∃ u : 𝒪[K]ˣ, Units.map 𝒪[K].subtype u = y`. The first round destructured it
as `⟨u, hu⟩` and then needed three bridges back to `y`:
- the cast `hu ▸ hval u`, to get `v_K(y) = 0` for `hψ0 y`;
- `hρy : ρ y = u`, i.e. `hι ((hρ y).trans ((hψ0 y (hu ▸ hval u)).trans hu.symm))`;
- `hu1 : ((u - 1 : 𝒪[K]) : K) = (y : K) - 1`, proved by `rw [← hu]; rfl`, plus
  `Set.mem_ofPred_eq, hu1` in the closing `rw`.

Since `y` is a bound variable of the goal, `obtain ⟨u, rfl⟩` substitutes `y := Units.map … u`
everywhere instead. `hval u` then applies as is, `hρy` inlines to `hι ((hρ _).trans (hψ0 _
(hval u)))`, and after `rw [Irreducible.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow …]` the goal
`↑u - 1 ∈ {z : 𝒪[K] | v z ≤ v ϖ ^ m}` closes by `exact hy.le`. `exact` sees through
`Set.mem_setOf` and the `Units.map`/`Subring` coercions (`Units.coe_map`, `Subring.coe_subtype`, the
coercion of `-`, all `rfl`), which is the same `rfl` that `hu1` proved by hand. That saved 5 lines,
with no new marker and the proof still axiom-clean. The lcft-94 first-round review verified the
fix in scratch, and the gate re-verified it on `814fbcc`.

Use `rfl` patterns whenever the equation's other side is a local variable (a `fun`/`∀` binder or an
`obtain`ed witness). They do not apply when it is a `let`-bound name or a compound term. Then
`subst` fails, and the bridge lemma (or a `▸`) is the honest form.

### Import hygiene: deleting the import is the only unused-import oracle (lcft-95)

- **`#min_imports` and `shake` read the constants of elaborated terms.** An import that only
  supplies an instance on a path that the rest of the closure also reaches looks used to them. At
  lcft-95, `#min_imports` on `Existence/Kummer.lean` (add `public import Mathlib.Tactic.MinImports`
  to a scratch copy, then `#min_imports` after `end`) listed `Mathlib.RingTheory.Henselian` as
  needed. The file compiles without it, with identical axioms: the referenced constants were
  `HenselianLocalRing.toIsLocalRing` and `Field.henselian`, an `IsLocalRing K` detour.
- **The oracle.** Delete the import in a scratch copy and compile it with the lakefile options.
  Add a negative control (`example : (1 : ℕ) = 2 := rfl` must fail) so that you know the copy was
  elaborated, and `#check` a constant of the deleted module (it must be unknown) so that you know
  nothing else brings it in.
- **A `public import` also changes downstream modules.** Probe a copy of each importer for
  constants of the module. Iterate over *all* of `env.constants.map₂`: skipping internal names
  misses defs whose `_proof_` auxiliaries changed (15 roots without them, 17 with them, in
  `Reciprocity` at `dfa57af`).
  ```lean
  open Lean in
  #eval show CoreM Unit from do
    let env ← getEnv
    let some hidx := env.header.moduleNames.findIdx? (· == `Mathlib.RingTheory.Henselian)
      | IO.println "not imported"
    for (c, info) in env.constants.map₂.toList do
      let used := info.type.getUsedConstants ++
        (((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[])
      if used.any (fun u => (env.getModuleIdxFor? u).map (·.toNat) == some hidx) then
        IO.println s!"{c}"
  ```
- **Verify the deletion in the whole tree, not one file.** A scratch copy cannot be imported, so
  check the importers in a throwaway copy of the tree: `git archive HEAD | tar -x -C $T`, copy
  `.lake/build` (62 MB here) and `.lake/config`, symlink `.lake/packages` to the shared packages,
  apply the edit, and run `lake build`. Only the edited module and its importers rebuild (28 s at
  lcft-95), and nothing is built into the shared tree (Lake still rewrites the package remotes in
  their `.git/config`, as every `lake` call here does; see *Fixed-field scalar towers, and how to
  ablate an instance telescope* above).
- **Certify the retirement from the root (lcft-95 re-review).** After the worker deletes the
  import, check the whole closure with one plain probe file (no `module` header) that imports the
  root: `env.header.moduleNames.findIdx?` must return `none`, `env.contains` must be false for the
  module's instance constants (here `Field.henselian`, `HenselianLocalRing.toIsLocalRing`), and a
  scan of every project constant must find no reference. Such a probe sees the imported constants
  in `env.constants.map₁`. The snippet above iterates `map₂`, which holds only the probe file's
  own constants: pointed at an import, it finds nothing and reports a silent false "clean". At
  `4c7a877` all three checks held (804 project constants, elaborated and kernel views).
- **Certify a contribution's imports by the closure delta (lcft-96 review).** Two plain probes,
  each writing `env.header.moduleNames` to a file: one imports `main`'s root's direct imports
  (with `main`'s `Reciprocity` imports in place of `Reciprocity`), the other imports HEAD's root.
  Sort both with `LC_ALL=C sort` (`comm` rejects Lean's order) and `comm` them. At `43f5195` the
  delta is exactly the new project modules (6801 → 6806 names, counting `Reciprocity` and the
  root), with no Mathlib or CFT module, so no import can re-route an instance path. Then grep the
  new modules for `instance`, `@[simp` and `attribute [`, the other way a new module can change
  older proof terms (none at `43f5195`).

### The local existence sub-graph (lcft-95)

Techniques from `Existence/NormSubgroup.lean`, `Existence/Kummer.lean` and the Kummer step in
`Reciprocity.lean`. All are axiom-clean, with no tracked marker.
- **"Contains a norm subgroup" as an existential over `L : Type`** (`ContainsNormSubgroup`) makes
  base change and the prime-index induction field-agnostic. Pass to `IntermediateField K Kˢᵉᵖ`
  only at the end (`exists_intermediateField`): `IsSepClosed.lift` gives `L →ₐ[K] Kˢᵉᵖ`, install
  it with `.toAlgebra` plus `IsScalarTower.of_algHom`, and `IntermediateField.normalClosure K L
  (SeparableClosure K)` is Galois by instance. The norm inequality is `Algebra.norm_norm` after
  `ext; simp`.
- **Continuity of the norm without a normed structure** (`exists_norm_one_add_mul_eq`). In the
  power basis of `K⟮u⟯`, `leftMulMatrix` of `1 + c u` is `1 + c C` with `C` the companion matrix
  (`PowerBasis.leftMulMatrix`, `minpoly_gen`). Lift it to a matrix `B` over `𝒪[K]`, map `B.det`
  through `RingHom.map_det`, and reduce mod `(c)` with `Ideal.Quotient.mk`'s `mapMatrix` (it is
  `1`). The `[L : K⟮u⟯]`-th power comes from `Algebra.norm_norm` +
  `Algebra.norm_algebraMap_of_basis`. Continuity at `1` then follows from
  `IsValuativeTopology.hasBasis_nhds'`, and on units from `Units.isEmbedding_val₀` +
  `continuous_of_continuousAt_one`. Integrality of the minimal polynomial comes from
  `exists_spectralNorm_of_finite` after `subst`ing `valuativeRel_eq_valuativeRelOfFinite`. With a
  normed structure (Part IV M1) this would be determinant continuity; not measured.
- **Prime-index reduction.** Strong induction on `H.index` (`Nat.strong_induction_on` after a
  `suffices ∀ n, ∀ H, … → H.index = n → …`). For Cauchy in `Kˣ ⧸ H`, use
  `exists_prime_orderOf_dvd_card'`, then `Subgroup.relIndex_ker` on the preimage of `zpowers g`
  and `Nat.card_zpowers`. To bound `[Lˣ : N⁻¹(H)]`, write it as `Subgroup.index_ker` of
  `Lˣ → H₁ ⧸ H.subgroupOf H₁` (`codRestrict` of the norm), then `Subgroup.card_subgroup_dvd_card`.
  The local-field structure on `L` is the usual four `let`/`have` lines (`valuativeRelOfFinite`,
  `ValuativeRel.topologicalSpace`, `isNonarchimedeanLocalField_of_finite`,
  `valuativeExtension_valuativeRelOfFinite`).
- **Multi-generator Kummer, counting form** (`IsGalois.ker_le_range_powMonoidHom`). Do not build
  the duality `Kˣ/Kˣⁿ ≅ Hom(Gal, μₙ)` in full. Inject `Kˣ ⧸ Kˣⁿ` into `Kˣ ⧸ S →* Lˣ`
  (`S = ker r ⊔ Kˣⁿ`) by `q ↦ QuotientGroup.lift S (κ q.out ∘ r)`, and count with
  `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` (exponent of `Kˣ ⧸ S` divides `n`, via
  `Monoid.exponent_dvd_of_forall_pow_eq_one` and `HasEnoughRootsOfUnity.of_dvd`). Then
  `Subgroup.eq_of_index_dvd_index`. Injectivity is `IsGalois.mem_range_algebraMap_iff_fixed` on
  `α_b / α_a`. The extension itself (`exists_isGalois_forall_exists_pow_eq`) is the splitting
  field of `∏ (Xⁿ − a)` over representatives: `separable_prod'`, with pairwise coprimality from
  the explicit Bezout pair `C (b − a)⁻¹, −C (b − a)⁻¹`.
- **Getting `μₙ` into an extension.** `CyclotomicField n K` with `NeZero (n : K)`: finite by
  `IsCyclotomicExtension.finiteDimensional {n}`, Galois by `IsCyclotomicExtension.isGalois {n}`,
  and `HasEnoughRootsOfUnity` from `exists_isPrimitiveRoot` + `rootsOfUnity.isCyclic`.
- **Characteristic `0` needs no reduction.** `n = [Kˣ : H] ≠ 0` in `K`, and
  `Subgroup.pow_index_mem` gives `Kˣⁿ ≤ H`, so openness is not even assumed
  (`exists_range_units_map_norm_le_of_charZero`). In characteristic `p` openness is essential:
  `Kˣᵖ` is closed of infinite index.
- **Soft debt retired inside the branch: state the bridge, then `rw`.** The first draft of
  `of_comap_norm` (the scaffold commit `24748c3`) ended
  `have hx : Units.map N_{L/K'} x ∈ _ := hHL ⟨x, rfl⟩; rw [Subgroup.mem_comap] at hx;
  convert hx using 1; ext; simp [Algebra.norm_norm]`. `1776f97` states the transitivity equation
  `heq : Units.map N_{L/K} x = Units.map N_{K'/K} (Units.map N_{L/K'} x)` (proved by `ext; simp
  [Algebra.norm_norm]`), then `rw [heq]; exact hHL ⟨x, rfl⟩`. One line longer, no marker. When
  `convert … using 1` leaves exactly one equation, prove that equation as a `have` and rewrite.
- **Cast-free forms for term-mode `▸` (lcft-95 revision `9c255be`).** `h ▸ e` leaves the motive
  and the rewrite direction to the elaborator; a named lemma states the step. Three replacements,
  each compiling with no warning and leaving the axioms unchanged:
  - an order fact composed with an equation: `(Subgroup.index_strictAnti hHH₁).trans_eq hn`
    instead of `hn ▸ Subgroup.index_strictAnti hHH₁`;
  - membership in a subgroup proved equal to `⊤`:
    `eq_top_iff.1 (Subgroup.index_eq_one.1 h1) (Subgroup.mem_top x)` instead of
    `(Subgroup.index_eq_one.1 h1).symm ▸ Subgroup.mem_top x`;
  - an inequality through an equality of subgroups: `le_sup_left.trans hPS.ge` instead of
    `hPS ▸ le_sup_left`.
- **Where `sorryAx` enters, without re-proving (lcft-95 re-review).** Walk the full dependency
  closure (types and values, `value? (allowOpaque := true)`) of each consumer from a plain probe
  that imports the root, and list the constants whose *own* term mentions `sorryAx`. If the list
  is exactly the anchored hole, the reduction is genuine. At `4c7a877` the walk from each of
  `containsNormSubgroup_of_index_prime`, `exists_range_units_map_norm_le`,
  `universalNormSubgroup_eq_bot` and `localReciprocityMap_injective` lists only
  `containsNormSubgroup_of_index_eq_charP`, and the walk from
  `exists_range_units_map_norm_le_of_charZero` lists nothing. This gives the conclusion of the
  first review's conditional re-proof (hole as an explicit hypothesis) without copying proof
  text, in one 27 s compile. The probe as run (a plain file, `import LocalClassFieldTheory`):
  ```lean
  open Lean in
  def directSorries (root : Name) : CoreM (Array Name) := do
    let env ← getEnv
    let mut seen : NameSet := {}
    let mut stack : Array Name := #[root]
    let mut hits : Array Name := #[]
    while h : stack.size > 0 do
      let c := stack.back
      stack := stack.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some info := env.find? c | continue
      let used := info.type.getUsedConstants ++
        (((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[])
      if used.contains ``sorryAx then hits := hits.push c
      for u in used do
        unless seen.contains u do stack := stack.push u
    return hits

  open Lean in
  #eval show CoreM Unit from do
    for r in [``LocalField.localReciprocityMap_injective,
        ``LocalField.exists_range_units_map_norm_le_of_charZero] do
      IO.println s!"{r}: {← directSorries r}"
  ```

### The Artin–Schreier step (lcft-96)

Techniques from `Existence/ArtinSchreier.lean`, `Existence/ArtinSchreierCounting.lean`,
`Existence/ArtinSchreierSymbol.lean` and the two new `Reciprocity.lean` declarations. All are
axiom-clean, with no tracked marker.
- **Abstract the reciprocity input.** The counting step takes any `r : Kˣ →* G_Kᵃᵇ` with dense
  range whose image in each `(G_K/U)ᵃᵇ` kills `N_{F_U/K}(F_Uˣ)`
  (`containsNormSubgroup_of_index_eq_charP_of_denseRange`). So the three modules sit before
  `Reciprocity` in the import order, and `Reciprocity` supplies only the two facts:
  `denseRange_localReciprocityMap`, and `abelianizedProj_localReciprocityMap_eq_one_iff`, one
  `rw` chain through CFT_clean's `toAbelianizedLimit_recMul`, `recToLimit_apply_val` and
  `recLayerHom_eq_zero_iff`.
- **Counting instead of Schmid's formula** (no residues, no `K ≅ k((t))`). Compare
  `[Kˣ : U^{(k+1)}Kˣᵖ]` with `[𝓂^{-k} : 𝓂^{-k} ∩ ℘(K)]` by induction on `k`, in `relIndex`
  algebra (`Subgroup.relIndex_mul_index`, `AddSubgroup.relIndex_mul_relIndex`,
  `AddSubgroup.inf_relIndex_right`). Then `a ↦ [a, ·)` is onto `Hom(Kˣ/U^{(k+1)}Kˣᵖ, ℤ/p)`
  (`AddSubgroup.eq_top_of_card_eq`), and the character `Kˣ/H ≃ ℤ/p` (`mulEquivOfPrimeCardEq`) is
  a symbol.
- **Bound a relative index by a surjection of sets.** `a ↦ 1 + π^{2k+2} a` is not a hom, but it
  only has to hit `B_k / B_{k+1}`. Rewrite with `← QuotientGroup.ker_mk' B₁` and
  `Subgroup.relIndex_ker` (the relative index becomes the card of the image of `B_k`), define the
  function into that image, descend it with `Quotient.lift` (`QuotientAddGroup.leftRel_apply`),
  and finish with `Nat.card_le_card_of_surjective`. The exponent `2k + 2` puts every
  `1 + π^{2k+2} a`, `a ∈ 𝓂^{-k-1}`, in `U^{(k+1)}`, and differences mod `𝓂^{-k}` in `U^{(k+2)}`.
- **The conductor bound without conductors.** `[a, x) = 1` if `v(a(x − 1)) < 1`: Hensel for `℘`
  gives `−a(x − 1) = ℘(b)`, so `[a x, ·) = [a, ·)`, and `[a, x) = [a x, a x) [a, a)⁻¹ = 1`,
  because `[c, c) = 1` (`c = N(α_c)` when `c ∉ ℘(K)`, `norm_adjoin_simple_gen_of_pow_sub_eq`).
- **A character into `𝔽_p` with no topology on `ZMod p`.** `artinSchreierChar a` sends `σ` to the
  chosen `i` with `castHom i = σ α − α` (`Subfield.mem_bot_iff_pow_eq_self`,
  `ZMod.fieldRange_castHom_eq_bot`). It factors through `profiniteAbelianization` by
  `QuotientGroup.lift` with `(commutator _).topologicalClosure_minimal
  (Abelianization.commutator_subset_ker _) (Subgroup.isClosed_of_isOpen _ hopen)`: the kernel
  contains `K⟮α⟯.fixingSubgroup`, so it is open, hence closed. (`Mathlib.Topology.Instances.ZMod`
  has no prebuilt `.olean` in the shared tree.)
- **`|Hom(Q, ℤ/n)| ≤ |Q|`** (`CommGroup.card_monoidHom_multiplicative_zmod_le`). Embed `ℤ/n` into
  `(SeparableClosure ℚ)ˣ` through a primitive `n`-th root of unity
  (`IsPrimitiveRoot.zmodEquivZPowers`) and count with
  `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`.
- **Irreducibility of `Xᵖ − X − a` from a sum of roots.** The roots of the minimal polynomial `g` of
  a root `α` are among the `α + i`, so their sum, which lies in `K`
  (`Splits.nextCoeff_eq_neg_sum_roots_of_monic`), is `deg g · α` plus an element of `𝔽_p`. If
  `deg g < p`, then `deg g ≠ 0` in `K` and `α ∈ K`.
- **Hensel for `℘` is M9 again.** `b = y d` turns `bᵖ − b = y` into `d = −1 + y^{p−1} dᵖ`, solved by
  `IsAdicComplete.exists_eq_add_mul_eval`. It needs the uniform-space idiom (Part IV follow-up,
  sixth copy, load-bearing). It holds for every prime `p`, with no characteristic hypothesis.
- **Name a repeated hypothesis binder as a `def … : Prop` (revision 1, `743b67c`).** The
  five-line "`r` kills the layer norms" binder appeared in four signatures. It is now
  `LocalField.KillsLayerNorms r`, whose body is the old binder verbatim. Three facts were
  measured at the re-review:
  - *Variables.* A `def` picks up only the section variables its body mentions, so the section's
    `(p) [Fact p.Prime] [CharP K p]` do not enter: `#check @LocalField.KillsLayerNorms` is
    `{K : Type u_1} → [Field K] → (Kˣ →* profiniteAbelianization Gal(Kˢᵉᵖ/K)) → Prop`. Check
    this with `#check @` whenever a predicate is carved out of a section with extra variables.
  - *Consumers need no change.* `hr U x hx` and the hole's
    `fun U x hx => (abelianizedProj_localReciprocityMap_eq_one_iff K U x).2 hx` elaborate
    against the predicate as is: the elaborator unfolds a `def` to the Π-type it needs.
    `Reciprocity.lean` was untouched.
  - *The `\uses` walk sees it.* The def's proof auxiliaries (`KillsLayerNorms._proof_1` … `_9`)
    appear in the binder types of every consumer, including the hole's lambda. So the predicate's
    node (`def:artin-schreier-symbol`) must be in each consumer's proof `\uses`, and the revision
    added it to `thm:artin-schreier-norm-subgroup`.
- **Rewrite with `map_mul, map_pow`, not a restating lemma (revision 1).** A lemma
  `v(πⁿ a) = v(π)ⁿ v(a)` is only `map_mul` and `map_pow`, and Mathlib would not take it. A
  right-to-left use is the trap. `rw [← valuation_uniformizerUnit_pow_mul]` in
  `relIndex_poleSubgroup_succ_ne_zero` cannot become `rw [← map_pow]`, because `← map_pow` also
  rewrites the goal's second `v(π)^(k+1)` factor. The revision states the hypothesis in the form
  that rewrites *forwards* (`h1 : v(π^(k+1) a) ≤ v(π)`), runs `rw [map_mul, map_pow] at h1`, and
  cancels with `mul_le_mul_iff_right₀` (L236–244 at `c8e4ca8`).
- **Exponent identities in `zpow` without `ring_nf` (revision 1).**
  `rw [← zpow_natCast, ← zpow_add₀ hγ0.ne', show ((k + 1 : ℕ) : ℤ) + -(k : ℤ) = 1 by omega,
  zpow_one]`. The `show … by omega` pins the exact exponent that `zpow_add₀` produces, so the
  step cannot break on a change in `ring_nf`'s normal form. Side effect: each `show … by omega`
  term becomes a private `_proof_1_1` auxiliary, one more constant for the axiom sweep's count.
- **`CharP` of an intermediate field: the out-parameter trap (lcft-u43; trace reproduced at its
  review).** `CharP R p` takes `p` as an `outParam`, so instance search commits to the first
  characteristic it finds and then fails if that is not `p`. With `[CharP K p]` in scope and a
  field `E` that has no `CharP` instance of its own, `CharP K⟮β⟯ p` fails by `inferInstance`.
  The candidates are tried as `inst✝`, `IntermediateField.charP'`, …: `charP'` asks for
  `CharP E _`, `ringChar.charP` answers `ringChar E`, and `IntermediateField.charP` (the one
  that uses `CharP K p`) is never reached (`trace.Meta.synthInstance`). So a *statement* that
  mentions `ZMod.castHom (dvd_refl p) K⟮β⟯` does not elaborate.
  - State values with `ZMod.cast` instead. `ZMod.castHom_apply` is `@[simp]`, so this is also
    the simp-normal form. Part IV M11 states its new declarations this way.
  - Inside a proof, first `have : CharP E p := charP_of_injective_algebraMap
    (algebraMap K E).injective p` (a local instance is tried first), or pass
    `IntermediateField.charP _ p` explicitly.

### respectTransparency & reducibility seams

_(none yet — when a `respectTransparency` flag appears, record whether `@[implicit_reducible]` on the
bridging `def` cleared it, and if not, exactly which spelling mismatch defeated it.)_

### Mathlib naming & linters

- **Search Mathlib before naming a local-field notion.** Mathlib (pin `b5d0cc06b3`) already has
  `Ideal.ramificationIdx` / `Ideal.inertiaDeg` (RingTheory, length-based), the fundamental identity
  `Ideal.sum_ramification_inertia_eq_finrank` (finite **flat** over a domain — no separability),
  `IsDiscreteValuationRing.addVal`, `AlgHom.IsArithFrobAt` (arithmetic Frobenius),
  `Ideal.Quotient.stabilizerHom` (decomposition group → residue Galois group), and
  `Algebra.Unramified` / `Algebra.IsUnramifiedAt`. A parallel `LocalField.ramificationIdx` etc.
  is a layout we would have to rewrite to upstream (Part I §2.2). If a local-field wrapper is
  wanted for ergonomics, *define it as* the Mathlib notion and say so in the blueprint node.
- **The anchor check matches short names.** `scripts/blueprint_anchor.py` accepts a sorried decl
  whose *short* name equals the last component of any `\lean{}` entry. Generic short names
  (`inv`, `sup`, `isCyclic`, `isGalois`, `frobenius`) therefore anchor *any* sorried decl of that
  short name anywhere; the reviewer's statement-faithfulness pass must check the namespace too.
- **`coe_<e>_apply` for the coerced value of an equivalence at a point (lcft-72).** A lemma
  stating `((e x : S) : α) = …` is named `coe_<e>_apply`, where `e` is an
  `AddEquiv`/`LinearEquiv` into a subtype `S` (here `S = cyclicTarget n`, a subgroup of `ℚ/ℤ`).
  Examples: Mathlib `LinearEquiv.coe_ofEq_apply`; repo
  `coe_invUnramified_apply`, `coe_invOfRangeEq_apply`, `coe_layerInv_apply`. A bare `coe_<e>`
  reads as a statement about `⇑e` itself. A lemma renamed before it reaches `main` needs no
  `@[deprecated]` alias; one that is already on `main` does (Mathlib's deprecation policy). Check
  with `git grep <old> origin/main`.
- **Run `#lint` before upstreaming; delete unused instance arguments (lcft-u31).** Mathlib CI
  runs the environment linters, and the gate does not. Run them from a plain scratch file (no
  `module` header) under `/tmp`: `import LocalClassFieldTheory`, `import Batteries.Tactic.Lint`,
  `#lint in LocalClassFieldTheory` (`lake env lean`, about 7 s on a built tree). Read the number
  of declarations scanned: "0 errors in 0 declarations" scanned nothing (CFT_clean Part I §4).
  - *Fix.* Delete an unused explicit binder. That generalises the declaration and leaves its term
    unchanged: re-declare the old signature in a probe and prove `old = new` by `rfl`. Use
    `omit [...] in` only for a binder that comes from a section `variable`, and
    `@[nolint unusedArguments]` only for an argument needed to infer another one.
  - *Cascade.* An `_apply` lemma inherits its `def`'s binder. Once `invOfRangeEq` lost
    `[FiniteDimensional K L]`, `#lint` flagged the same binder of `coe_invOfRangeEq_apply`.
    Re-run until clean (CFT_clean Part II §12 reports the same for `unusedSectionVars`).
  - *Negative control.* Re-declare an old signature in a probe namespace and run
    `#lint only unusedArguments` with no `in` (it lints the current file). It must report the
    argument.
  - *Section variables* (measured on v4.35 with a four-declaration probe). A `theorem` includes an
    instance-implicit section variable whenever the variables it mentions are included. If the
    proof does not use it, `linter.unusedSectionVars` warns, and `omit [...] in` is the fix. A
    `def` or an `instance` includes it only if it uses it. That holds for a Prop-valued instance
    too, although it compiles to a theorem. So the `variable [FiniteDimensional K L]` of the
    `unramifiedCompositum` block reaches only `unramifiedCompositum.finiteDimensional`.
  - *Prose.* A generalised statement can outgrow the text around it. A blueprint node that states
    the special case needs no edit. Fix the declaration's docstring in the same commit, and hand
    the module docstring to the task that owns it.

---

# Part III — Log

*Append-only, newest last. One entry per removal attempt, failure, or debt introduced. Cite the
dashboard for counts; never transcribe a number here.*

### 2026-10-30 — repository bootstrap; debt tracking live from commit 1

Operator bootstrap of the greenfield repo: buildable Lake shell (`LocalClassFieldTheory.lean`
re-exports CFT_clean's `ClassFormations` aggregator against the pinned toolchain
`leanprover/lean4:v4.35.0`, Mathlib `b5d0cc06b3`), depending on CFT_clean by local path. The
tech-debt subsystem is in place **before any mathematical content lands**: `dashboard/generate.py`
(the live tracker, comment-stripping scanner), `dashboard/annotations.json` (empty), this file.
Baseline is all-zero on every class (one trivial root module, no markers). From the first content
PR onward, the reviewer regenerates the dashboard and logs here. This is the §I.3 advantage made
concrete: unlike CFT_clean, we never have to reconstruct why a flag exists — it is recorded the
moment it is introduced.

### 2026-10-30 — task lcft-00-blueprint (review; verdict request_changes)

**Scope.** Blueprint-only: `blueprint/src/content.tex` (93 anchored environments, 131 `\lean{}`
names: 37 reused from Mathlib/CFT_clean under `\leanok`, 94 new for lcft-01) plus the leanblueprint
project files. No `.lean` file changed.

**Dashboard snapshot at review** (regenerated with `python3 dashboard/generate.py`; this is a dated
historical record of the generated numbers at this commit — the live figures are in
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md), which wins on any disagreement):

| class | open | files | per-module |
|---|---:|---:|---|
| sorries (frontier) | 0 | 0 | — |
| respectTransparency | 0 | 0 | — |
| maxHeartbeats | 0 | 0 | — |
| maxRecDepth | 0 | 0 | — |
| set_option (other) | 0 | 0 | — |
| erw | 0 | 0 | — |
| native_decide (banned) | 0 | 0 | — |
| seam | 0 | 0 | — |
| **total (strict)** | **0** | **0** | 1 module scanned (`LocalClassFieldTheory`), all-zero |
| change *(soft)* | 0 | 0 | — |

**Debt added:** none (no Lean). **Debt removed:** none. **Net delta:** 0 strict, 0 soft, frontier
0 → 0. `annotations.json`: unchanged (no items to justify).

**Design debt found (not counted by the scanner, sent back to the worker):**
1. *Mathlib duplication in the Foundations / unramified chapters* — fresh `LocalField.addVal`,
   `ramificationIdx`, `inertiaDeg`, `ramificationIdx_mul_inertiaDeg` (with a from-scratch `ef = n`
   proof), `IsUnramified`, `galResidueHom`, `frobenius`, none tied to the Mathlib notions listed in
   Part II "Mathlib naming". This is the cheapest moment to fix it: names are fixed here.
2. *Missing CFT_clean Tate-triviality bridges in the DAG* —
   `thm:exists-tateTrivial-units-subgroup` concludes `TateTrivial` (all `q : ℤ`, every subgroup)
   for an arbitrary Galois group, but its proof only reaches `Hⁿ`, `n ≥ 1`, via
   `thm:complete-filtration`; the step to all `q` (`tateTrivial_of_groupCohomology_vanishing`) and
   the induced-module step (`tateTrivial_of_isInduced`, also needed by `thm:additive-trivial`) are
   not nodes.
3. *`CommGroup` requirement of the Herbrand/periodicity API* not recorded in `rem:lean-conventions`
   (see Part II).

**Lesson.** A blueprint-only review is still a debt review: the debt it can introduce is
*structural* (duplicated API, an un-noded proof step), and it is cheapest to retire before the
scaffold freezes the names. Next time: for every non-`\leanok` node in a foundations chapter, grep
Mathlib for the concept before accepting a fresh name.

### 2026-10-30 — task lcft-00-blueprint, revision (review; verdict approve)

**Scope.** Worker revision commit `97632b7` (blueprint-only: `content.tex`, task notes, two
Part II paragraphs of this file). No `.lean` file changed; gate re-run by the reviewer: PASS.

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md) — all-zero baseline on every class, frontier
closed (no Lean content yet). **Debt added:** none. **Debt removed (counted):** none. **Net delta:**
0 strict, 0 soft, frontier unchanged. `annotations.json`: unchanged (no items to justify).

**Design debt from the previous review — all three retired:**
1. *Mathlib duplication* → retired. `LocalField.addVal`, `ramificationIdx`/`inertiaDeg`,
   `IsUnramified`, `galResidueHom`, `frobenius` are now nodes *defined as* `IsDiscreteValuationRing.addVal`,
   `Ideal.ramificationIdx`/`inertiaDeg`, `Algebra.Unramified`, `Ideal.Quotient.stabilizerHom`,
   `arithFrobAt`, each with a `\leanok` Mathlib node and a stated reason for the wrapper; `ef = n`
   now goes through `Ideal.sum_ramification_inertia_eq_finrank`. Reviewer grepped the pinned
   Mathlib for every reused name and its namespace (`AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt`,
   root `IsArithFrobAt`/`arithFrobAt`, `Algebra.unramified_iff_forall`, …): all exist as named.
2. *Missing Tate-triviality bridges* → retired. `thm:tateTrivial-of-vanishing` and
   `thm:tateTrivial-of-isInduced` are `\leanok` CFT_clean nodes (signatures checked: the vanishing
   bridge needs `[Finite Γ] [Small.{0} A.V]`, fine for `K : Type`); the units and open-subgroup
   proofs now reach all `q : ℤ` through them, and the periodicity edge is gone from the unramified
   units proof.
3. *CommGroup convention* → retired. Recorded in `rem:lean-conventions` and Part II. The reviewer
   independently elaborated `herbrandG (Rep.ofAlgebraAutOnUnits K L)` and `chi0 σ hσ` under
   `letI := IsCyclic.commGroup (α := L ≃ₐ[K] L)` against the pinned build: it elaborates. (The
   style linter prefers `let` to `letI` in a *proof*; in a *statement* `letI` is right.)

**Graph check (reviewer script):** labels unique, every `\uses` resolves, the `\uses` graph is
acyclic, no `\lean{}` name repeated, no umbrella namespace.

**Process note.** The worker's commit edited Part II of this file. The content was checked and
kept: the CommGroup decision was re-elaborated and the `.olean` list re-checked. This file is
reviewer-owned, though. Next time, put such findings in the task notes and the reviewer moves them
here, so the ledger has a single author.

**Lesson.** Reusing Mathlib pays off at once. Moving `ef = n` onto the fundamental identity turned
a from-scratch filtration argument into four hypothesis checks: finite, flat, one prime, rank. It
also pinned the exact imports, three of which are not prebuilt in the shared build (Part II).
Next time: when a wrapper node says "defined as Mathlib X", check X's typeclass hypotheses
(`[Q.IsPrime] [Finite (S ⧸ Q)] [Algebra.IsInvariant R S G]` for `arithFrobAt`). Each one should
be discharged by a named node in the blueprint; here `thm:integer-isInvariant` supplies the last.

### 2026-10-30 — task lcft-00-blueprint, re-review after the `.gitkeep` commit (verdict approve)

**Scope.** The branch is unchanged since the approved revision except for operator commit
`711788a`, which adds `LocalClassFieldTheory/.gitkeep`. No `.lean` file changed. The reviewer
re-ran the full contribution check:

- Gate: `LOCAL-CFT GATE PASS` in the worktree, and again in a fresh `git clone` of `HEAD` (with the
  package directory symlinked).
- The `.gitkeep` is load-bearing. Without it, a fresh clone fails `lake build` (Part II, "Lake /
  repository layout").
- Graph re-check (reviewer script): labels unique, every `\uses` resolves, acyclic, `\lean{}`
  names unique, no umbrella namespace.
- `\leanok` CFT_clean names spot-checked in source (`injective_tateInflation_two`, `rec_denseRange`,
  `universalNorms`, `reciprocityIso`, `chi0`, `span_chi0`, `tateTrivial_of_isInduced`,
  `tateCohomologyIsoGroupCohomology`, …): all exist.
- `FormationModule` field shapes re-read against `ClassFormations/Axioms.lean`.
  `thm:layer-inv-inf` / `thm:layer-inv-res` match `inf_square` / `res_square` exactly, including the
  `subgroupOf` normality hypotheses and the `layerIndex_mul ▸` cast.
- Mathematics re-read for chapters 2–6. Checked: the units filtration and Serre successive
  approximation, the Sylow order bound, the open Tate-trivial unit subgroup (the
  `c = a + 1` arithmetic closes), Herbrand quotients `h(𝒪ˣ)=1` and `h(Lˣ)=n`, the splitting
  count argument, and `inv_{N/L}∘map = [L:K]·inv_{M/K}` with `e(N/M)=e(L/K)` and `f(L/K)`.
  No errors found.

**Dashboard at review:** regenerated. It is byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md): all-zero baseline. The mirror table (Part I head)
is now synced to it. **Debt added:** none. **Debt removed:** none. **Net delta:** 0 strict, 0 soft,
frontier 0 → 0. `annotations.json`: unchanged (no items).

**Ledger change.** This file now has a reviewer-synced dashboard mirror table at the top. It is
re-synced on every review, and the generated summary still wins on any disagreement.

**Carry-forward for lcft-01 (scaffold review).**
1. Statement-check every namespace, not only the short name (Part II, anchor short-name trap).
2. `thm:frobenius-generator` puts `zpowers_frobenius` / `orderOf_frobenius` in `LocalField.*` but
   `isCyclic` in `LocalField.IsUnramified.*`. All three need the unramified hypothesis. When the
   scaffold fixes the binder (instance vs. explicit `h : IsUnramified K L`), choose one namespace
   for all three. If `IsUnramified` is passed explicitly, the `IsUnramified.*` namespace is the
   Mathlib-idiomatic one, since it gives dot notation.
3. `rem:sign-convention` must be resolved against `finiteRec` before
   `normResidueMulEquiv_unramified` is stated.

### 2026-10-30 — task lcft-01-scaffold (review; verdict request_changes)

**Scope.** Worker commits `60ae535`, `318acb5`: 16 new modules under `LocalClassFieldTheory/`,
all wired into the root aggregator. `content.tex` gains 14 auxiliary `\lean{}` names. The census
baseline goes `0 → 94`. This is the one task allowed to raise it, and it does so with anchored
holes. Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (229 decls swept, 116 reach
`sorryAx` only; every sorry anchored). The 93 "standard-linter notices" are all
`declaration uses 'sorry'`.

**Dashboard at review:** regenerated, identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md). The mirror table at the head of this file is
re-synced. **Debt added:** 0 strict; 2 soft `change` (`galoisUnitsMap`,
`integer_smulCommClass`). The reviewer showed both are removable (Part II, "Soft debt").
**Debt removed:** none. **Net delta:** strict 0 → 0, soft 0 → +2, frontier 0 → 94
(scaffold). `annotations.json`: both soft items recorded `removable:true` with the replacement
term.

**Design debt found (not counted by the scanner, sent back to the worker).** Several sorry-valued
definitions that the blueprint *defines* as specific maps are not pinned by any anchored theorem.
Their types are faithful, but their values are free (Part II, "sorry-valued data must be
pinned"):
1. `LocalField.layerInv` (`def:layer-inv`) is constrained only by `layerInv_inf`/`layerInv_res`,
   and `-layerInv` satisfies both. So `formationModule`, and with it `localReciprocityMap`, is not
   tied to `LocalField.inv` at all.
2. `SeparableClosure.layerCohH2UnitsIso`/`layerCohH1UnitsIso`/`layerMulEquiv` should be "induced
   by the compatible pair". They are arbitrary isos.
3. `LocalField.invUnramified` and `groupCohomology.H2TrivialIntAddEquiv` should be "composite via
   `v_L`, the connecting map, evaluation at Frobenius". As written they are fixed only up to a
   compatible `Ẑˣ` twist.
4. `LocalField.normResidueMulEquiv` (`thm:finite-local-reciprocity`) has no tie to the class
   module, the fundamental class or `finiteRec` (it is only pinned for unramified `L`). The sign
   check that `rem:sign-convention` and carry-forward item 3 asked for was deferred.
5. `LocalField.brauerAddEquiv` is missing the node's "restricting to `inv_{L/K}` on each
   layer" clause.
6. `LocalField.frobeniusMaximalUnramified` has no spec. That makes
   `galMaximalUnramifiedEquivZHat_frobenius` satisfiable trivially. The node's "`Kⁿʳ/K` is
   Galois" is also not stated.

What checks out: every other statement was read against its node, including hypotheses,
conclusion and cohomology group, and matches. The stack is right throughout. The layer
statements use CFT_clean's `layerCohH2`/`layerCohH1`/`layerInf`/`layerRes`/`layerIndex`/
`cyclicIncl`/`cyclicMul`. `layerInv_inf`/`_res` copy `FormationModule.inf_square`/`res_square`
exactly, including the `layerIndex_mul ▸` cast. `formationModule` assembles them with no gap.
No kbuzzard text and no Lubin–Tate. Carry-forward item 2 (one namespace for the Frobenius
triple) is still open: `zpowers_frobenius`/`orderOf_frobenius` sit in `LocalField.*` with an
explicit `h`, while `IsUnramified.isCyclic` is in `IsUnramified.*`.

**Lesson.** The scaffold is the cheapest place to fix *values*, not only names and types. Once
proofs land on top of an arbitrary `:= sorry` iso, re-pinning it means re-proving them. Next
time: for each sorry-valued def, write down the anchored theorem that determines it uniquely. If
there is none, make it real data with a sorried `Prop` obligation, or add the missing spec lemma.

### 2026-10-30 — task lcft-01-scaffold, revision (review; verdict approve)

**Scope.** Worker revision commit `a4f39be`, a response to the six "unpinned value" findings and
carry-forward item 2 of the previous review. Gate re-run by the reviewer: `LOCAL-CFT GATE PASS`
(281 decls swept, 129 reach `sorryAx`; every sorry anchored). All 95 own-module linter notices
are `declaration uses 'sorry'`.

**Dashboard at review:** regenerated, identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); mirror table re-synced. **Debt added:** none
(strict 0, soft 0, no `set_option`/`erw`/seam). **Debt removed:** 2 soft `change`
(`galoisUnitsMap`, `integer_smulCommClass`), retired with the reviewer-verified terms.
**Net delta:** strict 0 → 0, soft 2 → 0. Frontier 94 → 98. This is still the scaffold task,
the one task allowed to raise the baseline. The +4 are new anchored spec/obligation holes:
`quotientCohH2UnitsIso` IsIso, `isGalois_maximalUnramified`, `frobeniusMaximalUnramified_apply`,
`brauerAddEquiv_apply_layer`. `annotations.json`: both soft entries removed. The worker made
that edit, the reviewer checked it, and the empty file is correct.

**Design debt from the previous review: all six findings retired.** Each was checked against its
node:
1. `layerInv` is now the bridge, then `inv F_U F_V`, then the `layerIndex_eq_finrank` transport.
   It has no sorry of its own, so `formationModule` and `localReciprocityMap` are tied to `inv`.
2. `layerMulEquiv`, `layerCohH{1,2}UnitsIso`: real restriction map and real
   `groupCohomology.map` of the compatible pair. Only bijectivity and `IsIso` are open.
3. `invUnramified` is eval-at-Frob ∘ `H2TrivialIntAddEquiv` ∘ `v_L*`. `H2TrivialIntAddEquiv` is
   sorry-free and is built on CFT_clean's `hTwoZIsoHOneQModZ`. The reviewer confirmed that this
   is the `δ` used in `finrec_nakayama_map_spec` (`deltaIso`).
4. `normResidueMulEquiv` is induced by `finiteRec` at a cocycle representing `fundamentalClass`.
   The sign check is done: the reviewer re-derived `χ(rec x) = v_K(x)·χ(Frob)` from
   `finrec_nakayama_map_spec`, so the `+` sign stands.
5. `brauerAddEquiv_apply_layer` states the "restricts to `inv_{L/K}`" clause through the new
   bridge `quotientCohH2UnitsIso`. Every Brauer class comes from some layer, so this alone
   determines `inv_K`.
6. `frobeniusMaximalUnramified_apply` pins `Frob` on `⋃ Kₙ`, and `isGalois_maximalUnramified`
   is stated. Carry-forward 2 is closed: the Frobenius triple is now under
   `LocalField.IsUnramified.*`, and `content.tex` is updated.

**Lesson.** Real data with sorried `Prop` obligations cost only +4 holes net. Splitting values
into obligations moved some sorries around, and layerInv/H2TrivialIntAddEquiv each lost one.
In exchange, every downstream statement now refers to a specific map. Part II records the
patterns that worked. Next time, scaffold *defined-as* maps this way from the first commit.


### 2026-10-30 — task lcft-02-nodetasks (review; verdict request_changes)

**Scope.** Commit `2b2e39a` adds task YAMLs only: 44 proof tasks `tasks/lcft-1x..9x-*.yaml` and
the `lcft-02` notes. **No Lean, blueprint, or baseline change.** The branch is stacked on the
approved but unmerged `lcft-01` commits, so `origin/main...HEAD` also shows the scaffold. That
part was reviewed under `lcft-01` (entries above) and was not re-reviewed here. Gate re-run by
the reviewer: `LOCAL-CFT GATE PASS`. 281 decls were swept and 129 reach `sorryAx`. Frontier:
98 → 98.

**Dashboard at review:** regenerated, identical to the committed copy; mirror re-synced.
**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 0 → 0.
`annotations.json` is unchanged (empty, correct).

**What the reviewer checked mechanically.** Scripts reuse `dashboard/generate.py`'s
comment-stripper and `nearest_decl`:
- *Coverage.* 95 sorried decls carry 98 textual sorries. Each one appears in exactly one task's
  "Sorries to ratchet down" list, with the right count. The listed counts sum to 98.
- *DAG.* All `\uses{}` edges were parsed from `content.tex`, mapped to their owning tasks, and
  compared with `depends_on`. Some nodes are sorry-free but not `\leanok`, so they have no owning
  task. Their edges were traced *through* those nodes. One real edge is missing even after the
  transitive closure of `depends_on`: `lcft-52` (`exists_tateTrivial_unitsSubgroup`) states over
  `integerUnitsRep`. That uses `integerMulSemiringAction`, which uses `algEquiv_vle_iff`, which is
  sorried and owned by `lcft-11`. Nothing else is missing.
- *Schema.* `tend-task verify tasks` reports the set as valid. Priorities match the stated spine.
- *Critical path.* The worker claims a depth of 16 (15 to `lcft-90`). The reviewer's
  longest-path computation over `depends_on` agrees.

**Gap found.** Twelve nodes are not `\leanok` and have zero sorries of their own. None of the 44
tasks is told to `\leanok` them once their dependencies land: `def:ram-inertia`, `def:unramified`,
`def:units-rep`, `def:galois-units-map`, `def:unramified-of-degree`, `def:max-unramified`,
`def:integer-units-rep`, `thm:h2-int-hom`, `def:layer-inv`, `def:local-reciprocity`,
`def:universal-norm-subgroup`, `def:tate-nakayama-duality`. `lcft-80` exists for exactly this job
on node 7, so the omission is inconsistent with the task set's own design.

**Lesson (task authoring).** When `depends_on` is derived from `\uses{}`, a sorry-free
*definition* node is not a dependency sink. Its Lean value can still reach `sorryAx` through an
instance or a sorried lemma, so its edges must be traced through it to the owning tasks of
whatever it uses. A per-node "owner" map that skips such nodes silently drops edges. The drop is
hidden whenever another edge happens to imply the missing one, which held here for 8 of 9 cases.
It is exposed when nothing else does, as with `lcft-52`. Next time, compute the edges over the
transitive closure through unowned nodes, and give each unowned non-`\leanok` node a
certification owner.

### 2026-10-30 — task lcft-02-nodetasks, revision (review; verdict approve)

**Scope.** Worker revision commit `e961881`. It changes task YAMLs only: 19 proof tasks plus the
`lcft-02` notes. No Lean, blueprint, or baseline change. Gate re-run by the reviewer:
`LOCAL-CFT GATE PASS` (281 decls swept, 129 reach `sorryAx`; every sorry anchored).
`tend-task verify tasks` → valid (47 tasks). Frontier: 98 → 98.

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); mirror re-synced. **Debt added:** none.
**Debt removed:** none. **Net delta:** strict 0 → 0, soft 0 → 0. `annotations.json` is unchanged
(empty, correct).

**Both findings from the previous review are fixed:**
1. *Missing edge* → fixed. `lcft-52` now has `depends_on: [lcft-11, lcft-34]`. The note
   gives the chain, and the node-4 decomposition list in `lcft-50..59` is updated in all ten
   copies. `depends_on` references all resolve. The reviewer recomputed the longest path: 18
   including `lcft-00`/`lcft-01`, i.e. 16 proof tasks. That matches the worker's claim, so the new
   edge does not lengthen the critical path.
2. *`\leanok` ownership* → fixed. Each of the 12 sorry-free, non-`\leanok` nodes now has a
   "Blueprint certification" section in exactly one task. The reviewer checked every axiom
   claim in those sections with a scratch `#print axioms` (not committed):
   - The 10 decls of the 8 nodes claimed axiom-clean really are clean. They depend only on
     `propext`/`Classical.choice`/`Quot.sound`.
   - `integerUnitsRep`, `layerInv`, `localReciprocityMap` and `tateNakayamaDuality` do reach
     `sorryAx`, as stated.
   - For the four non-clean nodes, the reviewer also computed each certifier's `depends_on`
     closure. It contains every task the worker names as a sorry source. For `lcft-30` that is
     {11}; for `lcft-72`, {14, 16, 58}; for `lcft-90`, {13, 14, 16, 58, 60, 72}.

**Minor (info, not blocking).** `lcft-90` keeps its older one-line "Also certify …" paragraph
alongside the new certification section. They say the same thing, so this is redundant but
consistent.

**Lesson (task authoring).** The kernel-level cross-check is the right audit for a
`depends_on` graph built from `\uses{}`. The worker used one here: collect the `sorryAx`-carrying
decls reachable from each `\lean{}` name, then check that each one's owner is in the depends-on
closure. It catches edges that a blueprint-only trace misses, because Lean dependencies (instances,
sorried lemmas inside a definition's value) need not appear in `\uses{}`. Next time, run it when
the task set is first authored, not after review.

### 2026-10-30 — task lcft-13-units-rep (review; verdict request_changes)

**Scope.** Worker commit `0785c13`, diffed against local `main` = `6aea136`. `origin/main` is stale
in this worktree, so the three-dot diff against it shows the entire scaffold. Changes:
`Foundations/Layers.lean` (3 sorries filled), `\leanok` on `def:units-rep`,
`thm:units-rep-discrete` and `thm:units-invariants` (statement + proof), the baseline, the
dashboard and the task file. Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (289 decls swept,
126 reach `sorryAx`). Scratch `#print axioms` on `unitsRep`, `isDiscrete_unitsRep`,
`unitsRepInvariantsEquiv` and `unitsRepInvariantsEquivFixedField`: each shows only
`propext`/`Classical.choice`/`Quot.sound`, so the three `\leanok`s are honest. **Frontier: 98 → 95.**

**Statements:** unchanged and faithful to the nodes. The data is the explicit inclusion map
(`AddEquiv.ofBijective` of the pre-existing hom), not a `Classical.choice` iso. The proofs are real:
- discreteness comes from Mathlib `stabilizer_isOpen_of_isIntegral`;
- `G_K`-invariants come from `InfiniteGalois.mem_range_algebraMap_iff_fixed`;
- `U`-invariants come from the definition of `fixedField`.

**Debt added:** soft +3 (2 `change`, 1 `convert`, all in `Foundations.Layers`), plus 1
`unusedVariables` linter warning (`hU`). **Debt removed:** none. **Net delta:** strict 0 → 0,
soft 0 → 3.

**Requested.** The reviewer verified each fix in a scratch copy: it compiles, with no warnings.
1. Drop the unused `hU : IsClosed (U : Set G_K)` from `unitsRepInvariantsEquivFixedField`. This
   strictly generalises the statement and has no callers. Adjust the blueprint node text from
   "closed subgroup" to "subgroup", and the proof sketch to say that
   `(Kˢᵉᵖ)^U = F_U` holds by definition of `F_U`, while the Galois property is used only for
   `U = G_K` (`F_{G_K} = K`).
2. Replace `change …; obtain ⟨v, rfl⟩ := Additive.ofMul.surjective y` in `unitsRepInvariantsEquiv`
   with `let v : (SeparableClosure K)ˣ := Additive.toMul y`.
3. Delete the dead `change` in `unitsRepInvariantsEquivFixedField`.

After the fixes, the expected state is soft 1 (the `convert`) and 0 non-sorry linter warnings.

**Lesson.** The gate's "standard-linter notices" counter mixes the frontier's
`declaration uses 'sorry'` echo with real linter warnings. A new `unusedVariables` warning in a
sorry-free decl therefore hides in a falling number (95 → 93 here). The reviewer must filter out
`uses 'sorry'` lines and read what is left. Lean's unused-variable linter stays silent on a
declaration while its body is `sorry`, so an unneeded hypothesis in a pinned signature only
surfaces when the proof lands. When filling a sorry, check whether every pinned hypothesis was used.


### 2026-10-30 — task lcft-13-units-rep, revision (review; verdict approve)

**Scope.** Worker revision commit `30c09a5` on top of `0785c13`, diffed against local `main`'s
merge base `6aea136`. Changes: `Foundations/Layers.lean` (the three requested fixes), the
`thm:units-invariants` statement/proof text in `content.tex`, the task notes. Gate re-run by the
reviewer: `LOCAL-CFT GATE PASS` (289 decls swept, 126 reach `sorryAx`; every sorry anchored).
Scratch `#print axioms` on `unitsRep`, `isDiscrete_unitsRep`, `unitsRepInvariantsEquiv`,
`unitsRepInvariantsEquivFixedField`: only `propext`/`Classical.choice`/`Quot.sound`, so the three
`\leanok`s stand. **Frontier: 98 → 95** (unchanged by the revision).

**All three requests from the previous review are done:**
1. `hU : IsClosed U` dropped from `unitsRepInvariantsEquivFixedField`. Strict generalisation, no
   callers on the branch or on local `main`. Blueprint node now says "every subgroup U"; the proof
   sketch says `(Kˢᵉᵖ)^U = F_U` by definition, and the Galois property is used only for `U = G_K`.
   Docstring matches. Statement re-read against the node: faithful.
2. `unitsRepInvariantsEquiv` uses `let v : (SeparableClosure K)ˣ := Additive.toMul y`; the
   `change`/`obtain` pair is gone.
3. The dead `change` in `unitsRepInvariantsEquivFixedField` is gone. Also
   `mul_comm a b ▸ hab` → `(mul_comm b a).trans hab` (no `▸` cast in a term proof).

**Dashboard at review:** regenerated, identical to the committed copy; mirror re-synced.
**Debt added:** none. **Debt removed:** soft −2 (both `change`s), linter −1 (`unusedVariables`).
**Net delta:** strict 0 → 0, soft 3 → 1, non-sorry linter warnings 1 → 0. `annotations.json`:
the remaining `convert` is recorded `removable:true` with the measured replacement.

**Merge note.** Local `main` has advanced with `lcft-14` (`c2ad5a6`, frontier 98 → 93, also in
`Foundations/Layers.lean`). `git merge-tree` shows `Layers.lean` and `content.tex` auto-merge; the
conflicts are confined to `TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`
(both sides lowered it from 98). Resolve by regenerating the dashboard, setting the baseline to the
merged census (expected 90) and re-syncing the mirror table.

**Lesson.** When a review claims "retiring this needs a Mathlib lemma", measure it first. Here the
`convert` retires with a stated set equality and `rw`, without new API. The one trap: in
`(MulAction.stabilizer _ x : Set G)` the `_` stops the `Subgroup → Set` coercion from elaborating,
so name the group.


### 2026-10-30 — task lcft-13-units-rep, re-review after the merge of `main` (verdict approve)

**Scope.** The only commit since the previous approve (`9060bd5`) is the merge `3668fae`, which brings
local `main` (`lcft-14`, `5349243`) into the branch. It resolves the bookkeeping conflicts predicted
in the previous entry: baseline 90, dashboard regenerated, ledger and annotations merged. The
three-dot diff against `origin/main` contains exactly the lcft-13 work: the three `Layers.lean`
proofs, the `hU` binder drop, three `\leanok`s, and the `thm:units-invariants` text. The
reviewer's gate re-run gives `LOCAL-CFT GATE PASS` (292 decls swept, 114 reach `sorryAx`; every
sorry anchored; no umbrella namespace). **Frontier on the branch: 93 → 90** (the lcft-13 delta is
still −3).

**Checks re-done on the merged tree.** Statements re-read against `def:units-rep`,
`thm:units-rep-discrete` and `thm:units-invariants`: all faithful. `unitsRepInvariantsEquivFixedField`
has no `hU`, and the node now says "every subgroup". There are no callers on the branch or on
`origin/main`. The stack is CFT_clean's `ContinuousCohomology.IsDiscrete`/`classInv`, and the
proofs use only Mathlib's `stabilizer_isOpen_of_isIntegral` and
`InfiniteGalois.mem_range_algebraMap_iff_fixed`. Nothing is assumed and nothing is copied. The
regenerated dashboard is byte-identical to the committed `SUMMARY.md`.

**Debt added:** none. **Debt removed:** none (since `9060bd5`). **Net delta:** strict 0 → 0, soft
3 → 3 on the branch. The soft items are lcft-14's two `change`s and this task's `convert`; all are
removable and annotated.

**Merge note.** `origin/main` (`0583c5b`) has advanced with `lcft-33` (`Galois.lean` only, census
92). `git merge-tree` shows the Lean and blueprint files auto-merging. Conflicts are again limited to
`TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`. To resolve: set the baseline to
**89**, regenerate the dashboard (soft stays 3, strict 0), keep both log entries (lcft-33's and
lcft-13's), and re-sync the mirror table.

**Lesson.** When a merge from `main` touches only bookkeeping files, redo the re-review on the
merged tree: gate, dashboard regenerated, three-dot diff confirmed to be exactly the task's own
work. Bookkeeping conflicts happen every time two frontier-lowering tasks land in parallel.
Resolve the baseline by recomputing it (`sorry_census.py --set-baseline` on the merged tree), never
by picking either side's number.


### 2026-10-30 — task lcft-14-layer-galois (review; verdict approve)

**Scope.** Worker commit `c2ad5a6`, on top of local `main` (`6aea136`). `origin/main` is stale at
`4b98c58`, so the review diffed against `main...HEAD`. Changes: proofs of the five node-0 sorries
in `Foundations/Layers.lean` (`finiteDimensional_fixedField`, `isGalois_fixedField_of_normal`,
the bijectivity field of `layerMulEquiv`, `layerIndex_eq_finrank`, `layerIndex_ne_zero`);
`\leanok` on `thm:open-subgroup-fixed-field`, `def:layer-galois-equiv` and `thm:layer-index`;
baseline, dashboard, task notes. **No statement changed.** Gate re-run by the reviewer:
`LOCAL-CFT GATE PASS` (284 decls swept, 117 reach `sorryAx`). Frontier: **98 → 93**.

**Checks.** The reviewer ran `#print axioms` in a scratch file (not committed) on all seven
`\lean{}` names of the three nodes. All depend only on `propext`/`Classical.choice`/`Quot.sound`,
so the `\leanok`s are earned. The proofs use only Mathlib's infinite Galois correspondence
(`InfiniteGalois.fixingSubgroup_fixedField`, `isOpen_iff_finite`, `normal_iff_isGalois`,
`finrank_eq_fixingSubgroup_index`, `AlgEquiv.restrictNormalHom_surjective`) and the tower law.
Nothing is assumed. `layerMulEquiv` is still the explicit restriction map: only its `sorry`
bijectivity proof was filled, so the value is not an arbitrary iso. No new linter warnings in
the module beyond the frontier's `declaration uses 'sorry'`.

**Dashboard at review:** regenerated, identical to the committed copy; mirror re-synced.
**Debt added:** strict none. Soft: +2 `change` (`Foundations.Layers::change::isGalois_fixedField_of_normal`,
`Foundations.Layers::change::layerIndex_eq_finrank`). Both are removable, with replacements
checked against the build (Part II "Soft debt") and annotated. **Debt removed:** none.
**Net delta:** strict 0 → 0, soft 0 → +2. This does not block approval, because soft debt is
excluded from the strict total. It is a follow-up for the next contributor to touch `Layers.lean`.

**Watch item (not this diff's debt).** A *standalone* copy of `Layers.lean` compiled with
`lake env lean` fails with a `typeclass` heartbeat timeout (`MulAction F_U F_W`). The failure is
at the statement of the pre-existing sorried inflation-compatibility lemma near line 366, and it
happens both with and without this diff's edits. The in-tree `lake build` is green. If that lemma's
proof task hits the same timeout in-tree, look first at the three stacked `letI := fixedFieldAlgebra …`
instances. Do not add a heartbeat bump.

**Lesson.** The worker's route (`fixingSubgroup_fixedField` on `⟨U, U.isClosed⟩`, then the
finite-level lemma) is the general pattern for transporting a subgroup statement to a fixed-field
statement in this repo. The next layer tasks (`lcft-16`, `lcft-17`) can reuse it as is.

### 2026-10-30 — task lcft-32-finite-field-units-trivial (review; verdict approve)

**Scope.** Worker commit `b103fe6` on `6aea136`. `origin/main` is stale. Local `main` has since
taken `lcft-14` (`c2ad5a6`, `5349243`), so the review diffed `6aea136..b103fe6`. Changes: the
proof of `FiniteField.tateTrivial_units` in `GroupCohomology/Galois.lean` (3 new Mathlib
imports: `FiniteCyclic`, `Hilbert90`, CFT_clean `CriterionGeneral`); `\leanok` on
`thm:finite-field-units-trivial` (statement and proof, with the sketch rewritten to the route
taken); a new `\leanok` Mathlib node `thm:cyclic-cohomology-complex`;
`groupCohomology.exists_div_of_norm_eq_one` added to `thm:hilbert90`; `rem:lean-conventions`
reworded; baseline, dashboard and task notes. **No statement changed.** Gate re-run by the
reviewer: `LOCAL-CFT GATE PASS` (283 decls swept, 128 reach `sorryAx`). Frontier: **98 → 97**
on the branch, **93 → 92** after the merge.

**Checks.** Scratch `#print axioms FiniteField.tateTrivial_units` (not committed) gives
`propext`/`Classical.choice`/`Quot.sound` only, so the `\leanok` is earned. The proof is genuine.
It reduces to `Hⁿ`, `n ≥ 1`, on every subgroup, via CFT_clean's
`tateTrivial_of_groupCohomology_vanishing`. It identifies `H ≅ Gal(ℓ/ℓᴴ)` via
`subgroupEquivAlgEquiv`, so that `∏_{h∈H} h y = N_{ℓ/ℓᴴ}(y)` (`norm_eq_prod_automorphisms`).
Even degrees use Mathlib's `FiniteField.unitsMap_norm_surjective`, and odd degrees
`exists_div_of_norm_eq_one` (cyclic Hilbert 90). Both are real Mathlib theorems, read in source,
with no extra hypothesis smuggled in. No periodicity/Herbrand is needed, so dropping
`thm:cyclic-periodicity` from the proof's `\uses` is correct. The new node's even/odd
complexes (`A →N A →σ-1 A`, `A →σ-1 A →N A`) match Mathlib's `normHomCompSub`/`subCompNormHom`.
The only warnings when the module is compiled standalone are the three remaining sorries. The
merge with `main` conflicts only in generated files (`dashboard/SUMMARY.md`,
`scripts/.sorry-baseline`); regenerate them after the merge (expected 92).

**Dashboard at review:** the branch's committed `dashboard/SUMMARY.md` regenerates byte-identical.
The mirror table above is synced to the post-merge tree. **Debt added:** strict none. Soft: +2
`change`, one key: `GroupCohomology.Galois::change::FiniteField.tateTrivial_units`. Both carry
weight in budget; the obstruction is in Part II "Soft debt", and the item is annotated
`removable:true` with the unverified candidate fix in `needs`. **Debt removed:** none.
**Net delta:** strict 0 → 0, soft +2 (post-merge 2 → 4), frontier −1. The worker's summary says
"No new debt". That holds for strict debt only. Next time, report soft markers too.

**Lesson.** Proving a cyclic-group vanishing result goes faster through Mathlib's explicit
periodic complex (`groupCohomologyIsoEven/Odd` plus `moduleCat_exact_iff`) than through
Herbrand/periodicity. The even case becomes a norm-surjectivity statement and the odd case
cyclic Hilbert 90, both already in Mathlib. lcft-53/54 may be able to reuse this pattern. The
cost is the carrier seam above: pay it once with apply lemmas rather than with a `change` per
site.

### 2026-10-30 — task lcft-32-finite-field-units-trivial (re-review after merge; verdict approve)

**Scope.** Merge commit `d55126b` (`main` @ `5349243` into the branch) on top of the approved
worker commit `b103fe6`. The diff was taken as `main...HEAD`, because `origin/main` is stale at
`4b98c58`. The merge brings in only `lcft-14`'s already-reviewed `Layers.lean` and its
blueprint/task changes, plus the regenerated `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`
(92). The lcft-32 Lean diff is unchanged: the proof of `FiniteField.tateTrivial_units`, with no
statement edits.

**Checks.** The reviewer re-ran the gate on the merged tree: `LOCAL-CFT GATE PASS` (286 decls
swept, 116 reach `sorryAx`; anchoring and naming lint OK). Scratch `#print axioms
FiniteField.tateTrivial_units` gives `propext`/`Classical.choice`/`Quot.sound`. The statement
was checked against `thm:finite-field-units-trivial`: `TateTrivial (Rep.ofAlgebraAutOnUnits k ℓ)`
means every subgroup and every `q`, and finiteness of `k` follows from `[Algebra k ℓ]` with `ℓ`
finite. That is faithful. The Mathlib source of `groupCohomology.exists_div_of_norm_eq_one`
(`∃ y : Lˣ, y / g y = x`) matches the cyclic form newly added to `thm:hilbert90`.

**Soft-debt retest.** The reviewer tried replacing both `change`s with a terminal
`simp [Rep.norm, …]` / `simp [Rep.applyAsHom, …]` (scratch copy, not committed). Both fail with
the goal stuck at `ConcreteCategory.hom (ModuleCat.ofHom (Rep.Hom.hom (Rep.ofHom
{ toLinearMap := Representation.norm …, … })).toLinearMap) (Additive.ofMul y)`. This confirms the
Part II obstruction: the carrier-level apply lemma is missing. The annotation stays
`removable:true` with the same `needs`.

**Dashboard at review:** regenerated, identical. **Debt added:** none in this round (the merge
introduces no markers). **Debt removed:** none. **Net delta:** strict 0 → 0, soft 4 → 4. Frontier
93 → 92 relative to `main`.

### 2026-10-30 — task lcft-10-normalized-valuation (review; verdict request_changes)

**Scope.** Worker commit `bca7fc6` on top of `6aea136`. It touches
`Foundations/Basic.lean` (fills `addVal`, `addVal_integer`, `addVal_surjective`, `ker_addVal`, and
adds two sorry-free helpers, `addVal_sub_addVal_eq` and `addVal_div`), `content.tex` (`\lean{}` list
extended and `\leanok` on both nodes), the dashboard, the baseline and the task file. (`origin/main`
on this box is stale at `4b98c58`, so the reviewer diffed against local `main`.) Gate re-run by the
reviewer: `LOCAL-CFT GATE PASS` (289 decls swept, 125 reach `sorryAx`; every sorry anchored).
Frontier: 98 → 94.

**Dashboard at review:** regenerated, identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); mirror re-synced. **Debt added:** 0 strict;
2 soft `change`, both in `ker_addVal`. The task notes say "No new tracked debt". That holds for the
strict classes but leaves out the 2 soft items. **Debt removed:** none. **Net delta:** strict 0 → 0,
soft 0 → 2, frontier −4. `annotations.json`: one entry,
`Foundations.Basic::change::ker_addVal`, `removable:true`, with both verified replacements.

**Checked and fine.** All four pinned signatures are unchanged from the scaffold. `addVal` is the
blueprint's construction `v(a/b) = addVal a − addVal b`, not an arbitrary hom. Well-definedness is
genuinely proved (`ad = cb` ⇒ the integer differences agree, via `ENat.toNat_add` and finiteness).
`addVal_div` pins the value on every representative, so the old "existential sorry-valued `addVal`"
note is retired (Part II updated). `addVal_surjective` goes through a uniformiser
(`addVal_uniformizer`, `map_zsmul`). `ker_addVal` goes through `addVal_eq_iff_associated`. No
over-strong import is involved. `#print axioms`: whitelist only. No cohomology is involved, so
the stack check is vacuous. No copied text.

**Sent back (quality).**
1. Remove the two `change`s. The replacements are verified (Part II "Soft debt").
2. In `addVal`, `map_add'` restates the whole defining expression inside `rep`. Factor the raw
   function out once (Part II "Building a homomorphism out of a choice of representative").
   Also, `letI h := …` binds a `Prop` proof, not an instance, so it should be `let`; the reviewer
   checked that `let` elaborates.
3. Optional: the local `hfin` (`addVal ≠ ⊤` off zero) is re-proved three times. A single
   `private` lemma would cover all three uses.

**Lesson.** The Part II rule "try the bare `exact` first; add `change` only if unification fails"
was on file and was not applied. The task protocol lists only *strict* classes under "no new
tracked debt", so workers read soft debt as free. Next time, task YAMLs should name `change`
explicitly, and a worker's "no new debt" claim should be checked against the regenerated dashboard
diff, not taken from the notes.

### 2026-10-30 — task lcft-10-normalized-valuation, revision (review; verdict approve)

**Scope.** Revision commit `2fdf523` on top of `bca7fc6` and the ledger commit `361cd4b`. It
changes `Foundations/Basic.lean` (the `addVal` refactor and `ker_addVal`), the `\lean{}` list of
`def:normalized-valuation` (`+ addValFun, addValFun_div`), the dashboard, `annotations.json` (entry
retired), the task file, and a small `TechDebt.md` edit. Gate re-run by the reviewer:
`LOCAL-CFT GATE PASS` (293 decls swept, 125 reach `sorryAx`; every sorry anchored). `#print axioms`
on `addVal`, `addVal_integer`, `addVal_surjective`, `ker_addVal` and `addVal_div` gives
`[propext, Classical.choice, Quot.sound]`. Frontier for the task: 98 → 94 (−4).

**Debt.** Added: 0 strict, 0 soft. Removed: `Foundations.Basic::change::ker_addVal` (×2, soft).
Both `change`s were replaced by the reviewer-verified terms
(`rw [AddMonoidHom.mem_ker, Additive.mem_toAddSubgroup, MonoidHom.mem_range]` and
`exact (eq_div_iff hbK).2 (congrArg ((↑) : 𝒪[K] → K) hu')`). **Net delta over the whole task:**
strict 0 → 0, soft 0 → 0, frontier −4. `annotations.json` is `{}`, consistent with the ledger.

**Faithfulness.** All four pinned signatures are byte-identical to the scaffold. `addVal` is the
blueprint construction `v(a/b) = addVal a − addVal b`. `addVal_div` pins it on every
representative. The new helpers `addValFun`, `addValFun_div` and `addVal_sub_addVal_eq` are
anchored in `def:normalized-valuation` and are sorry-free. `\leanok` on both nodes (definition;
theorem statement and proof) is correct.

**Quality.** All three send-back items are done: no `change`, the raw function is factored, `let`
replaces `letI`, and the finiteness/representative facts are single `private` lemmas. Terminal
`simp`s only, no `erw`, no `set_option`. Every public decl has a docstring.

**Process note (not blocking).** The worker edited `TechDebt.md`, which the reviewer owns (the
mirror soft row and the open-items paragraph). The edit was accurate, and this review confirmed it.
Next time, the worker should leave `TechDebt.md` alone. Retiring its own `annotations.json` entry is
fine.

**Merge note.** Local `main` has moved on (lcft-14, `c2ad5a6`, 98 → 93). `git merge-tree` shows
conflicts only in generated or ledger files: `scripts/.sorry-baseline` (93 vs 94, and the merged
value should be 89), `dashboard/SUMMARY.md`, and `TechDebt.md` (both sides append log entries).
The Lean files and `content.tex` auto-merge. To resolve: regenerate the dashboard, set the baseline
from the census, and keep both log entries.


### 2026-10-30 — task lcft-10-normalized-valuation, re-review after the merge with `main` (verdict approve)

**Scope.** The branch is the approved revision (`2fdf523` + ledger `04ce074`) plus operator merge
`3eeec26`, which brings in lcft-14 (`c2ad5a6`, `5349243`). `origin/main` is now `0583c5b`, so
`origin/main...HEAD` shows only lcft-10's own change: `Foundations/Basic.lean`, the two
`content.tex` nodes, baseline, dashboard, task file, ledger. The reviewer checked the merge
resolution. Lean files and `content.tex` auto-merged with no hand edits. `scripts/.sorry-baseline`
is 89 (= 93 − 4, census-verified). `dashboard/SUMMARY.md` regenerates byte-identically. Both log
entries are kept here, and the mirror table above already carries the post-merge numbers. Gate
re-run by the reviewer: `LOCAL-CFT GATE PASS` (296 decls swept, 113 reach `sorryAx`; every sorry
anchored; 86 standard-linter notices, all `declaration uses 'sorry'`). A standalone
`lake env lean` of `Foundations/Basic.lean` produces no warning in the valuation section other
than sorry warnings, and those all come from later decls.

**Re-checked.** The four pinned signatures (`addVal`, `addVal_integer`, `addVal_surjective`,
`ker_addVal`) are unchanged from the scaffold and faithful to `def:normalized-valuation` /
`thm:addVal-surjective-ker`. `addVal` is the blueprint's explicit construction. The helpers
(`addValFun`, `addValFun_div`, `addVal_div`, `addVal_sub_addVal_eq`) are anchored, sorry-free, and
have docstrings. No cohomology is involved, so the stack check is vacuous. No copied text.

**Debt.** Added: none. Removed: none in this step (the `ker_addVal` soft pair was already retired
in `2fdf523`). **Net delta (this step):** strict 0 → 0, soft 2 → 2 (both lcft-14's, in
`Foundations.Layers`, annotated removable). Frontier for the merged tree: 93 (main) → 89.
`annotations.json` is unchanged and consistent with the mirror table.

**Lesson.** When a branch is approved and then merged with `main` before landing, a re-review only
needs three checks. First, the Lean diff against the new `origin/main` must be exactly the
approved change. Second, the generated files (baseline, `SUMMARY.md`) must match a fresh
regeneration, not a hand edit. Third, the ledger merge must keep both sides' log entries.

### 2026-10-30 — task lcft-33-additive-trivial (review; verdict approve)

**Scope.** Worker commit `69f0a77`. It proves `IsGalois.tateTrivial_ofAlgebraAut`
(`thm:additive-trivial`) through the normal basis theorem. It adds one sorry-free helper,
`IsGalois.normalBasis_equivFun_smul`, anchored in the node's `\lean{}` list. It also marks the
node's statement and proof `\leanok`, and lowers the baseline. Gate re-run by the reviewer:
`LOCAL-CFT GATE PASS` (282 decls swept, 128 reach `sorryAx`). A scratch `#print axioms` shows both
decls depend only on `propext`/`Classical.choice`/`Quot.sound`. The module builds with no linter
warnings on the new code. Frontier: 98 → 97.

**Faithfulness.** The statement is unchanged from the scaffold:
`TateTrivial (Rep.ofAlgebraAut K L)`, i.e. `Ĥ^q(H, L) = 0` for every `H ≤ Gal(L/K)` and every
`q ∈ ℤ`. This is exactly the node. The route is the blueprint's: normal basis gives an iso with
`ind(trivial K)`, which is induced, hence Tate-trivial (CFT_clean). There is no hidden assumption,
because the iso is built from Mathlib's `IsGalois.normalBasis` and checked pointwise.

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); mirror re-synced. **Debt added:** none.
**Debt removed:** none. **Net delta (this diff):** strict 0 → 0, soft unchanged. The diff does
not touch `annotations.json`.

**Post-merge re-review (`92fc565`, `main` = `5349243` merged in).** The branch was brought up to
date by a merge of `main` after `lcft-14-layer-galois`. The merge touches no line of the lcft-33
code. The reviewer re-ran the gate on the merged tree and got `LOCAL-CFT GATE PASS` (285 decls
swept, 116 reach `sorryAx`, 89 standard-linter notices, all `declaration uses 'sorry'`). Frontier
after the merge: 93 → 92. The task file's "98 -> 97" is the pre-merge count; the delta, −1, is
the same. The regenerated dashboard is byte-identical to the committed copy. Soft debt stays at 2
`change`s in `Foundations.Layers`. Both come from lcft-14 and are annotated as removable. lcft-33
adds none. Strict 0 → 0, soft 2 → 2.

**Lesson.** Factoring out the pointwise equivariance lemma kept the `Rep.mkIso` obligation to one
`ext x τ; exact …` line, so no `change` was needed (cf. Part II "Soft debt"). The technique is
recorded under Part II "Reusing CFT_clean's abstract core". The helper is a Mathlib candidate
(Part IV).

### 2026-10-30 — task lcft-50-units-invariants-iso (review; verdict approve)

**Scope.** Worker commit `9205497`, on top of `6aea136`. `origin/main` is stale, and local `main`
has meanwhile gained lcft-14 (`c2ad5a6`, `5349243`), so the review diffed against `main...HEAD`.
It fills both node-4-leaf sorries in `GroupCohomology/Galois.lean`:
- `IsGalois.unitsRepInvariantsIso` is now the explicit `Rep.mkIso` of the ℤ-linear equivalence
  `unitsInvariantsLinearEquiv` (`x ↦ x` into `(Lᴴ)ˣ`, with the inclusion as inverse).
  Equivariance comes from `AlgEquiv.restrictNormal_commutes`.
- `IsGalois.unitsRepInvariantsIso_inflation` follows from `groupCohomology.map_comp` and
  `map_congr`. Both components close by `rfl`.

There are two new sorry-free helpers, `mem_unitsInvariants_iff` and `unitsInvariantsLinearEquiv`.
Both are added to the node's `\lean{}`. `\leanok` is set on `thm:units-invariants-iso` and on its
new `proof`. **No signature changed.** Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (293
decls swept, 127 reach `sorryAx`). Frontier on the branch: **98 → 96 (−2)**.

**Checks.**
- *Axioms.* `#print axioms` in a scratch file (not committed) on all four `\lean{}` names gives
  `propext`/`Classical.choice`/`Quot.sound` only, so the `\leanok` is earned.
- *Value.* The iso is the blueprint's construction ("`x ↦ x`, inverse the inclusion"), not a
  `Classical.choice` iso. This is the sorry-valued-data rule of Part II.
- *Faithfulness.* The statement was pinned in lcft-01 and is unchanged. The new `proof` text in
  `content.tex` matches the Lean route.
- *Copying.* None found: no kbuzzard text, no Lubin–Tate.

**Dashboard at review.** Regenerated on the branch: frontier 96, soft 1, identical to the committed
copy. Regenerated on a trial merge into `main` `5349243`: frontier 91, soft 3. The mirror is synced
to the trial merge.
- **Debt added:** strict none. Soft: +1 `change`
  (`GroupCohomology.Galois::change::mem_unitsInvariants_iff`). It is removable, and the replacement
  was checked against the build (Part II, "`Rep` carriers"). It is annotated `removable:true`.
- **Debt removed:** none.
- **Net delta:** strict 0 → 0, soft +1. Soft debt does not block approval (lcft-14 precedent).

**Merge note.** The branch conflicts with `main` in `scripts/.sorry-baseline` (96 vs 93) and in
`dashboard/SUMMARY.md`. The correct merged baseline is **91**: the trial merge plus
`sorry_census.py` give 91. Regenerate `SUMMARY.md` after the merge. This file and
`annotations.json` were written on top of `main`'s versions. They are supersets of `main`'s, so if
they conflict, take this branch's copy.

**Lesson.** A finite Galois descent statement for `Rep` modules is cheap when the value is built
by hand. Membership in the invariants reduces to `mem_fixedField_iff`. The `Rep.mkIso`
equivariance closes by `restrictNormal_commutes`. The cohomology compatibility is
`map_comp` + `map_congr` with `rfl` components. Next time, try that last pattern first for any
"identification carries inflation to the change-of-layer map" lemma (`lcft-16`/`lcft-17`).

### 2026-10-30 — task lcft-50-units-invariants-iso, post-merge re-review (verdict approve)

**Scope.** Merge commit `aacd7d6` brings `main` `5349243` (lcft-14) into the approved branch
(`9205497` + ledger `032ca7f`). It resolved the four predicted conflicts (`TechDebt.md`,
`dashboard/SUMMARY.md`, `dashboard/annotations.json`, `scripts/.sorry-baseline`). The diff
against `main` is still the lcft-50 contribution alone. `Galois.lean`, the `content.tex` node and
the task file are unchanged since the first review.

**Checks.**
- The reviewer re-ran the gate on the merged tree: `LOCAL-CFT GATE PASS`.
- `scripts/.sorry-baseline` = **91**, which matches the census. `python3 dashboard/generate.py`
  leaves the tree clean, so the committed `SUMMARY.md` is current.
- `annotations.json` has all three soft items: the two lcft-14 items and the lcft-50 item.
- `#print axioms` on `unitsRepInvariantsIso` and `unitsRepInvariantsIso_inflation` gives
  `propext`/`Classical.choice`/`Quot.sound` only.
- The reviewer re-checked the soft-`change` replacement for `mem_unitsInvariants_iff`
  (`exact Additive.toMul.injective (Units.ext (hx h.1 h.2))`) in a scratch file against the merged
  build, and it elaborates. The annotation stays `removable:true`.

**Dashboard at review.** Frontier 91 on the merged tree (`main` 93 → 91, −2). Strict 0. Soft 3.
- **Debt added (this re-review):** none. The +1 soft `change` was already logged above.
- **Debt removed:** none.
- **Net delta vs `main`:** strict 0 → 0, soft 2 → 3 (+1, removable, annotated).

**Lesson.** When a branch is approved against a stale base, sync the reviewer's ledger to a
trial merge with the moving `main`. That made this merge mechanical: the ledger and annotations
on the branch were supersets of `main`'s, and the baseline had been pre-computed. Keep doing it.

**Second merge with `main` (lcft-33, `0583c5b`).** `main` moved again after the re-review. The
merge with `main` auto-merged `Galois.lean`, because lcft-33 and lcft-50 touch different
declarations. It conflicted only in `TechDebt.md`, `dashboard/SUMMARY.md` and
`scripts/.sorry-baseline`. Resolved like this: the baseline goes to **90** (`main` 92 minus lcft-50's
two). `SUMMARY.md` is regenerated. Both journal entries are kept. Frontier is 90 and soft debt is 3.

### 2026-10-30 — task lcft-50-units-invariants-iso, re-review after the lcft-33 merge (verdict approve)

**Scope.** Merge commit `1347c05` (`0709b52` + `main` `0583c5b`). The reviewer diffed
`origin/main...HEAD` (`origin/main` = `0583c5b`, now current). The diff is the lcft-50
contribution alone: the two filled decls, the two helpers, the `\leanok` node + proof, the
baseline, the dashboard, the task file and this ledger. `git diff 9205497 HEAD -- Galois.lean`
shows that the merge brought in only lcft-33's lines (`normalBasis_equivFun_smul`,
`tateTrivial_ofAlgebraAut`, the `HomTensor` import). No lcft-50 line changed.

**Checks.**
- Gate re-run on the merged tree: `LOCAL-CFT GATE PASS`. 87 standard-linter notices, all
  `declaration uses 'sorry'`.
- `scripts/.sorry-baseline` = **90**, which matches the census. `python3 dashboard/generate.py`
  leaves the tree clean.
- Statements re-read against `thm:units-invariants-iso`. `unitsRepInvariantsIso : (Lˣ)ᴴ` as a
  `G/H`-rep `≅ Rep.res (G/H ≃* Gal(Lᴴ/K)) (Lᴴ)ˣ` is the node's identification. `_inflation` is
  `map(iso.inv) ≫ inf = galoisUnitsMap K K Lᴴ L`, i.e. "carries inflation to
  `map_{Lᴴ/K→L/K}`", on the profinite-layer-compatible `galoisUnitsMap`. Both are unchanged since
  lcft-01. The value is still the explicit `x ↦ x` construction.
- No kbuzzard text, no Lubin–Tate.

**Dashboard at review.** Frontier 90 (`main` 92 → 90, −2). Strict 0. Soft 3 in 2 files. The
mirror is re-synced to `1347c05`.
- **Debt added:** none (the soft `change` in `mem_unitsInvariants_iff` was logged in the first
  lcft-50 entry).
- **Debt removed:** none.
- **Net delta vs `main`:** strict 0 → 0, soft 2 → 3 (+1, removable, annotated).

**Follow-up (open, soft).** The `mem_unitsInvariants_iff` `change` is still there. Its one-line
replacement was verified twice. The next task that touches `GroupCohomology/Galois.lean` should
retire it.

**Lesson.** Several merges with `main` touched the ledger before this review. Each re-review
should check that the contribution's own lines are unchanged: diff the worker's commit against
`HEAD` for its Lean file. If they are, the statement and proof review carries over, and only the
gate, baseline and dashboard need re-checking.

**Third merge with `main` (lcft-11, `414f44a`).** `main` moved again (lcft-11 closed 5 sorries
in `Foundations/Basic.lean`). Lean files and `content.tex` auto-merged (lcft-11 and lcft-50 touch
different files and nodes). Conflicts only in `TechDebt.md`, `dashboard/SUMMARY.md` and
`scripts/.sorry-baseline`. Resolved: baseline **85** (`main` 87 minus lcft-50's two; matches
`sorry_census.py`), `SUMMARY.md` regenerated, both journals kept, mirror re-synced. Soft debt 3
(2 lcft-14 + 1 lcft-50), all annotated.

### 2026-10-30 — task lcft-50-units-invariants-iso, re-review after the lcft-11 merge (verdict approve)

**Scope.** Merge commit `5ad54e4` (`ed7bf54` + local `main` `414f44a`). `origin/main` is stale
again (`0583c5b`), so the review diffed `main...HEAD`. That diff is the lcft-50 contribution
alone, plus the ledger. `git diff 9205497 HEAD -- GroupCohomology/Galois.lean` shows only
lcft-33's lines, so no lcft-50 line changed since the first review.

**Checks.**
- The reviewer re-ran the gate: `LOCAL-CFT GATE PASS`. 308 decls swept, 97 reach `sorryAx`. 82
  standard-linter notices, all `declaration uses 'sorry'`.
- `scripts/.sorry-baseline` = **85**, which matches `sorry_census.py`. `generate.py` leaves the
  tree clean.
- `#print axioms` in a scratch file outside the repo, on all four `\lean{}` names of
  `thm:units-invariants-iso`, gives `propext`/`Classical.choice`/`Quot.sound` only. The
  `\leanok` stands.
- The statements are still the lcft-01 pins. They are faithful to the node, as checked in the
  earlier entries.

**Dashboard at review.** Frontier 85 (`main` 87 → 85, −2). Strict 0. Soft 3 in 2 files.
- **Debt added:** none.
- **Debt removed:** none.
- **Net delta vs `main`:** strict 0 → 0, soft 2 → 3 (+1, removable, annotated).

**Follow-up (still open, soft).** `GroupCohomology.Galois::change::mem_unitsInvariants_iff`
has survived four reviews. Its one-line replacement is verified. The next task that touches
`GroupCohomology/Galois.lean` (e.g. `FiniteField.tateTrivial_units`) must retire it.

### 2026-10-30 — task lcft-32-finite-field-units-trivial (second re-review after merge of lcft-33; verdict approve)

**Scope.** Merge commit `db02880` (`main` @ `0583c5b`, i.e. after `lcft-33-additive-trivial`,
into the branch). `origin/main` is now `0583c5b`, so `origin/main...HEAD` is exactly the lcft-32
contribution. `git diff 0583c5b db02880` on Lean/blueprint/scripts reproduces the lcft-32 worker
diff verbatim: the merge resolution in `GroupCohomology/Galois.lean` (both proofs now in one file)
and in `content.tex` (both nodes `\leanok`) dropped nothing from either side.

**Checks.** Gate re-run by the reviewer on the merged tree: `LOCAL-CFT GATE PASS` (287 decls
swept, 115 reach `sorryAx`; anchoring and naming lint OK; 88 standard-linter notices, all
`declaration uses 'sorry'`). Scratch `#print axioms FiniteField.tateTrivial_units`:
`propext`/`Classical.choice`/`Quot.sound`. Statement unchanged and faithful to
`thm:finite-field-units-trivial` (see the first review entry). The ingredients are Mathlib's
(`FiniteField.unitsMap_norm_surjective`, `groupCohomology.exists_div_of_norm_eq_one`,
`Rep.FiniteCyclicGroup.groupCohomologyIsoEven/Odd`), none sorried. The two sorries left in
`Galois.lean` belong to other decls (other tasks).

**Soft-debt retest (third attempt, scratch copy, not committed).** Replaced the even-case
`change` with `dsimp only [Rep.FiniteCyclicGroup.normHomCompSub, ShortComplex.moduleCatMk]`
then `rw [ModuleCat.hom_ofHom, LinearMap.sum_apply]`. The `dsimp` exposes the goal as
`ConcreteCategory.hom (ModuleCat.ofHom (Rep.Hom.hom (Rep.res H.subtype (Rep.ofAlgebraAutOnUnits k ℓ)).norm.asHom).toLinearMap) (Additive.ofMul y)`,
but `rw [ModuleCat.hom_ofHom]` finds no `ModuleCat.Hom.hom (ModuleCat.ofHom ?f)` pattern (the
term is `ConcreteCategory.hom`, and the target is not type-correct at implicit transparency).
**Where the difficulty lies:** the `ConcreteCategory.hom`-vs-`ModuleCat.Hom.hom` mismatch on the
`ModuleCat.ofHom` wrapper, *combined with* the `Rep` carrier `↑(Rep.res H.subtype …)` not being
reducibly `Additive ℓˣ`. A `ModuleCat.ofHom_apply`-style rewrite needs the carriers to agree
reducibly, so the `change` is the cheapest correct move. Annotation stays `removable:true`
(soft), `needs` unchanged.

**Dashboard at review:** regenerated, byte-identical to the committed copy; mirror re-synced to
`db02880`. **Debt added:** none in this round. **Debt removed:** none. **Net delta:** strict
0 → 0, soft 4 → 4. Frontier 92 → 91 relative to `main`.

**Merge with `main` `fa5823d` (after lcft-50).** Lean files and `content.tex` auto-merged;
conflicts only in `TechDebt.md`, `dashboard/SUMMARY.md`, `dashboard/annotations.json` and
`scripts/.sorry-baseline`. Resolved: baseline **84** (`main` 85 minus lcft-32's one; matches
`sorry_census.py`), `SUMMARY.md` regenerated, both journals kept. Per lcft-50's open follow-up,
the `mem_unitsInvariants_iff` soft `change` was retired here with its reviewer-verified one-line
replacement (module rebuilds), and its annotation dropped. Soft debt 4 (2 Layers + 2
`tateTrivial_units`), all annotated. `GroupCohomology.Galois` now has 0 sorries.

### 2026-10-30 — task lcft-11-extension-valuation (review; verdict request_changes)

**Scope.** Worker commit `5d9571b`, which touches `Foundations/Basic.lean`, `content.tex`, the
dashboard, the baseline and the task file. `origin/main` in the worktree is stale, so the
contribution was diffed against local `main` (`6aea136`). Five sorries are closed:
`valuativeRelOfFinite` (now real data), `valuativeExtension_valuativeRelOfFinite`,
`valuativeRel_eq_valuativeRelOfFinite`, `isNonarchimedeanLocalField_of_finite` and
`algEquiv_vle_iff`. Four sorry-free helpers are added: `spectralNorm_pow_finrank`,
`ValuativeRel.vle_one_of_eval_eq_zero`, `LocalField.exists_spectralNorm_of_finite` and
`LocalField.vle_valuativeRelOfFinite_iff`. `\leanok` is set on `def:extension-valuation`,
`thm:extension-valuation-unique` (+proof) and `thm:finite-ext-local-field` (+proof). Gate re-run
by the reviewer: `LOCAL-CFT GATE PASS` (292 decls swept, 112 reach `sorryAx`; every sorry is
anchored). The 90 linter notices are all `declaration uses 'sorry'`, and compiling the file
directly shows no other warning. Frontier: 98 → 93.

**Statements.** No signature changed against `main`. The new value of `valuativeRelOfFinite` is
the blueprint's `|x|_L = |N(x)|^{1/[L:K]}` with the common exponent dropped, so it is faithful.
The uniqueness theorem, the Galois invariance (via `Algebra.norm_eq_of_algEquiv`) and the
local-field theorem are proved in full against unchanged statements. No helper assumes what it
proves: `exists_spectralNorm_of_finite` is witnessed by Mathlib's `spectralNorm` and proved
outright.

**Dashboard at review:** regenerated, byte-identical to the committed copy; mirror re-synced.
**Debt added:** 0 strict. 3 soft `change`, all in `isNonarchimedeanLocalField_of_finite`. All
three are removable, and the reviewer verified each fix: delete two, and replace the third with
`unfold ValuativeRel.topologicalSpace` (Part II, "`change` that does nothing").
**Debt removed:** none. **Net delta:** strict 0 → 0, soft 0 → +3, frontier −5.
`annotations.json` records the soft item as `removable:true` with the fix.

**Not counted, recorded as upstream debt.** The rank-one → normed-field block is duplicated in
two declarations. It is Mathlib's own idiom, repeated three times in
`NumberTheory/LocalField/Basic.lean`, so it is not sent back. It becomes Part IV M1. Two of the
new lemmas are general and upstreamable (M2, M3).

**Sent back (request_changes).** (1) Retire the 3 soft `change`s with the verified replacements.
(2) Drop the redundant `by exact` in `hinv`. (3) Optional: sort the import block, and add
`LocalField.vle_valuativeRelOfFinite_iff` to the `\lean{}` list of `def:extension-valuation`.

**Lesson.** Making existential sorried data concrete paid off. Once `valuativeRelOfFinite` is
the norm comparison, its spec is `Iff.rfl`, Galois invariance takes two rewrites, and the
uniqueness proof only has to compare `R` with an explicit relation. Next time, for a "there
exists a structure" node, look for the formula in the blueprint first and use it as the value.


### 2026-10-30 — task lcft-11-extension-valuation (re-review; verdict approve)

**Scope.** Revision commit `8285f7a` on top of `5d9571b`, diffed against local `main` (`6aea136`;
`origin/main` in the worktree is stale). The revision changes nothing in any statement. It (1)
deletes `change spectralNorm K L z < ε` and `change … at hz` in
`isNonarchimedeanLocalField_of_finite`, (2) replaces `change @IsNonarchimedeanLocalField L _ _
(valuation L).subgroups_basis.topology` with `unfold ValuativeRel.topologicalSpace`, (3) turns
`fun y hy => by exact …` in `hinv` into a term, (4) sorts the import block, and (5) adds
`LocalField.vle_valuativeRelOfFinite_iff` to the `\lean{}` list of `def:extension-valuation`.
Every point from the first review is done, including the optional ones.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (292 decls swept, 112 reach `sorryAx`,
every sorry anchored). The only warnings in `Foundations/Basic.lean` are the 10
`declaration uses 'sorry'` lines of the decls this task does not own. Frontier: 98 → 93
(`.sorry-baseline` 93).

**Dashboard at review:** regenerated, byte-identical to the committed copy; mirror re-synced.
**Debt added:** 0. **Debt removed:** 3 soft `change`
(`Foundations.Basic::change::isNonarchimedeanLocalField_of_finite`), annotation deleted.
**Net delta over the task (`main` → `8285f7a`):** strict 0 → 0, soft 0 → 0, frontier −5.

**Merge note.** `main` has moved since this branch was cut: lcft-14 (`c2ad5a6`, `5349243`) also
took the frontier 98 → 93 and edited this file and `dashboard/SUMMARY.md`. Expect textual
conflicts in `TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`. The combined
frontier should be 88. Resolve by keeping both log entries, regenerating the dashboard, and
re-running `sorry_census.py --set-baseline`.
**Done (merge of `main` after lcft-14 and lcft-33):** the Lean files merged cleanly; the
combined frontier is 87 (98 − 5 lcft-11 − 5 lcft-14 − 1 lcft-33), baseline set to 87, dashboard
regenerated, mirror re-synced. Soft debt is lcft-14's 2 annotated `change`s in
`Foundations.Layers`; lcft-11 adds none.

**Lesson.** A round trip is cheap when the request is exact text verified in a scratch build. It
cost the worker one small commit and the reviewer one diff read.

### 2026-10-30 — task lcft-11-extension-valuation (post-merge re-review; verdict approve)

**Scope.** Merge commit `bd13775`. The branch now contains `origin/main` (`0583c5b`), so
`git diff origin/main...HEAD` is the true contribution again. The Lean, blueprint and task-file
diff is the same as at `8285f7a`. The merge only touched `TechDebt.md`, `dashboard/SUMMARY.md`
and `scripts/.sorry-baseline`, and it did so as the previous entry asked.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 296 decls swept, 99 reach `sorryAx`,
every sorry anchored, no umbrella namespace, 84 linter notices (the `sorry` echo). A direct
`#print axioms` on all 10 decls of the three `\leanok` nodes plus the 4 helpers gives only
`[propext, Classical.choice, Quot.sound]`, so the `\leanok`s are earned. Frontier at merge: 92 on
`main` → 87 (`.sorry-baseline` 87, dashboard 87). That is the −5 of this task.

**Dashboard at review:** regenerated, byte-identical to the committed copy; mirror re-synced.
**Debt added:** 0. **Debt removed:** 0 in this pass. The 3 soft `change`s were already retired
at `8285f7a`. **Net delta over the task:** strict 0 → 0, soft 0 → 0 for lcft-11's decls. Repo soft
total is 2, both lcft-14's in `Foundations.Layers`. Frontier −5. `annotations.json` is unchanged and
consistent: it holds only the two lcft-14 items.


### 2026-10-30 — task lcft-32-finite-field-units-trivial (third re-review, after merge of lcft-11; verdict approve)

**Scope.** Merge commit `fc9bba6` (local `main` @ `414f44a`, i.e. after
`lcft-11-extension-valuation`, into the branch). `origin/main` in the worktree is stale again
(`0583c5b`), so `origin/main...HEAD` wrongly shows lcft-11's `Foundations/Basic.lean`. The review
diffed against local `main`. `git diff main HEAD` is exactly the lcft-32 contribution: the proof of
`FiniteField.tateTrivial_units` and its three imports in `GroupCohomology/Galois.lean`, the
`thm:finite-field-units-trivial` `\leanok` and new sketch, the new node
`thm:cyclic-cohomology-complex`, the `thm:hilbert90` addition, the `rem:lean-conventions` rewording,
the soft-debt annotation, baseline 86, dashboard and task file. `Foundations/Basic.lean` has no
diff against `main`, so the merge dropped nothing from lcft-11.

**Checks.** The reviewer re-ran the gate on the merged tree: `LOCAL-CFT GATE PASS` (298 decls
swept, 98 reach `sorryAx`; anchoring and naming lint OK; 83 standard-linter notices, all
`declaration uses 'sorry'`). A scratch `#print axioms FiniteField.tateTrivial_units` (not
committed) gives `[propext, Classical.choice, Quot.sound]`. The statement is unchanged and still
faithful to its node (see the first entry). The cohomology is CFT_clean's `TateTrivial` over
`Rep.ofAlgebraAutOnUnits`, reached through `tateTrivial_of_groupCohomology_vanishing`. The proof uses
only Mathlib ingredients. Nothing is copied from kbuzzard/ClassFieldTheory, and there is no
Lubin–Tate construction.

**Dashboard at review:** regenerated, byte-identical to the committed copy; mirror re-synced to
`fc9bba6`. **Debt added:** none in this round (the merge adds no markers). **Debt removed:** none.
The two soft `change`s in `FiniteField.tateTrivial_units` stay annotated `removable:true`. There
was no fourth retest: the three earlier ones (Part III entries above) all hit the same
`ConcreteCategory.hom (ModuleCat.ofHom …)` carrier seam, and the merge did not change the code.
**Net delta:** strict 0 → 0, soft 4 → 4 (lcft-32 contributes 2, lcft-14 2). Frontier 87 → 86
relative to `main`.

**Lesson.** When the worktree's `origin/main` is stale, a diff against it pulls in already-merged
sibling work (here lcft-11's 236-line `Foundations/Basic.lean`). Before reviewing, check
`git log main` against `origin/main` and diff against the newer one.

### 2026-10-30 — task lcft-32-finite-field-units-trivial (fourth re-review, after merge of lcft-50; verdict approve)

**Scope.** Merge commit `43006c3` (local `main` @ `fa5823d`, after `lcft-50-units-invariants-iso`).
`origin/main` is stale again (`0583c5b`), so the review diffed against local `main`; `git diff main
HEAD` is the lcft-32 contribution (proof of `FiniteField.tateTrivial_units`, its three imports,
blueprint `\leanok`/sketch/`thm:cyclic-cohomology-complex`/`thm:hilbert90`, baseline 85 → 84,
annotations, task file) plus one merge-time edit to lcft-50's `IsGalois.mem_unitsInvariants_iff`:
the four-line `change …; apply …; ext; simpa` replaced by the reviewer-verified
`exact Additive.toMul.injective (Units.ext (hx h.1 h.2))`. Signature unchanged; that edit retires
the soft `change` the lcft-50 reviews left open. The merge also synced the mirror table and added
Part II text in this file (reviewer-owned); content checked and kept, mirror re-synced here.

**Checks.** Gate re-run: `LOCAL-CFT GATE PASS` (310 decls swept, 96 reach `sorryAx`; anchoring and
naming lint OK; 81 standard-linter notices, all `declaration uses 'sorry'`). Scratch `#print axioms`
on `FiniteField.tateTrivial_units` and `IsGalois.mem_unitsInvariants_iff`: `[propext,
Classical.choice, Quot.sound]`. Statement of `thm:finite-field-units-trivial` unchanged and faithful;
`thm:hilbert90`'s added cyclic form matches Mathlib's `exists_div_of_norm_eq_one` (`y / g y = x`);
`thm:cyclic-cohomology-complex` matches `groupCohomologyIsoEven/Odd` (`[NeZero i]`, even/odd).

**Soft-debt retest (fourth attempt, scratch copy, not committed) — SUCCEEDED.** Both `change`s in
`FiniteField.tateTrivial_units` are removable (terms in the mirror section and Part II). The
annotation is updated to a verified replacement (`cause` dropped; it was never a justified seam).
Not applied in review (Lean is outside reviewer write scope); soft debt does not block approval
(lcft-14 precedent). **Follow-up for the next contributor touching `GroupCohomology/Galois.lean`:**
apply the two `exact` terms; soft 4 → 2.

**Dashboard at review:** regenerated, byte-identical to the committed copy. **Debt added:** none.
**Debt removed:** 1 soft (`GroupCohomology.Galois::change::mem_unitsInvariants_iff`, via the merge).
**Net delta vs `main`:** strict 0 → 0, soft 3 → 4 (−1 lcft-50 site, +2 lcft-32 sites, both now
verified removable). Frontier 85 → 84 relative to `main`.

**Lesson.** A `change` that survives three `rw`/`simp` retests is not thereby load-bearing: the
fourth retest closed both goals with `exact` and a `.trans` chain. Before annotating a `change` as
carrying weight, try the term route.

### 2026-10-30 — task lcft-15-galois-units-map-comp (review; verdict request_changes)

**Scope.** Worker commit `58e7547`. It proves `groupCohomology.galoisUnitsMap_comp` with
`groupCohomology.map_comp` and `map_congr`, adds `omit [IsScalarTower K L L'] in` (an unused
section instance, so the statement gets strictly stronger), puts `\leanok` on
`def:galois-units-map` and `thm:galois-units-map-comp` and adds a `\leanok` proof environment,
and lowers the baseline. Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (281 decls swept,
128 reach `sorryAx`; every sorry anchored). Frontier: 98 → 97.

**Faithfulness.** The Lean statement `galoisUnitsMap K L M N n ≫ galoisUnitsMap L L' N N' n =
galoisUnitsMap K L' M N' n` is exactly the node's
`map_{N/L→N'/L'} ∘ map_{M/K→N/L} = map_{M/K→N'/L'}`. The extra towers (`M N N'`, `L N N'`,
`L L' N'`, `K L' N'`, `K M N'`) are what "compatibly" means in the node, and dropping
`K L L'` loses nothing. The proof is genuine: Mathlib functoriality, plus a check that
restriction is transitive after the injection `M ↪ N'`. Nothing smuggled.

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); mirror re-synced. **Debt added:** 2 soft
`change` in `Foundations.GaloisUnitsMap::galoisUnitsMap_comp`. The worker's note says "No new
tracked debt", which holds for strict debt only. The dashboard soft count went 0 → 2. **Debt
removed:** none. **Net delta:** strict 0 → 0, soft 0 → +2. `annotations.json`: one
`removable:true` entry carrying both replacements.

**Why request_changes.** Both `change`s are removable. The reviewer checked each replacement in a
scratch build (not committed; both variants compile, no `change`, no new warnings). Part II
"Soft debt" gives the exact terms. This is the second time the repo has met this pattern (lcft-01
had the same issue). The fix takes minutes, and the soft count should return to 0 before merge.

**Lesson.** `change` to expose a `MonoidHom.comp`/`MonoidHom.mk'` application is a `simp only
[MonoidHom.comp_apply, <hom def>, MonoidHom.mk'_apply, …]`. `dsimp only` does *not* fire
`mk'_apply` here, so do not stop at `dsimp`. Next time, when the dashboard's soft column moves,
say so in the task notes. "No new tracked debt" should name the strict/soft split.

### 2026-10-30 — task lcft-15-galois-units-map-comp, revision (review; verdict approve)

**Scope.** Worker revision commit `3b6ee2a` on top of `58e7547` (and the reviewer ledger commit
`297d07e`). It replaces both mid-proof `change`s in `groupCohomology.galoisUnitsMap_comp` with the
reviewer-verified terms, deletes the `annotations.json` entry, resyncs the dashboard and updates
the task notes (now naming the strict/soft split, as the previous lesson asked). The statement is
unchanged from the first round (`omit [IsScalarTower K L L'] in` only, strictly stronger). Gate
re-run by the reviewer: `LOCAL-CFT GATE PASS` (283 decls swept, 128 reach `sorryAx`; every sorry
anchored). `lake env lean` on the module: no warnings. Frontier: 98 → 97.

**Note on the diff base.** `origin/main` lags local `main` (it predates `lcft-01`), so
`origin/main...HEAD` shows the whole stacked scaffold. The contribution reviewed here is
`6aea136..HEAD`; the earlier commits were reviewed under their own tasks.

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); mirror re-synced. **Debt added:** none.
**Debt removed:** 2 soft `change` (`Foundations.GaloisUnitsMap::change::galoisUnitsMap_comp`).
**Net delta over the task:** strict 0 → 0, soft 0 → 0 (+2 in round 1, −2 in this revision).
`annotations.json`: empty, consistent with the ledger.

**Lesson.** A soft-debt round trip with an exact, scratch-verified replacement in the review
costs the worker one commit and no re-design. Next time, reviewers should keep giving the
replacement term verbatim (Part II), and workers should try `simp only [MonoidHom.comp_apply, <hom
def>, MonoidHom.mk'_apply]` before reaching for `change` on a composite hom application.

### 2026-10-30 — task lcft-15-galois-units-map-comp, post-merge re-review (verdict approve)

**Scope.** Merge commit `f532524` brings `main` at `5349243` (lcft-14 and its ledger commit) into
the approved lcft-15 branch. The orchestrator resolved conflicts in `TechDebt.md`,
`dashboard/SUMMARY.md` and `scripts/.sorry-baseline`. The contribution measured against local
`main` (`main...HEAD`) is unchanged from the approved revision: `GaloisUnitsMap.lean` (+`omit`,
proof of `galoisUnitsMap_comp`), two `\leanok`s and a `\leanok` proof environment, baseline
93 → 92, the task file, and the ledger. The merge touches no line of the lcft-15 Lean code.

**Checks.** The reviewer re-ran the gate on the merged tree: `LOCAL-CFT GATE PASS` (286 decls
swept, 116 reach `sorryAx`, every sorry anchored, 89 standard-linter notices, all
`declaration uses 'sorry'`). A scratch `#print axioms` on `galoisUnitsMap_comp` and
`galoisUnitsMap` shows only `propext`/`Classical.choice`/`Quot.sound`. `#check` confirms the
statement is the node's composite law. `[IsScalarTower M N N']` appears as an anonymous binder:
the type does not need it, but the proof does (`IsScalarTower.algebraMap_apply M N N'`). That is
the node's "compatibly over K" and is not a defect. Frontier on this branch: 93 → 92 (−1).

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); mirror re-synced. **Debt added:** none.
**Debt removed:** none. **Net delta:** strict 0 → 0, soft 2 → 2. Both soft `change`s are
lcft-14's, in `Foundations.Layers`, and annotated `removable:true`. `annotations.json` is
unchanged and consistent with the ledger.

**Merge note for the orchestrator.** Local `main` has moved on to `0583c5b` (lcft-33, which
also took the census 93 → 92). `git merge-tree main HEAD` reports content conflicts in
`TechDebt.md` and `dashboard/SUMMARY.md` only. There are no Lean conflicts, and the baselines
agree textually (both 92). After the merge, the census will be 91 (GaloisUnitsMap 1 → 0 from this
task, GroupCohomology.Galois 4 → 3 from lcft-33). The merger should therefore regenerate the
dashboard, run `python3 scripts/sorry_census.py --set-baseline` to lower the baseline to 91 so the
ratchet does not leave one sorry of slack, and keep both the lcft-33 and the lcft-15 log entries.

**Lesson.** Two tasks that each lower the census by one and are branched from the same base
write the same baseline value. Git merges the identical line cleanly, so the baseline ends up one
above the real census. The gate only checks `census ≤ baseline`, so it does not catch this. After
any merge of two ratcheting branches, re-run `--set-baseline`.

### 2026-10-30 — task lcft-15-galois-units-map-comp, second post-merge re-review (verdict approve)

**Scope.** Merge commit `87b56ea` brings `main` at `0583c5b` (lcft-33 and its ledger commit) into
the lcft-15 branch. It regenerates the dashboard and re-sets the baseline 92 → 91, which is what the
previous entry's merge note asked for. `origin/main...HEAD` is now exactly the lcft-15 contribution:
`GaloisUnitsMap.lean` (+`omit [IsScalarTower K L L'] in` and the proof of `galoisUnitsMap_comp`),
`\leanok` on `def:galois-units-map` and `thm:galois-units-map-comp` plus a `\leanok` proof
environment, the task file, the baseline and the ledger. The merge's only Lean change is lcft-33's
`GroupCohomology/Galois.lean`, which was reviewed under that task. The lcft-15 Lean code is
byte-identical to the approved revision `3b6ee2a`.

**Checks.** The reviewer re-ran the gate on `87b56ea`: `LOCAL-CFT GATE PASS` (287 decls swept, 115
reach `sorryAx`, every sorry anchored, 88 standard-linter notices, all `declaration uses 'sorry'`).
`sorry_census.py` reports 91, equal to the baseline, so the ratchet has no slack. The statement still
encodes the node's composite law exactly. The proof is Mathlib's `map_comp`/`map_congr` plus
transitivity of restriction checked after `M ↪ N'`. It uses no `change`, no `erw` and no
`set_option`, and its one mid-proof `simp only` is a closed lemma list.

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); the mirror table (91 / 14 files) is already in sync.
**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 2 → 2. Both soft
`change`s belong to lcft-14 (`Foundations.Layers`, annotated `removable:true`). `annotations.json`
is unchanged and consistent with the ledger.

**Merge note for the orchestrator.** Local `main` has moved on again, to `414f44a` (lcft-11,
frontier 87). `git merge-tree main HEAD` reports content conflicts in `TechDebt.md`,
`dashboard/SUMMARY.md` and `scripts/.sorry-baseline` only; there are no Lean conflicts. The
merged census will be 86 (87 on `main`, minus this task's 1). Resolve the baseline to 86 with
`python3 scripts/sorry_census.py --set-baseline`, not by picking either side (91 or 87). Then
regenerate the dashboard and keep every task's log entries.
**Done (merge of `main` at `414f44a`):** no Lean conflicts; dashboard regenerated, baseline set to
86 with `sorry_census.py --set-baseline` (census 86), mirror re-synced, all task log entries kept.

### 2026-10-30 — task lcft-15-galois-units-map-comp, third post-merge re-review (verdict approve)

**Scope.** Merge commit `366d278` brings local `main` at `414f44a` (lcft-11 and its ledger commit)
into the lcft-15 branch. `main` is an ancestor of `HEAD`, and `main...HEAD` is exactly the lcft-15
contribution: `GaloisUnitsMap.lean` (+`omit [IsScalarTower K L L'] in`, proof of
`galoisUnitsMap_comp`), `\leanok` on `def:galois-units-map` and `thm:galois-units-map-comp` plus a
`\leanok` proof environment, baseline 87 → 86, the task file and the ledger. The lcft-15 Lean code
is byte-identical to the approved revision `3b6ee2a`. Note: `origin/main` still points at
`0583c5b`, so `origin/main...HEAD` additionally shows lcft-11's `Foundations/Basic.lean` and its
blueprint/task edits; those were reviewed and approved under lcft-11 and are not part of this
contribution.

**Checks.** The reviewer re-ran the gate on `366d278`: `LOCAL-CFT GATE PASS` (298 decls swept, 98
reach `sorryAx`, every sorry anchored, 83 standard-linter notices, all `declaration uses 'sorry'`).
`sorry_census.py` reports 86 = baseline (no ratchet slack). A scratch `#print axioms` (outside the
repo) on `galoisUnitsMap_comp`, `galoisUnitsMap` and `galoisRestrictHom` shows only
`propext`/`Classical.choice`/`Quot.sound`; `#check` confirms the statement is still the node's
composite law `map_{N/L→N'/L'} ∘ map_{M/K→N/L} = map_{M/K→N'/L'}`.

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); mirror table already in sync (86 / 14 files).
**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 2 → 2 (both
lcft-14's `Foundations.Layers` `change`s, annotated `removable:true`). `annotations.json`
unchanged and consistent with the ledger. **Frontier:** 87 → 86 (−1) against `main`.

**Lesson.** When `origin/main` lags local `main`, review against `main...HEAD` (after checking
`git merge-base --is-ancestor main HEAD`); the `origin/main...HEAD` diff will otherwise attribute
already-merged tasks' code to this contribution.

### 2026-10-30 — task lcft-15-galois-units-map-comp, fourth post-merge re-review (verdict approve)

**Scope.** Merge commit `68f3fa8` brings local `main` at `fa5823d` (lcft-50 and its ledger
commits) into the lcft-15 branch. `git merge-base --is-ancestor main HEAD` holds, and
`main...HEAD` is exactly the lcft-15 contribution: `GaloisUnitsMap.lean` (+`omit [IsScalarTower K
L L'] in`, proof of `galoisUnitsMap_comp`), `\leanok` on `def:galois-units-map` and
`thm:galois-units-map-comp` plus a `\leanok` proof environment, baseline 85 → 84, the task file
and the ledger. The lcft-15 Lean code is byte-identical to the approved revision `3b6ee2a`; the
merge's only Lean change is lcft-50's `GroupCohomology/Galois.lean`, reviewed under lcft-50.
(`origin/main` still lags at `0583c5b`; see the previous entry's lesson.)

**Checks.** Gate re-run by the reviewer on `68f3fa8`: `LOCAL-CFT GATE PASS` (310 decls swept, 96
reach `sorryAx`, every sorry anchored, 81 standard-linter notices, all `declaration uses
'sorry'`). `sorry_census.py` reports 84 = baseline (no ratchet slack). Scratch `#print axioms`
(outside the repo) on `galoisUnitsMap_comp`, `galoisUnitsMap`, `galoisRestrictHom`: only
`propext`/`Classical.choice`/`Quot.sound`. `#check` confirms the node's composite law;
`lake env lean` on the module emits no warnings.

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md); mirror table in sync (84 / 14 files). **Debt
added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 3 → 3 (lcft-14's two
`Foundations.Layers` `change`s and lcft-50's `GroupCohomology.Galois::change::mem_unitsInvariants_iff`,
all annotated `removable:true`). `annotations.json` unchanged and consistent with the ledger.
**Frontier:** 85 → 84 (−1) against `main`.

### 2026-10-30 — task lcft-15-galois-units-map-comp, fifth post-merge re-review (verdict approve)

**Scope.** Merge commit `8db428b` brings local `main` at `7ee9c9e` (lcft-34 and its ledger
commits) into the lcft-15 branch. `git merge-base --is-ancestor main HEAD` holds, and
`git diff main...HEAD` is exactly the lcft-15 contribution: `GaloisUnitsMap.lean`, the two
`\leanok`s plus the `\leanok` proof environment, baseline 84 → 83, `SUMMARY.md`, the task file and
this file. `git diff 3b6ee2a HEAD -- …/GaloisUnitsMap.lean` is empty, so the Lean under review is
still the approved revision. (`origin/main` still lags at `0583c5b`. Review against local `main`.)

**Checks.** Gate re-run by the reviewer on `8db428b`: `LOCAL-CFT GATE PASS`. The sweep covers 316
decls, 95 of which reach `sorryAx`. Every sorry is anchored, and the 80 standard-linter notices are
all `declaration uses 'sorry'`. `sorry_census.py` reports 83 = baseline. Scratch `#print axioms`
(outside the repo) on `galoisUnitsMap_comp`, `galoisUnitsMap` and `galoisRestrictHom` shows only
`propext`/`Classical.choice`/`Quot.sound`, and `lake env lean` on the module emits no Lean
warnings. The statement still matches `thm:galois-units-map-comp`: `≫` is diagrammatic, so the
left side is `map_{N/L→N'/L'} ∘ map_{M/K→N/L}`. The only signature change is
`omit [IsScalarTower K L L']`, which drops an unused hypothesis and so strengthens the statement.

**Dashboard at review:** regenerated, byte-identical to the committed
[`dashboard/SUMMARY.md`](dashboard/SUMMARY.md). The mirror table is in sync (83 / 13 files).
**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 3 → 3. The three
soft items are inherited from `main` and all are annotated `removable:true`. `annotations.json` is
unchanged and consistent with the ledger. **Frontier:** 84 → 83 (−1) against `main@7ee9c9e`.

### 2026-10-30 — task lcft-20-integer-galois-action (review; verdict approve)

**Scope.** Worker commit `ec3823a`. The branch is stacked on lcft-11 (`bd13775`, approved
above), and lcft-11 is not yet on `origin/main` (`0583c5b`). So `git diff origin/main...HEAD`
shows lcft-11's diff as well. Only `ec3823a` was reviewed as this task. It touches
`Unramified/Basic.lean`, `content.tex`, the dashboard, the baseline and the task file. It
closes `LocalField.isInvariant_integer` and `LocalField.mem_stabilizer_maximalIdeal`. No
signature changed and no helper was added. `\leanok` is set on `thm:integer-isInvariant`
(statement and proof) and on `def:gal-residue-hom` (a definition node, no proof environment).

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 296 decls swept, 94 reach `sorryAx`
(99 before), every sorry anchored, 82 linter notices (the `sorry` echo). A direct
`#print axioms` on `isInvariant_integer`, `mem_stabilizer_maximalIdeal`, `galResidueHom` and
`integerMulSemiringAction` gives only `[propext, Classical.choice, Quot.sound]`. So both
`\leanok`s are earned: all `\lean{}` decls of both nodes are now sorry-free. Compiling
`Unramified/Basic.lean` directly gives no warnings except `declaration uses 'sorry'` on the 10
remaining decls. Frontier: 87 → 85 (`.sorry-baseline` 85, dashboard 85).

**Proofs.** Both follow the blueprint's route.
- `isInvariant_integer`. A fixed `x` lies in `⊥ = K` (`IsGalois.mem_bot_iff_fixed` and
  `IntermediateField.mem_bot`). Its preimage is integral by
  `Valuation.HasExtension.val_map_le_one_iff`. That is the blueprint's "`K ∩ 𝒪_L = 𝒪_K`".
- `mem_stabilizer_maximalIdeal`. `Ideal.pointwise_smul_def` turns `σ • 𝓂[L]` into a `map`.
  Then `IsLocalRing.map_maximalIdeal_of_surjective` applies, and surjectivity is witnessed by
  `σ⁻¹ • x`.

Neither proof assumes what it proves. There is no `simp`, `erw`, `change` or `set_option`.

**Dashboard at review:** regenerated, byte-identical to the committed copy; mirror re-synced.
**Debt added:** 0. **Debt removed:** 0. **Net delta:** strict 0 → 0, soft 2 → 2 (lcft-14's two
annotated `change`s in `Foundations.Layers`, untouched), frontier −2. `annotations.json` is
unchanged and consistent.

**Merge note.** This branch carries lcft-11. Merge lcft-11 first, or merge this branch as a
whole. In either order the frontier on `main` should land at 85.

### 2026-10-30 — task lcft-20-integer-galois-action (re-review after merge `25baa20`; verdict request_changes)

**Scope.** The worker merged local `main` (`fa5823d`: lcft-50 on top of lcft-11/14/33) into the
branch (`25baa20`). The pre-merge merge note above is now moot: lcft-11 is on `main`. Measured
against local `main` (`git diff main...HEAD`), the branch's code delta is still exactly `ec3823a`:
`Unramified/Basic.lean` (+16/−4), three `\leanok`s, dashboard, task file. Nothing new in Lean. The
merge resolution of this file's Part I mirror is correct.

**Gate.** Re-run by the reviewer on `25baa20`: `LOCAL-CFT GATE PASS`. 308 decls swept, 92 reach
`sorryAx`, every sorry anchored, 80 linter notices (the `sorry` echo). A direct `#print axioms` on
the five decls of `thm:integer-isInvariant` and `def:gal-residue-hom` still gives only
`[propext, Classical.choice, Quot.sound]` on the merged tree, so both `\leanok`s hold. Census on the
merged tree: **83** (`main` 85, so −2).

**Finding: ratchet left slack.** `scripts/.sorry-baseline` is still **85** (main's value), but the
merged census is **83**. The gate only checks `census ≤ baseline`, so it passes, but the ratchet is
2 loose: a later contribution could add two sorries and the gate would not notice. Every earlier
merge commit set the baseline to the merged count (`1347c05` → 90, `bd13775` → 87, `5ad54e4` → 85).
The fix is one line: `python3 scripts/sorry_census.py --set-baseline` (→ 83), then commit. The task
file's `Census 87 -> 85` note should also say the merged figure (`main` 85 → 83). Sent back as
`request_changes`. The reviewer may not edit the baseline file.

**Dashboard at review:** regenerated on `25baa20`, byte-identical to the committed copy; mirror
already in sync (83 / 15 files; strict 0; soft 3).
**Debt added:** 0. **Debt removed:** 0. **Net delta:** strict 0 → 0, soft 3 → 3 (lcft-14's two
`change`s in `Foundations.Layers` and lcft-50's one in `GroupCohomology.Galois`, all annotated
removable, untouched). Frontier on `main`: 85 → 83. `annotations.json` is unchanged and consistent.

**Lesson (process).** When you merge `main` into a proof branch, re-run
`sorry_census.py --set-baseline` *after* the merge. Both sides lowered the frontier independently,
so the merged count is below either parent's baseline, and conflict resolution that just "takes
main's" baseline leaves the ratchet slack.

**Lesson.** When a scaffolded `Algebra.IsInvariant` instance sits over a valuation-integer
subring, use the two lemmas above. `IsGalois.mem_bot_iff_fixed` plus
`Valuation.HasExtension.val_map_le_one_iff` closes it in six lines, with no new API. Next
time, for "Galois fixes the maximal ideal" on a local ring, don't build a valuation argument:
use `Ideal.pointwise_smul_def` + `IsLocalRing.map_maximalIdeal_of_surjective`.


### 2026-10-30 — task lcft-20-integer-galois-action (re-review of `5de9f8b`; verdict approve)

**Scope.** The worker's revision `5de9f8b` does exactly what the previous entry asked.
`scripts/.sorry-baseline` goes 85 → 83 (the merged census), and the task `notes:` records the merged
figure (`main` 85 → 83 after `fa5823d`). There is no Lean change since `ec3823a`. Against `main`'s
merge base `fa5823d`, the code delta is still only the two closed sorries in
`Unramified/Basic.lean`, plus three `\leanok`s.

**Gate.** Re-run by the reviewer on `5de9f8b`: `LOCAL-CFT GATE PASS`. 308 decls swept, 92 reach
`sorryAx`, every sorry anchored, 80 linter notices (the `sorry` echo). The census is 83 against a
baseline of 83, so the ratchet is tight. The dashboard regenerates byte-identically.

**Merge note.** `main` moved to `7ee9c9e` (lcft-34, `GroupCohomology.Filtration` −1, baseline 84)
during this review. A trial `git merge-tree main HEAD` gives **textual conflicts only** in
`TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`. The Lean and blueprint files
merge cleanly. To resolve:
- set the baseline with `sorry_census.py --set-baseline`, which should give **82** (84 − 2), not
  either parent's value;
- regenerate `SUMMARY.md` (82 sorries / 14 files);
- in this file, keep both sides' Part III entries, and re-sync the mirror from the regenerated
  dashboard.

**Debt added:** 0. **Debt removed:** 0. **Net delta:** strict 0 → 0, soft 3 → 3 (all annotated
removable, untouched). Frontier on `main`'s base: 85 → 83 (−2). `annotations.json` is unchanged and
consistent.

### 2026-10-30 — task lcft-20-integer-galois-action (re-review after merge `e97044c`; verdict approve)

**Scope.** The worker merged `main` at `7ee9c9e` (lcft-34) into the branch (`e97044c`), resolving
the three bookkeeping conflicts the previous entry predicted. Against the merge base `7ee9c9e`
(= `origin/main`), the code delta is still exactly `ec3823a`: the two closed sorries in
`Unramified/Basic.lean` (+16/−4) and the three `\leanok`s in `content.tex`. No Lean change.
The resolution follows the recipe: baseline **82** (84 − 2, from `sorry_census.py`, not either
parent's value), `SUMMARY.md` regenerated (82 / 14 files), both sides' Part III entries kept,
mirror re-synced.

**Gate.** Re-run by the reviewer on `e97044c`: `LOCAL-CFT GATE PASS`. 314 decls swept, 91 reach
`sorryAx`, every sorry anchored, 79 linter notices (the `sorry` echo). Census 82 = baseline 82, so
the ratchet is tight. `dashboard/generate.py` regenerates byte-identically; the mirror in Part I
already matches it (82 / 14; strict 0; soft 3).

**Merge note.** Local `main` moved again to `c07fa13` (lcft-15, `Foundations.GaloisUnitsMap`,
baseline 83, 13 files) during this review. `git merge-tree main HEAD` again gives **textual
conflicts only** in `TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`; Lean and
blueprint merge cleanly. Resolve the same way: `sorry_census.py --set-baseline` (expected **81** =
83 − 2), regenerate the dashboard, keep both sides' Part III entries, re-sync the mirror.

**Debt added:** 0. **Debt removed:** 0. **Net delta:** strict 0 → 0, soft 3 → 3 (all annotated
removable, untouched). Frontier on `7ee9c9e`: 84 → 82 (−2). `annotations.json` is unchanged and
consistent.

### 2026-10-30 — task lcft-20-integer-galois-action (re-review after merge `f870708`; verdict approve)

**Scope.** The worker merged local `main` at `c07fa13` (lcft-15, `Foundations.GaloisUnitsMap` −1)
into the branch (`f870708`). `origin/main` is stale at `7ee9c9e`, so `git diff origin/main...HEAD`
also shows lcft-15's `galoisUnitsMap_comp` proof; that was reviewed and approved under lcft-15 and
is not re-judged here. Against the true merge base `c07fa13` (`git diff main...HEAD`) the code delta
is still exactly `ec3823a`: the two closed sorries in `Unramified/Basic.lean` (+16/−4) and the
three `\leanok`s in `content.tex`. No signature changed. The resolution follows the recipe from
the previous entry: baseline **81** (83 − 2, via `sorry_census.py --set-baseline`), dashboard
regenerated (81 / 13 files), both sides' Part III entries kept, mirror re-synced.

**Gate.** Re-run by the reviewer on `f870708`: `LOCAL-CFT GATE PASS`. 316 decls swept, 90 reach
`sorryAx`, every sorry anchored, 78 linter notices (the `sorry` echo). Census 81 = baseline 81, so
the ratchet is tight. `dashboard/generate.py` regenerates byte-identically, and the Part I mirror
matches it (81 / 13; strict 0; soft 3).

**Statements / proofs (re-checked on the merged tree).** `isInvariant_integer` is still
`Algebra.IsInvariant 𝒪[K] 𝒪[L] Gal(L/K)` under `[IsGalois K L]`, which is exactly
`thm:integer-isInvariant`. `mem_stabilizer_maximalIdeal` is still `σ ∈ MulAction.stabilizer
Gal(L/K) 𝓂[L]` for every `σ`, which is exactly the stabiliser claim of `def:gal-residue-hom`. Both
proofs are the short honest ones recorded above. All `\lean{}` decls of both nodes are sorry-free,
so the `\leanok`s are earned.

**Debt added:** 0. **Debt removed:** 0. **Net delta:** strict 0 → 0, soft 3 → 3 (lcft-14's two
`change`s in `Foundations.Layers` and lcft-50's one in `GroupCohomology.Galois`, all annotated
removable, untouched). Frontier on `c07fa13`: 83 → 81 (−2). `annotations.json` is unchanged and
consistent.

### 2026-10-30 — task lcft-20-integer-galois-action (re-review after merge `e75d673`; verdict approve)

**Scope.** The worker merged `main` at `872c9e9` (lcft-13, `Foundations.Layers` −3) into the branch
(`e75d673`). `origin/main` = `872c9e9` = the merge base, so `git diff origin/main...HEAD` is exact.
The code delta is still only `ec3823a`: the two closed sorries in `Unramified/Basic.lean` (+16/−4)
and the three `\leanok`s in `content.tex`. No signature changed, no helper added. The resolution
follows the recipe: baseline **78** (80 − 2, via `sorry_census.py --set-baseline`), dashboard
regenerated (78 / 13 files), both sides' Part III entries kept, mirror re-synced.

**Gate.** Re-run by the reviewer on `e75d673`: `LOCAL-CFT GATE PASS`. 324 decls swept, 87 reach
`sorryAx`, every sorry anchored, 75 linter notices (the `sorry` echo). Census 78 = baseline 78, so
the ratchet is tight. `dashboard/generate.py` regenerates byte-identically. The Part I mirror
matches it (78 / 13; strict 0; soft 4, i.e. lcft-13's `convert` in `isDiscrete_unitsRep` joins
the three earlier `change`s; all four annotated removable).

**Statements / proofs (re-checked on the merged tree).** Unchanged from the entries above.
`isInvariant_integer : Algebra.IsInvariant 𝒪[K] 𝒪[L] Gal(L/K)` under `[IsGalois K L]` is exactly
`thm:integer-isInvariant`. `mem_stabilizer_maximalIdeal` (every `σ` stabilises `𝓂[L]`) is exactly
the stabiliser claim of `def:gal-residue-hom`. Both proofs are short and honest. They use no
`simp`, `erw`, `change` or `set_option`, and neither assumes its conclusion.

**Merge note.** Local `main` has moved again, to `eb04a75` (lcft-10, baseline 76). `git merge-tree
main HEAD` gives **textual conflicts only** in `TechDebt.md`, `dashboard/SUMMARY.md` and
`scripts/.sorry-baseline`; Lean and blueprint merge cleanly. Resolve the same way:
`sorry_census.py --set-baseline` (expected **74** = 76 − 2), regenerate the dashboard, keep both
sides' Part III entries, re-sync the mirror.

**Debt added:** 0. **Debt removed:** 0. **Net delta:** strict 0 → 0, soft 4 → 4 (all inherited
from `main`, annotated removable, untouched). Frontier on `872c9e9`: 80 → 78 (−2).
`annotations.json` is unchanged and consistent.

### 2026-10-30 — task lcft-13-units-rep, re-review after the merge of `origin/main` = `0583c5b` (verdict approve)

**Scope.** The only new commit since the previous approve (`d30222b`) is merge `425efc5`. It brings
in `origin/main` (`lcft-33`, `Galois.lean` only) and resolves the bookkeeping conflicts as the
previous entry said to: baseline **89** (recomputed; `sorry_census.py` gives 89), dashboard
regenerated, both log entries kept. The three-dot diff against `origin/main` (merge base
`0583c5b`) is still exactly the lcft-13 work: three `Layers.lean` proofs, the `hU` drop, three
`\leanok`s, the `thm:units-invariants` text, and one `convert` annotation. The reviewer re-ran the
gate: `LOCAL-CFT GATE PASS` (293 decls swept, 113 reach `sorryAx`; every sorry anchored; no
umbrella namespace). **Frontier: 92 → 89** (lcft-13 delta −3, unchanged).

**Checks re-done.** Statements re-read against `def:units-rep`, `thm:units-rep-discrete` and
`thm:units-invariants`: faithful. The data is the explicit inclusion hom (`AddEquiv.ofBijective`),
not a `Classical.choice` iso. Stack: CFT_clean's `ContinuousCohomology.IsDiscrete`/`classInv`.
The proofs are genuine, using Mathlib `stabilizer_isOpen_of_isIntegral`,
`InfiniteGalois.mem_range_algebraMap_iff_fixed` and `mem_fixedField_iff`. Nothing is copied.
`unitsRepInvariantsEquivFixedField` still has no callers (`Reciprocity.lean` uses only
`unitsRepInvariantsEquiv`). `python3 dashboard/generate.py` leaves the tree clean, so the mirror
is unchanged apart from the sync line.

**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 3 → 3
(lcft-14's two `change`s plus this task's `convert`, all removable and annotated).

**Lesson.** None beyond the previous entry's: merges that touch only bookkeeping still get a
full gate re-run on the merged tree, and the baseline is recomputed, not picked.

**Merge of `main` = `414f44a` (lcft-11).** Only bookkeeping conflicted (`TechDebt.md`,
`dashboard/SUMMARY.md`, `scripts/.sorry-baseline`); the Lean files merged cleanly. Combined
frontier **84** (87 on `main` − 3 lcft-13), recomputed with `sorry_census.py --set-baseline`;
dashboard regenerated; all log entries kept. Soft total 3 (lcft-14's two `change`s + this task's
`convert`).


### 2026-10-30 — task lcft-13-units-rep, re-review after the merge of `main` = `414f44a` (verdict approve)

**Scope.** New since the previous approve: merge `80dcfaa` (local `main` = `414f44a`, lcft-11) and
the ledger commit `55480e6`. `git diff main...HEAD` (merge base `414f44a`) is still exactly the
lcft-13 work: the three `Layers.lean` proofs, the `hU` binder drop, three `\leanok`s
(`def:units-rep`, `thm:units-rep-discrete`, `thm:units-invariants` + proof), the node text, one
`convert` annotation, the task file. (`git diff origin/main...HEAD` still shows lcft-11's
`Foundations/Basic.lean` work because the GitHub remote lags local `main`; that is not this task's
diff.) The gate was re-run by the reviewer: `LOCAL-CFT GATE PASS` (304 decls swept, 96 reach
`sorryAx`; every sorry anchored; no umbrella namespace; 81 linter notices, all the `sorry` echo).
A scratch `#print axioms` on `unitsRep`, `isDiscrete_unitsRep`, `unitsRepInvariantsEquiv` and
`unitsRepInvariantsEquivFixedField` gives only `[propext, Classical.choice, Quot.sound]`, so the
`\leanok`s stand. **Frontier: 87 (on `414f44a`) → 84** (lcft-13 delta −3, unchanged).

**Checks re-done.** Statements re-read against the three nodes: faithful, with the explicit
inclusion hom as data. Stack is CFT_clean's `ContinuousCohomology.IsDiscrete`/`classInv`. Proofs
use Mathlib `stabilizer_isOpen_of_isIntegral`, `InfiniteGalois.mem_range_algebraMap_iff_fixed` and
`mem_fixedField_iff`; nothing is assumed, nothing copied. `python3 dashboard/generate.py` leaves
the tree clean.

**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 3 → 3 on the branch
(lcft-14's two `change`s plus this task's `convert`; all removable, all annotated).

**Merge note (next one).** Local `main` is now `fa5823d` (`lcft-50-units-invariants-iso`:
`GroupCohomology/Galois.lean`, baseline 85, one more soft item in `Galois.lean`). `git merge-tree`
shows the Lean and blueprint files auto-merging; `lcft-50` does not reference
`unitsRepInvariantsEquivFixedField` (so the `hU` drop cannot break it). Conflicts are again only
`TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`. To resolve: recompute the
baseline with `sorry_census.py --set-baseline` on the merged tree (expected **82** = 85 − 3),
regenerate the dashboard (expected strict 0, soft 4 across 2 files: lcft-14's two `change`s,
lcft-13's `convert`, lcft-50's item), keep every log entry from both sides, take the union of
`annotations.json`, and re-sync the mirror table.

**Merge done (lcft-13 × `fa5823d`).** Resolved as planned above: baseline **82** via
`sorry_census.py --set-baseline`, dashboard regenerated (strict 0; soft 4 across 2 files:
Foundations.Layers 3, GroupCohomology.Galois 1), both sides' log entries kept, mirror re-synced.
`lake build LocalClassFieldTheory` succeeds and `scripts/local-cft-gate.sh` gives
`LOCAL-CFT GATE PASS` (79 linter notices, all the `sorry` echo). Note: the gate's
"dashboard is stale" check fails while the merge is still unstaged; `git add` first, then re-run.

### 2026-10-30 — task lcft-13-units-rep, re-review after the merge of `main` = `fa5823d` (verdict approve)

**Scope.** New since the previous approve: merge `df154cd` (local `main` = `fa5823d`, lcft-50)
and the ledger commit `e27ca7e`. `git diff fa5823d...HEAD` is still exactly the lcft-13 work: the
three `Layers.lean` proofs, the `hU` binder drop, three `\leanok`s (`def:units-rep`,
`thm:units-rep-discrete`, `thm:units-invariants` + proof), the node text, the one `convert`
annotation, and the task file. The merge brought in lcft-50's `GroupCohomology/Galois.lean`
unchanged: `git diff fa5823d HEAD -- LocalClassFieldTheory/GroupCohomology` is empty. The reviewer
re-ran the gate and got `LOCAL-CFT GATE PASS` (316 decls swept, 94 reach `sorryAx`; census 82 ≤
baseline 82; dashboard fresh; every sorry anchored; no umbrella namespace; 79 linter notices, all
the `sorry` echo). A scratch `#print axioms` on `unitsRep`, `isDiscrete_unitsRep`,
`unitsRepInvariantsEquiv` and `unitsRepInvariantsEquivFixedField` gives only
`[propext, Classical.choice, Quot.sound]`, so the `\leanok`s stand. **Frontier: 85 (on `fa5823d`)
→ 82** (the lcft-13 delta is still −3).

**Checks re-done.** The statements still match their nodes. The `hU` drop is a generalisation
that the blueprint text now states ("every subgroup U"), and nothing calls the decl. The stack is
still CFT_clean's `ContinuousCohomology.IsDiscrete`/`classInv`. The proofs still use only the
Mathlib lemmas `stabilizer_isOpen_of_isIntegral` (`FieldTheory/KrullTopology`),
`InfiniteGalois.mem_range_algebraMap_iff_fixed` (`FieldTheory/Galois/Infinite`) and
`mem_fixedField_iff`. Nothing is assumed and nothing is copied. `python3 dashboard/generate.py`
leaves the tree clean, and the mirror table above matches `dashboard/SUMMARY.md`.

**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 4 → 4 on the
merged branch: Layers 3 (lcft-14's two `change`s, lcft-13's `convert`) and Galois 1 (lcft-50).
All four are removable and annotated.

**Merge note (next one).** During this review local `main` moved to `7ee9c9e`
(`lcft-34-complete-filtration`: `GroupCohomology/Filtration.lean`, baseline 84).
`git merge-tree` shows Lean and blueprint files auto-merging (Filtration vs. Layers are disjoint).
The only conflicts are again `TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`.
To resolve:
- recompute the baseline on the merged tree with `sorry_census.py --set-baseline` (expected
  **81** = 84 − 3);
- regenerate the dashboard;
- keep both sides' log entries;
- re-sync the mirror table.

**Merge done (lcft-13 × `7ee9c9e`).** Resolved as planned above: baseline **81** via
`sorry_census.py --set-baseline` (84 on `main` − 3), dashboard regenerated (81 sorries / 14 files;
strict 0; soft 4 across 2 files: Foundations.Layers 3, GroupCohomology.Galois 1), both sides' log
entries kept, mirror re-synced. Lean and blueprint files auto-merged; `annotations.json` needed no
change.

### 2026-10-30 — task lcft-13-units-rep, re-review after the merge of `main` = `7ee9c9e` (verdict approve)

**Scope.** New since the previous approve: the ledger commit `cd486c5` and the merge `8c95b25`
(local `main` = `7ee9c9e`, lcft-34). `git diff main...HEAD` (merge base `7ee9c9e`) is still
exactly the lcft-13 work: the three `Layers.lean` proofs, the `hU` binder drop, three `\leanok`s
(`def:units-rep`, `thm:units-rep-discrete`, `thm:units-invariants` + proof), the node text, the one
`convert` annotation, the baseline and the task file. `origin/main` (`0583c5b`) still lags local
`main`, so `git diff origin/main...HEAD` also shows lcft-11/-34/-50 work; that is not this task's
diff. The reviewer re-ran the gate: `LOCAL-CFT GATE PASS` (322 decls swept, 93 reach `sorryAx`;
census 81 ≤ baseline 81; dashboard fresh; every sorry anchored; no umbrella namespace; 78 linter
notices, all the `sorry` echo). A scratch `#print axioms` on `unitsRep`, `isDiscrete_unitsRep`,
`unitsRepInvariantsEquiv` and `unitsRepInvariantsEquivFixedField` gives only
`[propext, Classical.choice, Quot.sound]`, so the `\leanok`s stand. **Frontier: 84 (on `7ee9c9e`)
→ 81** (the lcft-13 delta is still −3).

**Checks re-done.** Statements still match the nodes; the data is the explicit inclusion hom
under `AddEquiv.ofBijective`. Nothing on the merged tree calls `unitsRepInvariantsEquivFixedField`,
so the `hU` drop is a safe generalisation, and the node text says "every subgroup U". Stack:
CFT_clean's `ContinuousCohomology.IsDiscrete`/`classInv`. Proofs use only Mathlib's
`stabilizer_isOpen_of_isIntegral`, `InfiniteGalois.mem_range_algebraMap_iff_fixed` and
`mem_fixedField_iff`. Nothing is assumed and nothing is copied. Running `python3 dashboard/generate.py`
leaves the tree clean, and the mirror table matches `dashboard/SUMMARY.md`.

**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 4 → 4 on the
merged branch: Layers 3 (lcft-14's two `change`s, lcft-13's `convert`) and Galois 1 (lcft-50).
All four are removable and annotated. lcft-13's own contribution over the task: soft +1 (`convert`),
strict 0.

**Lesson.** None new. Same as the previous merges: re-run the gate on the merged tree, recompute
the baseline, and confirm the three-dot diff against local `main` (not the stale `origin/main`).

**Merge done (lcft-13 × `c07fa13`, lcft-15).** Only bookkeeping conflicted (`TechDebt.md`,
`dashboard/SUMMARY.md`, `scripts/.sorry-baseline`); Lean and blueprint files auto-merged. Baseline
**80** via `sorry_census.py --set-baseline` (83 on `main` − 3 lcft-13), dashboard regenerated
(80 sorries / 13 files; strict 0; soft 4 across 2 files), both sides' log entries kept, mirror
re-synced.

### 2026-10-30 — task lcft-13-units-rep, re-review after the merge of `main` = `c07fa13` (verdict approve)

**Scope.** New since the previous approve: the ledger commit `aba2421` and the merge `e6faafd`
(local `main` = `c07fa13`, lcft-15). `git diff main HEAD` (two-dot, so the merged tree against the
tip of `main`) touches only `Foundations/Layers.lean`, `content.tex`, the dashboard, the baseline,
`annotations.json`, the task file and this ledger. That is exactly the lcft-13 work: the three
`Layers.lean` proofs, the `hU` drop, three `\leanok`s, the node text and one `convert` annotation.
lcft-15's `GaloisUnitsMap.lean` came in unchanged: `git diff main HEAD -- …/GaloisUnitsMap.lean`
is empty. The `origin/main` remote still lags at `7ee9c9e`, so `git diff origin/main...HEAD`
shows lcft-15's `galoisUnitsMap_comp` proof too; that is not this task's diff. The reviewer re-ran
the gate: `LOCAL-CFT GATE PASS` (324 decls swept, 92 reach `sorryAx`; census 80 ≤ baseline 80;
dashboard fresh; every sorry anchored; no umbrella namespace; 77 linter notices, all the `sorry`
echo). A scratch `#print axioms` on `unitsRep`, `isDiscrete_unitsRep`, `unitsRepInvariantsEquiv`
and `unitsRepInvariantsEquivFixedField` gives only `[propext, Classical.choice, Quot.sound]`, so the
`\leanok`s stand. **Frontier: 83 (on `c07fa13`) → 80** (the lcft-13 delta is still −3).

**Checks re-done.** The statements still match `def:units-rep`, `thm:units-rep-discrete` and
`thm:units-invariants`. The data is the explicit inclusion hom under `AddEquiv.ofBijective`. The
only caller is `Reciprocity.lean`, which uses `unitsRepInvariantsEquiv` and not the `U`-version, so
the `hU` drop is still safe. The stack is CFT_clean's `ContinuousCohomology.IsDiscrete`/`classInv`.
The proofs are genuine and use only Mathlib's `stabilizer_isOpen_of_isIntegral`,
`InfiniteGalois.mem_range_algebraMap_iff_fixed` and `mem_fixedField_iff`. Nothing is copied.
`python3 dashboard/generate.py` leaves the tree clean, and the mirror table matches
`dashboard/SUMMARY.md`: 80 sorries in 13 files, strict 0, soft 4.

**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0 and soft 4 → 4 on the
merged branch. Soft is Layers 3 (lcft-14's two `change`s and lcft-13's `convert`) plus Galois 1
(lcft-50). lcft-15 added none, because its two `change`s were retired before it merged. All four
are removable and annotated. lcft-13's own contribution: soft +1 (`convert`), strict 0.

**Lesson.** None new. Since `origin/main` keeps lagging local `main`, check the task's footprint
with the two-dot `git diff main HEAD`, not the three-dot diff against the remote.

### 2026-10-30 — task lcft-34-complete-filtration (review; verdict approve)

**Scope.** Worker commit `74f909b`, branched from local `main` at `6aea136`. `origin/main` is stale
(`4b98c58`), so the review diffed `6aea136..HEAD`. Changes:
- `GroupCohomology/Filtration.lean`: proves `groupCohomology.isZero_of_isComplete_filtration` and
  adds four sorry-free helpers, `d_comp_linearMap`, `d_mem_of_forall_mem`,
  `isZero_groupCohomology_succ_iff` and `exists_sub_d_mem_of_isZero_subquotient`, all in the
  node's `\lean{}`.
- `\leanok` on `thm:complete-filtration` (statement and proof), plus baseline, dashboard and task
  notes.

**No signature changed.** The pinned statement was compared with its `lcft-01` text and is
identical. Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (287 decls swept, 128 reach
`sorryAx`; no new linter notices in `Filtration`). Frontier on the branch: **98 → 97**.

**Checks.**
- *Axioms.* The reviewer ran `#print axioms` in a scratch file (not committed) on all five new or
  changed decls. Each depends only on `propext`/`Classical.choice`/`Quot.sound`, so the `\leanok`
  is earned.
- *Faithfulness.* The node's condition "`M → lim M/Mⁱ` bijective" is encoded as separated
  (`hsep`) plus filtration-Cauchy-convergent (`hcomplete`). The two are equivalent: a compatible
  system lifts to a Cauchy sequence. `F 0 = ⊤`, `Antitone F`, `n ≥ 1` and the graded vanishing
  through `subquotientRep` all match the node.
- *Genuineness.* The proof follows the blueprint (Serre XII §3): the one-step lift goes through
  `Fᵢ/Fᵢ₊₁`, the partial sums are Cauchy, the limit is taken pointwise, and `f - d c` lies in
  every `Fⱼ`, so it is 0 by separatedness. No helper assumes the conclusion, and no Mathlib lemma
  is stronger than what it is used for.

**Debt.** The dashboard was regenerated and is identical to the committed copy. **Debt added:**
none (strict 0, soft 0; no `set_option`, `erw`, `change` or seam in the new code).
**Debt removed:** none. **Net delta:** strict 0 → 0, soft 0 → 0. Frontier −1.
`annotations.json` is set to `main`'s current content (`lcft-14`'s two soft `change` entries) so
the ledger rides the merge without a conflict. Those keys are inert on this branch: the reviewer
regenerated the dashboard with them and it was byte-identical.

**Quality notes (info, not blocking; for a follow-up touching `Filtration.lean`).**
1. *Unused `[Finite G]`* on `isZero_of_isComplete_filtration`. Mathlib's `#lint`
   `unusedArguments` would flag it. The worker was right to keep it, since the protocol forbids
   editing a pinned signature. Dropping it generalises the theorem and breaks no caller. It needs a
   statement-change decision and should be done together with the blueprint node's "finite group"
   wording.
2. *Namespacing.* The two `d`-lemmas are about the root `inhomogeneousCochains.d`. Mathlib's own
   `d`-lemmas live under `groupCohomology.inhomogeneousCochains.*` (`d_def`, `d_comp_d`), so the
   upstream names would be `groupCohomology.inhomogeneousCochains.d_comp_linearMap` /
   `.d_apply_mem`.
3. Two micro-cleanups, both checked by the reviewer in a scratch copy, where both elaborate:
   - `isZero_groupCohomology_succ_iff` has two identical `constructor` branches, which collapse to
     `constructor <;> intro h x hx <;> obtain ⟨c, hc⟩ := h x (by simpa using hx) <;> exact ⟨c, by simpa using hc⟩`.
   - `set N := …` replaces nothing, so it can be `let N := …`.

**Merge note.** Because the branch predates `lcft-14`, `scripts/.sorry-baseline` (93 vs 97) and
`dashboard/SUMMARY.md` will conflict textually with `main`. The correct merged values are
baseline **92** and the regenerated dashboard. The mirror table above already shows the merged
state.

**Lesson.** The analytic heart of node 2 needed no topology on `M` at all, only a filtration
"Cauchy ⇒ converges" predicate. With the cocycle-level `isZero_…_succ_iff` it became a
150-line exercise. Part II "Group cohomology by hand" records the reusable pieces for `lcft-35`
and `lcft-36`.

### 2026-10-30 — task lcft-34-complete-filtration, re-review after the `main` merge (verdict approve)

**Scope.** The merge commit `ac7309b` (Edison) merges `main` at `5349243` (post-`lcft-14`) into the
branch. It sets the baseline to 92 and regenerates the dashboard. `git diff 88c9e5d ac7309b` touches
exactly the files `lcft-14` changed on `main` (`Layers.lean`, its task file, the `content.tex`
node-0 hunks, baseline, `SUMMARY.md`, `TechDebt.md`). It adds no new Lean code of its own.
`Filtration.lean` is byte-identical to the approved `74f909b`. The earlier review's
faithfulness, genuineness and axiom findings therefore still hold. The merged pinned statement of
`isZero_of_isComplete_filtration` was checked again against `thm:complete-filtration` and still
matches (separated + Cauchy-complete ⇔ `M ≅ lim M/Mⁱ`; `F 0 = ⊤`, antitone, `n ≥ 1`, graded
vanishing via `subquotientRep`). It uses Mathlib's `groupCohomology` of a `Rep`, which is the
right layer for this generic finite-group lemma: it is not a profinite layer statement, so the
`layerCoh*` stack does not apply.

**Gate.** Re-run by the reviewer on `ac7309b`: `LOCAL-CFT GATE PASS`. Census 92 ≤ baseline 92,
the dashboard is fresh, the axiom sweep covers 290 decls (116 reach `sorryAx`), anchoring and
naming are OK, and there are 89 standard-linter notices, the same as on `main`. Regenerating the
dashboard leaves no diff.

**Debt.** Added: none. Removed: none. **Net delta: strict 0 → 0, soft 2 → 2.** The two soft items
are `lcft-14`'s `change` items in `Layers`, inherited from `main` and annotated `removable:true`.
Frontier (merged branch vs `main@5349243`): **93 → 92** (−1, `Filtration`). The mirror table
above is current for this commit.

**Merge note (new).** `main` has moved on again to `0583c5b`, which adds `lcft-33`
(`GroupCohomology.Galois` 4 → 3, baseline 92). Both sides now carry baseline **92**, so
`scripts/.sorry-baseline` auto-merges *silently* to 92. The true merged census is **91**, though.
The merge must run `python3 scripts/sorry_census.py --set-baseline` to tighten the ratchet;
otherwise it leaves one sorry of slack. `dashboard/SUMMARY.md` and `TechDebt.md` conflict
textually (`git merge-tree`). Resolve `SUMMARY.md` by regenerating it. For `TechDebt.md`, keep
both Part III log entries and both sets of Part II field notes, then re-sync the mirror table
from the regenerated dashboard: 91 sorries / 13 files, with `Filtration` gone and `Galois` at 3.
`annotations.json` is identical on both sides.

**Info carried over (non-blocking).** The task file's `notes:` still says "Census 98 → 97". That
was true on the pre-merge branch; the merged delta is 93 → 92. The quality notes 1–3 of the
previous entry stay open: the unused `[Finite G]`, `groupCohomology.inhomogeneousCochains.*`
namespacing for the two `d`-lemmas, and the duplicated `constructor` branches / `set`→`let`.

### 2026-10-30 — task lcft-34-complete-filtration, re-review after the second `main` merge (verdict approve)

**Scope.** Merge commit `af2fd08` (Edison) merges `main` at `0583c5b` (post-`lcft-33`) into the
branch. `git diff 0066bd1 af2fd08` touches exactly the files `lcft-33` changed on `main`
(`GroupCohomology/Galois.lean`, its task file, the node hunks in `content.tex`, baseline,
`SUMMARY.md`, `TechDebt.md`). `Filtration.lean` is byte-identical to the approved `74f909b`
(`git diff 74f909b HEAD -- …/Filtration.lean` is empty). The baseline was tightened to **91** with
`--set-baseline`, as the previous merge note required, so no slack is left.

**Gate.** Re-run by the reviewer on `af2fd08`: `LOCAL-CFT GATE PASS`. Census 91 ≤ baseline 91,
the dashboard is fresh and agrees, the axiom sweep covers 291 decls (115 reach `sorryAx`), and
anchoring and naming are OK. A scratch `#print axioms` (not committed) on the five Filtration decls
gives only `propext`/`Classical.choice`/`Quot.sound` for each. Regenerating the dashboard leaves no
diff. `annotations.json` is identical to `origin/main`.

**Faithfulness, re-checked.** The pinned `isZero_of_isComplete_filtration` still matches
`thm:complete-filtration`. Separated plus filtration-Cauchy-convergent is equivalent to
`M ≅ lim M/Mⁱ`. `F 0 = ⊤`, `Antitone F`, `0 < n` and graded vanishing through `subquotientRep`
match the node. Mathlib `groupCohomology` of a `Rep` is the right layer for this finite-group
lemma; it is not a profinite-layer statement.

**Debt.** Added: none. Removed: none. **Net delta: strict 0 → 0, soft 2 → 2.** The two soft items
are still `lcft-14`'s `change`s in `Foundations.Layers`. Frontier (merged branch vs
`main@0583c5b`): **92 → 91** (−1, `Filtration`). The mirror table above is current for this commit.
Correction to the previous entry's merge note: the merged tree has **14** files with sorries, not 13,
as the mirror table and the dashboard show.

**Still open (non-blocking, for whoever next touches `Filtration.lean`).** Quality notes 1–3 of
the first lcft-34 entry: the unused `[Finite G]` (this needs a statement decision), the
`groupCohomology.inhomogeneousCochains.*` namespacing for the two `d`-lemmas, and the duplicated
`constructor` branches / `set`→`let`. The task file's `notes:` still quotes the pre-merge census
("98 → 97").

### 2026-10-30 — task lcft-34-complete-filtration, re-review after the third `main` merge (verdict approve)

**Scope.** Merge commit `b7f7f9a` (Edison) merges `main` at `414f44a` (post-`lcft-11`) into the
branch. `origin/main` is stale (`0583c5b`), so `git diff origin/main...HEAD` also shows `lcft-11`'s
`Foundations/Basic.lean` hunks. Those are already on local `main` and were reviewed there.
Against local `main` (`git diff main...HEAD`), the branch touches only `Filtration.lean`, the
`thm:complete-filtration` node, its task file, baseline, `SUMMARY.md` and this file.
`Filtration.lean` is byte-identical to the approved `74f909b`. `Foundations/` and
`dashboard/annotations.json` are byte-identical to `main`. The baseline was tightened to **86**
(the merged census; `main` is at 87), so no slack is left.

**Gate.** Re-run by the reviewer on `b7f7f9a`: `LOCAL-CFT GATE PASS`. Census 86 ≤ baseline 86,
the dashboard is fresh, the axiom sweep covers 302 decls (98 reach `sorryAx`; none of them is
in `Filtration`), and anchoring and naming are OK. There are 83 standard-linter notices, all
`declaration uses 'sorry'`; `Filtration` emits no warnings. Regenerating the dashboard leaves
no diff.

**Faithfulness and stack, re-checked.** The pinned `isZero_of_isComplete_filtration` is still
unchanged and still matches `thm:complete-filtration`. Separated plus filtration-Cauchy-convergent
is equivalent to `M ≅ lim M/Mⁱ`. `F 0 = ⊤`, `Antitone F`, `0 < n` and graded vanishing through
`subquotientRep` match the node. Mathlib `groupCohomology` of a `Rep` is the right layer for this
generic finite-group lemma; it is not a profinite-layer statement. Nothing was copied from
kbuzzard/ClassFieldTheory and there is no Lubin–Tate content.

**Debt.** Added: none. Removed: none. **Net delta: strict 0 → 0, soft 2 → 2.** The two soft items
are still `lcft-14`'s removable `change`s in `Foundations.Layers`. Frontier (merged branch vs
`main@414f44a`): **87 → 86** (−1, `Filtration`). The mirror table above is current for `b7f7f9a`.

**Still open (non-blocking, for whoever next touches `Filtration.lean`).** These are quality
notes 1–3 of the first lcft-34 entry:
- the unused `[Finite G]`, which needs a statement decision;
- `groupCohomology.inhomogeneousCochains.*` namespacing for the two `d`-lemmas;
- the duplicated `constructor` branches, and `set`→`let`.

The task file's `notes:` still quotes the pre-merge census ("98 → 97"); the true merged delta is
87 → 86.

### 2026-10-30 — task lcft-34-complete-filtration, re-review after the fourth `main` merge (verdict approve)

**Scope.** Merge commit `b6ba42b` (Edison) merges `main` at `fa5823d` (post-`lcft-50`) into the
branch. `origin/main` is stale again (`0583c5b`), so `git diff origin/main...HEAD` also shows the
`lcft-11` and `lcft-50` hunks (`Foundations/Basic.lean`, `GroupCohomology/Galois.lean`). Those are
already on local `main` and were reviewed there. Against local `main` (`git diff main...HEAD`;
merge-base `fa5823d`) the branch touches only `Filtration.lean`, the `thm:complete-filtration`
node, its task file, the baseline, `SUMMARY.md` and this file. `git diff 74f909b HEAD --
…/Filtration.lean` is empty, so the Lean under review is still the approved worker commit.
`Foundations/`, `GroupCohomology/Galois.lean` and `dashboard/annotations.json` are byte-identical
to `main`. The merge kept every Part III entry from both sides (the four `lcft-50` entries and the
three earlier `lcft-34` entries). The baseline was tightened to **84** (the merged census; `main`
is at 85), so no slack is left.

**Gate.** Re-run by the reviewer on `b6ba42b`: `LOCAL-CFT GATE PASS`. Census 84 ≤ baseline 84,
the dashboard is fresh and agrees (84), the axiom sweep covers 314 decls (96 reach `sorryAx`;
none of them is in `Filtration`), and anchoring and naming are OK. There are 81 standard-linter
notices, all `declaration uses 'sorry'`. Regenerating the dashboard leaves no diff.

**Faithfulness and stack, re-checked.** The pinned `isZero_of_isComplete_filtration` is unchanged
and matches `thm:complete-filtration`: separated (`hsep`) plus filtration-Cauchy-convergent
(`hcomplete`) is equivalent to `M ≅ lim M/Mⁱ`. `F 0 = ⊤`, `Antitone F`, `0 < n` and graded
vanishing through `subquotientRep` match the node. Mathlib `groupCohomology` of a `Rep` is the
right layer for this generic finite-group lemma; it is not a profinite-layer statement. Nothing
was copied from kbuzzard/ClassFieldTheory and there is no Lubin–Tate content.

**Debt.** Added: none. Removed: none. **Net delta: strict 0 → 0, soft 3 → 3.** The three soft
items are inherited from `main`: `lcft-14`'s two `change`s in `Foundations.Layers` and `lcft-50`'s
`change` in `GroupCohomology.Galois`. All three are annotated `removable:true` with a
reviewer-verified replacement. Frontier (merged branch vs `main@fa5823d`): **85 → 84** (−1,
`Filtration`). The mirror table above is current for `b6ba42b`.

**Still open (non-blocking, for whoever next touches `Filtration.lean`).** These are quality
notes 1–3 of the first lcft-34 entry:
- the unused `[Finite G]`, which needs a statement decision;
- `groupCohomology.inhomogeneousCochains.*` namespacing for the two `d`-lemmas;
- the duplicated `constructor` branches, and `set`→`let`.

The task file's `notes:` still quotes the pre-merge census ("98 → 97"); the true merged delta is
85 → 84.

### 2026-10-30 — task lcft-32-finite-field-units-trivial (fifth re-review, after merge of lcft-34; verdict approve)

**Scope.** Merge commit `eadbc1a` merges local `main` at `7ee9c9e` (after
`lcft-34-complete-filtration`) into the branch. `origin/main` is still stale (`0583c5b`), so the
review diffed against local `main` (merge-base `7ee9c9e`). `git diff main...HEAD` is the same
lcft-32 contribution approved at `43006c3`: the proof of `FiniteField.tateTrivial_units`, its three
imports, the lcft-50 `mem_unitsInvariants_iff` cleanup, the blueprint edits, the baseline, the
annotation and the task file. `git diff 43006c3 HEAD` touches only lcft-34 files
(`Filtration.lean`, the `thm:complete-filtration` node, its task file) and reviewer-owned files.
The Lean in `GroupCohomology/Galois.lean` has not changed since the last approval.

**Gate.** Re-run on `eadbc1a`: `LOCAL-CFT GATE PASS`. The axiom sweep covers 316 decls, 95 of
which reach `sorryAx` (none in `GroupCohomology.Galois`). Anchoring and naming are OK. There are
80 standard-linter notices, all `declaration uses 'sorry'`. Census 83 ≤ baseline 83. Regenerating
the dashboard leaves no diff.

**Faithfulness, stack, copying, genuineness.** Unchanged since the earlier lcft-32 entries.
`FiniteField.tateTrivial_units` matches `thm:finite-field-units-trivial`. The proof is real: it
uses `tateTrivial_of_groupCohomology_vanishing`, Mathlib's cyclic periodic complex, finite-field
norm surjectivity and cyclic Hilbert 90, and it has no sorried helper. Nothing was copied.

**Debt.** Added: none. Removed: none. **Net delta vs `main`: strict 0 → 0, soft 4 → 4.** The
merge brought no soft sites; the two lcft-32 `change`s were already in the count. Frontier vs
`main@7ee9c9e`: **84 → 83** (−1, `GroupCohomology.Galois`). The mirror table above (synced at this
merge) agrees with the regenerated `SUMMARY.md`.

**Still open (non-blocking).** The two `change`s in `FiniteField.tateTrivial_units` have had
reviewer-verified `exact` replacements since `43006c3`, and they have now survived two merges
without being applied. This is the cheapest soft-debt retirement in the tree (soft 4 → 2). Whoever
next touches `GroupCohomology/Galois.lean` should apply them first.

### 2026-10-30 — task lcft-32-finite-field-units-trivial (sixth re-review, after merge of lcft-15; verdict approve)

**Scope.** Merge commit `3925c32` merges local `main` at `c07fa13` (after
`lcft-15-galois-units-map-comp`) into the branch, on top of the approved `4807bca`. `origin/main`
is still stale (`7ee9c9e`), so `origin/main...HEAD` wrongly shows lcft-15's `GaloisUnitsMap.lean`
proof as part of this contribution; the review diffed against local `main` (merge-base `c07fa13`).
`git diff main...HEAD` is the same lcft-32 contribution as before: the proof of
`FiniteField.tateTrivial_units`, its three imports, the lcft-50 `mem_unitsInvariants_iff` cleanup,
the blueprint edits, baseline, annotation and task file. `git diff 4807bca HEAD` touches only
lcft-15 files (`GaloisUnitsMap.lean`, its two blueprint nodes, its task file) and generated or
reviewer-owned files. The Lean in `GroupCohomology/Galois.lean` is unchanged since the last approval.

**Gate.** Re-run on `3925c32`: `LOCAL-CFT GATE PASS`. The axiom sweep covers 318 decls, 94 of
which reach `sorryAx` (none in `GroupCohomology.Galois`). Anchoring and naming are OK. There are
79 standard-linter notices, all `declaration uses 'sorry'`. Census 82 ≤ baseline 82. Regenerating
the dashboard leaves no diff.

**Faithfulness, stack, copying, genuineness.** Unchanged since the earlier lcft-32 entries. The
statement was re-read against `thm:finite-field-units-trivial`: `TateTrivial` quantifies over
every subgroup and every `q ∈ ℤ`, matching the node. No sorried helper; nothing was copied.

**Debt.** Added: none. Removed: none. **Net delta vs `main`: strict 0 → 0, soft 4 → 4.** Frontier
vs `main@c07fa13`: **83 → 82** (−1, `GroupCohomology.Galois`). The mirror table above agrees with
the regenerated `SUMMARY.md`.

**Still open (non-blocking, now three merges old).** The two `change`s in
`FiniteField.tateTrivial_units` still have the reviewer-verified `exact` replacements from
`43006c3` (annotation `needs`), and they have not been applied. They stay non-blocking because
`change` restating a goal across the `ModuleCat.ofHom` carrier wrapper is soft debt and earlier
approvals accepted it. **Rule from this:** a verified soft-debt fix that a branch carries through
repeated `main` merges should become its own small task, not keep riding as a note. Filing a
follow-up task that applies both terms (soft 4 → 2) is recommended.

### 2026-10-30 — task lcft-32-finite-field-units-trivial (seventh re-review, after merge of lcft-13; verdict approve)

**Scope.** Merge commit `7dcbdf4` merges local `main` at `872c9e9` (after `lcft-13-units-rep`)
into the branch, on top of the approved `8912d73`. `origin/main` is still stale (`7ee9c9e`), so
`origin/main...HEAD` wrongly shows lcft-13's `Layers.lean` and lcft-15's `GaloisUnitsMap.lean` as
part of this contribution; the review diffed against local `main` (merge-base `872c9e9`).
`git diff main...HEAD` is the same lcft-32 contribution as before: the proof of
`FiniteField.tateTrivial_units`, its three imports, the lcft-50 `mem_unitsInvariants_iff` cleanup,
the blueprint edits (`thm:finite-field-units-trivial` `\leanok`, new Mathlib node
`thm:cyclic-cohomology-complex`, cyclic Hilbert 90 added to `thm:hilbert90`), baseline, annotation
and task file. `git diff 8912d73 HEAD` touches only lcft-13 files (`Layers.lean`, its blueprint
nodes, its task file) and generated or reviewer-owned files. The Lean in
`GroupCohomology/Galois.lean` is unchanged since the last approval.

**Gate.** Re-run on `7dcbdf4`: `LOCAL-CFT GATE PASS`. The axiom sweep covers 326 decls, 91 of
which reach `sorryAx` (none in `GroupCohomology.Galois`). Anchoring and naming are OK. There are
76 standard-linter notices, all `declaration uses 'sorry'`. Census 79 ≤ baseline 79 (`main`: 80).
Regenerating the dashboard leaves no diff.

**Faithfulness, stack, copying, genuineness.** Unchanged since the earlier lcft-32 entries. The
statement (`[Field k] [Field ℓ] [Finite ℓ] [Algebra k ℓ]`, conclusion
`TateTrivial (Rep.ofAlgebraAutOnUnits k ℓ)`) matches the node: every subgroup, every `q ∈ ℤ`;
finiteness of `k` is implied and not needed. The proof is real, with no sorried helper. Nothing
was copied.

**Debt.** Since the last approval: added none, removed none. **Net delta vs `main@872c9e9`:
strict 0 → 0, soft 4 → 5** (−1 `Galois::change::mem_unitsInvariants_iff`, retired by this branch;
+2 for the two lcft-32 `change`s; main's other 3 soft sites are in `Layers`). Frontier vs `main`:
**80 → 79** (−1, `GroupCohomology.Galois`). The mirror table above agrees with the regenerated
`SUMMARY.md`.

**Still open (non-blocking, now four merges old).** The two `change`s in
`FiniteField.tateTrivial_units` still carry the reviewer-verified `exact` replacements from
`43006c3` (annotation `needs`). They remain soft and non-blocking, consistent with the six earlier
approvals. The recommendation stands: file a small follow-up task that applies both terms
(Galois soft 2 → 0). Lean edits are outside the reviewer's write scope.

### 2026-10-30 — task lcft-10-normalized-valuation, second merge with `main` (worker)

Local `main` moved again (lcft-33, `69f0a77`, frontier 93 → 92) before lcft-10 landed. Conflicts
were only in generated/ledger files. Resolution: `scripts/.sorry-baseline` set from the census to
88 (= 92 − 4); `dashboard/SUMMARY.md` regenerated; both log entries kept; mirror table re-synced.
Lean files and `content.tex` auto-merged with no hand edits.

### 2026-10-30 — task lcft-10-normalized-valuation, re-review after the second merge (verdict approve)

**Scope.** HEAD `2bdd2c6` = approved revision `2fdf523` + ledger `c3f1d03` + merge of `origin/main`
`0583c5b` (lcft-33). `git diff 2fdf523 HEAD -- LocalClassFieldTheory/Foundations/Basic.lean` is
empty, so the Lean change is exactly the one approved; `origin/main...HEAD` shows only lcft-10's
own files. Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (297 decls swept, 112 reach
`sorryAx`; every sorry anchored; 85 standard-linter notices, all `declaration uses 'sorry'`).
`sorry_census.py`: total 88 = `scripts/.sorry-baseline` (92 on `main` − 4). `generate.py`
reproduces the committed `dashboard/SUMMARY.md` with no diff. `annotations.json` (the two lcft-14
`Foundations.Layers` soft `change`s, removable) matches the mirror table.

**Re-checked.** Pinned signatures of `addVal`, `addVal_integer`, `addVal_surjective`, `ker_addVal`
unchanged and faithful to `def:normalized-valuation` / `thm:addVal-surjective-ker`; helpers
`addValFun`, `addValFun_div`, `addVal_div`, `addVal_sub_addVal_eq` anchored, sorry-free, documented.
No cohomology in scope (stack check vacuous); no copied text; no Lubin–Tate.

**Debt.** Added: none. Removed: none in this step. **Net delta (this step):** strict 0 → 0, soft
2 → 2 (lcft-14's). Frontier for the merged tree: 92 (main) → 88.

**Lesson.** The three-check re-review rule from the first merge re-review held up unchanged; a
worker-written merge log entry is fine as long as the reviewer's entry confirms the numbers
against a fresh census/regeneration.

### 2026-10-30 — task lcft-10-normalized-valuation, third merge with `main` (worker)

Local `main` moved again: lcft-11 (`bd13775`) landed first, closing 5 sorries in
`Foundations/Basic.lean` and retiring `valuativeRelOfFinite`'s existential value. Conflicts were
only in `TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`;
`Foundations/Basic.lean` and `content.tex` auto-merged with no hand edits. Resolution:
`sorry_census.py` gives 83 (= 87 on `main` − 4 for lcft-10), baseline set to 83, dashboard
regenerated, all log entries kept (lcft-11's first, as it landed first), mirror table re-synced,
and the "existential sorry-valued data" list now omits both `addVal` and `valuativeRelOfFinite`.

### 2026-10-30 — task lcft-10-normalized-valuation, re-review after the third merge (verdict approve)

**Scope.** HEAD `a04180a` = approved revision `2fdf523` + ledger commits + merge of local `main`
at `414f44a` (lcft-11). `git diff main...HEAD -- LocalClassFieldTheory` is exactly lcft-10's
`Foundations/Basic.lean` hunk (`dvrAddVal_ne_top`, `exists_div_eq`, `addVal_sub_addVal_eq`,
`addValFun`, `addValFun_div`, `addVal`, `addVal_div`, and the three proofs), unchanged from the
approved revision. Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (308 decls swept, 95 reach
`sorryAx`; every sorry anchored; 80 standard-linter notices, all `declaration uses 'sorry'`).
`sorry_census.py`: 83 = `scripts/.sorry-baseline` (87 on `414f44a` − 4). `generate.py` reproduces
the committed `dashboard/SUMMARY.md` with no diff. `annotations.json` (the two lcft-14
`Foundations.Layers` soft `change`s) matches the mirror table.

**Re-checked.** Pinned signatures of `addVal`, `addVal_integer`, `addVal_surjective`, `ker_addVal`
unchanged and faithful to `def:normalized-valuation` / `thm:addVal-surjective-ker`. `addVal` is the
blueprint's construction `v(a/b) = addVal a − addVal b`, with representative independence proved,
not an arbitrary choice. `\leanok` on both nodes is justified. No cohomology in scope, so the stack
check is vacuous. No copied text, no Lubin–Tate.

**Debt.** Added: none. Removed: none in this step. **Net delta (this step):** strict 0 → 0, soft
2 → 2 (lcft-14's). Frontier for this tree: 87 (`414f44a`) → 83.

**Pending merge.** Local `main` moved again to `fa5823d` (lcft-50, frontier 85).
`git merge-tree` shows conflicts only in `TechDebt.md`, `dashboard/SUMMARY.md` and
`scripts/.sorry-baseline`. The Lean files are disjoint (`Foundations/Basic.lean` from lcft-10,
`GroupCohomology/Galois.lean` from lcft-50). Resolution: run the census, set the baseline to
**81** (= 85 − 4), regenerate the dashboard, keep both log entries (lcft-50 first), and re-sync the
mirror table.

**Lesson.** A small, high-traffic task like this one gets stuck re-merging: each landing on `main`
forces another ledger merge. Next time, land small foundational tasks first, or make
`.sorry-baseline`/`SUMMARY.md` merge-regenerated (custom merge driver) rather than hand-resolved.

### 2026-10-30 — task lcft-10-normalized-valuation, re-review after the fourth merge (verdict approve)

**Scope.** HEAD `e2078a2` = approved revision `2fdf523` + ledger commits + merge of local `main`
at `fa5823d` (lcft-50). Note that `origin/main` (`0583c5b`) is stale in this worktree, so
`origin/main...HEAD` also shows lcft-11/lcft-50 files. Against local `main`, the merge base is
`fa5823d`, and `git diff main...HEAD -- LocalClassFieldTheory` is exactly lcft-10's
`Foundations/Basic.lean` hunk (`dvrAddVal_ne_top`, `exists_div_eq`, `addVal_sub_addVal_eq`,
`addValFun`, `addValFun_div`, `addVal`, `addVal_div`, and the three proofs), unchanged from the
approved revision. The reviewer re-ran the gate: `LOCAL-CFT GATE PASS` (320 decls swept, 93 reach
`sorryAx`; every sorry anchored; 78 standard-linter notices, all `declaration uses 'sorry'`, none
in the `Valuation` section). `sorry_census.py` gives 81, which equals `scripts/.sorry-baseline`
(85 on `fa5823d` − 4). `generate.py` reproduces the committed `dashboard/SUMMARY.md` with no diff.
`annotations.json` (three soft `change`s: two lcft-14 in `Foundations.Layers`, one lcft-50 in
`GroupCohomology.Galois`, all removable) matches the mirror table.

**Re-checked.** I read the hunk in full again. The pinned signatures of `addVal`,
`addVal_integer`, `addVal_surjective` and `ker_addVal` are unchanged and faithful to
`def:normalized-valuation` / `thm:addVal-surjective-ker`. `addVal` is the blueprint's own
construction `v(a/b) = addVal a − addVal b`. The `choose` only picks a representative, and
`addValFun_div` proves the value does not depend on that choice, so this is not an arbitrary
choice. `ker_addVal` is a real proof: equal `addVal` gives associated elements, so `a/b` is a
unit of `𝒪[K]`. It does not lean on an over-strong import. All finishing `simp`s are terminal,
there is no `erw`/`change`/`set_option`, and every public decl has a docstring. `\leanok` on both
nodes is justified. No cohomology is in scope, so the stack check is vacuous. No copied text, no
Lubin–Tate.

**Debt.** Added: none. Removed: none in this step. **Net delta (this step):** strict 0 → 0, soft
3 → 3 (lcft-14 ×2, lcft-50 ×1, none from lcft-10). Frontier for this tree: 85 (`fa5823d`) → 81.

**Pending merge (fifth).** Local `main` moved again to `7ee9c9e` (lcft-34, frontier 84; closes
the `GroupCohomology.Filtration` sorry, adds no debt, leaves `annotations.json` untouched).
`git merge-tree main HEAD` shows conflicts only in `TechDebt.md`, `dashboard/SUMMARY.md` and
`scripts/.sorry-baseline`. The Lean files are disjoint (`Foundations/Basic.lean` from lcft-10,
`GroupCohomology/Filtration.lean` from lcft-34). Resolution: run the census and set the baseline
to **80** (= 84 − 4). Regenerate the dashboard, which then lists 14 files (the Filtration row goes).
Keep both log entries (lcft-34 first) and re-sync the mirror table. The lcft-10 Lean hunk needs no
re-review if `git diff main...HEAD -- LocalClassFieldTheory` is still just this hunk.

**Lesson.** Same as the third-merge entry, now measured: this four-decl task has been re-merged
four times, each for ledger-only conflicts. Per-review ledger commits on a long-lived branch make
`TechDebt.md` the main source of conflicts. A `merge=union` (or regenerate-on-merge) driver for
`dashboard/SUMMARY.md` and `.sorry-baseline` would remove two of the three.

### 2026-10-30 — task lcft-10-normalized-valuation, fifth merge with `main` (worker)

Local `main` moved to `7ee9c9e` (lcft-34, frontier 84) before lcft-10 landed. As predicted by the
fourth re-review's "Pending merge (fifth)" note, conflicts were only in `TechDebt.md`,
`dashboard/SUMMARY.md` and `scripts/.sorry-baseline`; `Foundations/Basic.lean` and `content.tex`
auto-merged with no hand edits, and `git diff main...HEAD -- LocalClassFieldTheory` is still only
lcft-10's `Foundations/Basic.lean` hunk. Resolution: `sorry_census.py` gives 80 (= 84 − 4), baseline
set to 80, dashboard regenerated (14 files; Filtration row gone), all log entries kept (lcft-34's
first, as it landed first), mirror table re-synced, linter-notice list merged from both sides.

### 2026-10-30 — task lcft-10-normalized-valuation, re-review after the fifth merge (verdict approve)

**Scope.** HEAD `a4e6639` = approved revision + ledger commits + merge of `main` at `7ee9c9e`
(lcft-34). `origin/main` is now `7ee9c9e`, so `origin/main...HEAD` shows only lcft-10's own files:
the `Foundations/Basic.lean` valuation hunk (`dvrAddVal_ne_top`, `exists_div_eq`,
`addVal_sub_addVal_eq`, `addValFun`, `addValFun_div`, `addVal`, `addVal_div`, and the proofs of
`addVal_integer`/`addVal_surjective`/`ker_addVal`), the two `content.tex` nodes, baseline,
dashboard, task file, ledger. The hunk is identical to the one approved in the four earlier
re-reviews. Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (326 decls swept, 92 reach
`sorryAx`; every sorry anchored; 77 standard-linter notices, all `declaration uses 'sorry'`; a fresh
`lake build LocalClassFieldTheory.Foundations.Basic` shows sorry warnings only at lines 483–518,
none in the `Valuation` section). `sorry_census.py`: 80 = `scripts/.sorry-baseline` (84 − 4).
`generate.py` reproduces the committed `dashboard/SUMMARY.md` byte-for-byte; mirror table above is
current. `annotations.json` (three soft `change`s, lcft-14 ×2 and lcft-50 ×1, all removable)
matches the mirror.

**Re-checked.** Pinned signatures unchanged and faithful to `def:normalized-valuation` /
`thm:addVal-surjective-ker`; `addVal` is the blueprint's explicit construction with
representative-independence proved; `\leanok` on both nodes justified; no cohomology in scope
(stack check vacuous); no copied text, no Lubin–Tate.

**Debt.** Added: none. Removed: none. **Net delta (this step):** strict 0 → 0, soft 3 → 3 (none
from lcft-10). Frontier for this tree: 84 (`7ee9c9e`) → 80.

**Pending merge (sixth).** Local `main` has moved again to `c07fa13` (lcft-15, baseline 83).
`git merge-tree main HEAD` again conflicts only in `TechDebt.md`, `dashboard/SUMMARY.md` and
`scripts/.sorry-baseline`; Lean files are disjoint (`Foundations/GaloisUnitsMap.lean` vs
`Foundations/Basic.lean`). Resolution: census → baseline **79** (= 83 − 4), regenerate the
dashboard, keep both log entries (lcft-15 first). Recommendation to the operator: land lcft-10
*now*, before anything else, to break the re-merge cycle.

### 2026-10-30 — task lcft-10-normalized-valuation, re-review after the sixth merge (verdict approve)

**Scope.** HEAD `79466a9` = the previously approved tree `a4e6639` + merge of local `main` at
`c07fa13` (lcft-15). `origin/main` (`7ee9c9e`) is stale again in this worktree, so
`origin/main...HEAD` also shows lcft-15's `GaloisUnitsMap.lean` hunk; against local `main` the
diff is lcft-10 only. `git diff a4e6639 HEAD -- LocalClassFieldTheory/Foundations/Basic.lean` is
empty, so the valuation hunk is byte-identical to the one approved in the five earlier reviews;
`git diff a4e6639 HEAD` touches only lcft-15's files (already reviewed and merged on `main`) plus
the ledger/baseline/dashboard. The worker resolved the predicted ledger-only conflicts (no
conflict markers left in `TechDebt.md`). Gate re-run by the reviewer: `LOCAL-CFT GATE PASS`
(328 decls swept, 91 reach `sorryAx`; every sorry anchored; 76 standard-linter notices, all
`declaration uses 'sorry'`). `lake env lean Foundations/Basic.lean` shows sorry warnings only at
lines 483–518, none in the `Valuation` section, and no other linter output. `#print axioms` on
`addVal`, `addValFun_div`, `addVal_div`, `addVal_sub_addVal_eq`, `addVal_integer`,
`addVal_surjective` and `ker_addVal` gives `[propext, Classical.choice, Quot.sound]` every time.
`sorry_census.py`: 79 = `scripts/.sorry-baseline` (83 on `c07fa13` − 4). `generate.py` reproduces
the committed `dashboard/SUMMARY.md` with no diff. `annotations.json` (three soft `change`s,
lcft-14 ×2 and lcft-50 ×1, all removable) matches the mirror table.

**Re-checked.** The pinned signatures are unchanged and faithful to `def:normalized-valuation` and
`thm:addVal-surjective-ker`. `addVal` is the blueprint's explicit `v(a/b) = addVal a − addVal b`,
and `addValFun_div` proves it does not depend on the representative. `\leanok` on both nodes is
justified. No cohomology is in scope, so the stack check is vacuous. No copied text, no
Lubin–Tate.

**Debt.** Added: none. Removed: none. **Net delta (this step):** strict 0 → 0, soft 3 → 3 (none
from lcft-10). Frontier for this tree: 83 (`c07fa13`) → 79.

**Lesson.** This is the sixth ledger-only re-merge of a four-decl task, which confirms the earlier
note: land small foundational tasks immediately after approval. Merge this one before the next
`main` move.

### 2026-10-30 — task lcft-10-normalized-valuation, re-review after the seventh merge (verdict approve)

**Scope.** HEAD `4b17706` = the previously approved tree `79466a9` + ledger commit `97e0b2e` +
merge of local `main` at `872c9e9` (lcft-13). `origin/main` (`7ee9c9e`) is stale in this worktree,
so `origin/main...HEAD` also shows lcft-13's `Layers.lean` and lcft-15's `GaloisUnitsMap.lean`
hunks (both already reviewed and on local `main`). Against local `main` (an ancestor of HEAD) the
diff is lcft-10 only: `Foundations/Basic.lean`, the two `content.tex` nodes, baseline, dashboard,
task file, ledger. `git diff 79466a9 HEAD -- LocalClassFieldTheory/Foundations/Basic.lean` is
empty, so the valuation hunk is byte-identical to the one approved six times; `git diff main HEAD`
on `Layers.lean`, `GaloisUnitsMap.lean` and `annotations.json` is empty, so the merge took
lcft-13's side verbatim. No conflict markers in `TechDebt.md`. Gate re-run by the reviewer:
`LOCAL-CFT GATE PASS` (336 decls swept, 88 reach `sorryAx`; every sorry anchored; 73
standard-linter notices on own modules, all `declaration uses 'sorry'`, none in the `Valuation`
section). `sorry_census.py`: 76 = `scripts/.sorry-baseline` (80 on `872c9e9` − 4). `generate.py`
reproduces the committed `dashboard/SUMMARY.md` with no diff. `annotations.json` (four soft items:
lcft-14 `change` ×2 and lcft-13 `convert` ×1 in `Foundations.Layers`, lcft-50 `change` ×1 in
`GroupCohomology.Galois`, all removable) matches the mirror table (soft 4, 2 files).

**Re-checked.** Pinned signatures of `addVal`, `addVal_integer`, `addVal_surjective`,
`ker_addVal` unchanged and faithful to `def:normalized-valuation` / `thm:addVal-surjective-ker`;
`addVal` is the blueprint's explicit `v(a/b) = addVal a − addVal b` with representative
independence proved (`addValFun_div`, `addVal_sub_addVal_eq`); `\leanok` on both nodes justified.
No cohomology in scope (stack check vacuous); no copied text, no Lubin–Tate.

**Debt.** Added: none. Removed: none. **Net delta (this step):** strict 0 → 0, soft 4 → 4 (none
from lcft-10). Frontier for this tree: 80 (`872c9e9`) → 76.

**Lesson.** Nothing new beyond the sixth-merge note; the three-check re-review (Lean hunk
unchanged vs. the approved tree, generated files regenerate byte-identically, ledger keeps both
sides) again sufficed. Land this branch before `main` moves again.

### 2026-10-30 — task lcft-20-integer-galois-action (re-review after merge `be0aa4d`; verdict approve)

**Scope.** HEAD `be0aa4d` = the tree approved at `e75d673` + ledger commit `13d7883` + a merge of
local `main` at `eb04a75` (lcft-10, `Foundations.Basic` 10 → 6). Against that merge base, the code
delta is still only `ec3823a`: the two closed sorries in `Unramified/Basic.lean` (+16/−4) and the
three `\leanok`s in `content.tex`. No signature changed and no helper was added. The merge followed
the recipe from the previous entry: baseline **74** (76 − 2, via `sorry_census.py --set-baseline`),
dashboard regenerated (74 / 13 files), both sides' Part III entries kept, mirror re-synced.

**Gate.** Re-run by the reviewer on `be0aa4d`: `LOCAL-CFT GATE PASS`. 336 decls swept, 83 reach
`sorryAx`, every sorry anchored, 71 standard-linter notices on own modules (the `sorry` echo).
Census 74 = baseline 74, so the ratchet is tight. `dashboard/generate.py` regenerates
byte-identically, and the Part I mirror matches it (74 / 13; strict 0; soft 4).

**Re-checked.**
- `isInvariant_integer : Algebra.IsInvariant 𝒪[K] 𝒪[L] Gal(L/K)` under `[IsGalois K L]` is still
  exactly `thm:integer-isInvariant`.
- `mem_stabilizer_maximalIdeal` (every `σ` stabilises `𝓂[L]`) is still exactly the stabiliser
  claim of `def:gal-residue-hom`.
- `galResidueHom` and `integerMulSemiringAction` are sorry-free (the axiom sweep shows it), so both
  `\leanok`s are earned.
- No cohomology is in scope, so the stack check is vacuous. There is no copied text and no
  Lubin–Tate material.

**Minor (not blocking).** The task file's `notes:` stop at the e75d673 merge (78) and do not yet
record this merge (merged census 76 → 74). Add one line on the next merge.

**Merge note.** `origin/main` has moved to `bdc7e05` (lcft-32, `GroupCohomology.Galois`, baseline
75). `git merge-tree origin/main HEAD` gives **textual conflicts only** in `TechDebt.md`,
`dashboard/SUMMARY.md` and `scripts/.sorry-baseline`. Lean and blueprint merge cleanly. Resolve
the same way: `sorry_census.py --set-baseline` (expected **73** = 75 − 2), regenerate the
dashboard, keep both sides' Part III entries, and re-sync the mirror.

**Debt.** Added: none. Removed: none. **Net delta:** strict 0 → 0, soft 4 → 4 (all inherited from
`main`, annotated removable, untouched). Frontier on `eb04a75`: 76 → 74 (−2). `annotations.json`
is unchanged and consistent.

**Lesson (process).** This branch has now been re-merged six times for a 16-line diff, and each
time only the generated files conflicted. When a branch's Lean delta is this small and already
approved, land it straight after approval. Each extra round only replays the same three-file
conflict.

### 2026-10-30 — task lcft-20-integer-galois-action (re-review after merge `b3e6382`; verdict approve)

**Scope.** HEAD `b3e6382` = the tree approved at `be0aa4d` + ledger commit `1ed0bff` + a merge of
`main` at `bdc7e05` (lcft-32, `GroupCohomology.Galois` 1 → 0). `origin/main` = `bdc7e05` = the merge
base, so `git diff origin/main...HEAD` is exact. The code delta is still only `ec3823a`: the two
closed sorries in `Unramified/Basic.lean` (+16/−4) and the three `\leanok`s in `content.tex`. No
signature changed and no helper was added. The merge followed the recipe from the previous entry:
baseline **73** (75 − 2, via `sorry_census.py --set-baseline`), dashboard regenerated (73 / 12
files), both sides' Part III entries kept, mirror re-synced. The task `notes:` now record the
be0aa4d and b3e6382 merges, so the earlier minor note is resolved. `git merge-tree origin/main
HEAD` is conflict-free.

**Gate.** Re-run by the reviewer on `b3e6382`: `LOCAL-CFT GATE PASS`. 338 decls swept, 82 reach
`sorryAx`, every sorry anchored, 70 standard-linter notices on own modules (the `sorry` echo).
Census 73 = baseline 73, so the ratchet is tight. `dashboard/generate.py` regenerates
byte-identically, and the Part I mirror matches it (73 / 12; strict 0; soft 5 = Foundations.Layers
3 · GroupCohomology.Galois 2, all inherited from `main` and annotated removable). A direct
`#print axioms` on all five `\lean{}` decls of `thm:integer-isInvariant` and `def:gal-residue-hom`
(`isInvariant_integer`, `integerMulSemiringAction`, `integer_smulCommClass`,
`mem_stabilizer_maximalIdeal`, `galResidueHom`) gives only `[propext, Classical.choice, Quot.sound]`,
so the three `\leanok`s stay earned.

**Re-checked.** Statements unchanged and faithful (`Algebra.IsInvariant 𝒪[K] 𝒪[L] Gal(L/K)` under
`[IsGalois K L]`; every `σ` stabilises `𝓂[L]`). No cohomology in scope, so the stack check is
vacuous. No copied text, no Lubin–Tate material. No `simp`, `erw`, `change` or `set_option` in
the two proofs.

**Debt.** Added: none. Removed: none. **Net delta:** strict 0 → 0, soft 5 → 5 (inherited,
untouched). Frontier on `bdc7e05`: 75 → 73 (−2). `annotations.json` is unchanged and consistent.

**Merge note.** Land now: the merge into `origin/main` is clean, and the generated files are
already at their merged values.

### 2026-10-30 — task lcft-20-integer-galois-action (re-review after merge `cc2943b`; verdict approve)

**Scope.** HEAD `e2f6959` is the tree approved at `b3e6382`, plus ledger commit `a4e25c3`, plus
merge `cc2943b` of local `main` at `b43903c` (lcft-30, `UnitsCohomology.Basic` 10 → 7), plus
`e2f6959`, which only adds a linter-notice count to the ledger. `origin/main` is stale (`bdc7e05`),
so `git diff origin/main...HEAD` also shows lcft-30's already-approved diff. I measured against
local `main` with `git diff main...HEAD`. The code delta is still only `ec3823a`: the two closed
sorries in `Unramified/Basic.lean` (+16/−4) and the three `\leanok`s in `content.tex`. No
signature changed and no helper was added. `git merge-tree main HEAD` is conflict-free. There are
no conflict markers in `TechDebt.md`, `SUMMARY.md` or `content.tex`.

**Gate.** I re-ran it on `e2f6959`: `LOCAL-CFT GATE PASS`. 342 decls swept, 80 reach `sorryAx`,
every sorry is anchored, and own modules give 68 standard-linter notices (the `sorry` echo). The
census is 70 and the baseline is 70, so the ratchet is tight. `dashboard/generate.py` regenerates
byte-identically. The Part I mirror matches it: 70 / 12, strict 0, soft 5 (Foundations.Layers 3 ·
GroupCohomology.Galois 2), all inherited from `main` and annotated removable.

**Re-checked.** The statements are unchanged and faithful: `Algebra.IsInvariant 𝒪[K] 𝒪[L] Gal(L/K)`
under `[IsGalois K L]`, and every `σ` stabilises `𝓂[L]`. No cohomology is in scope, so the stack
check is vacuous. There is no copied text and no Lubin–Tate material. The two proofs use no `simp`,
`erw`, `change` or `set_option`.

**Minor (not blocking).** The task `notes:` stop at the `b3e6382` merge (73). They do not record
this merge (72 → 70). Add one line if there is another merge.

**Debt.** Added: none. Removed: none. **Net delta:** strict 0 → 0, soft 5 → 5 (inherited,
untouched). Frontier on local `main` `b43903c`: 72 → 70 (−2). `annotations.json` is unchanged and
consistent.

**Merge note.** Land now. The merge into local `main` is clean, and the generated files already
hold their merged values.

### 2026-10-30 — task lcft-32-finite-field-units-trivial (eighth re-review, after merge of lcft-10; verdict approve)

**Scope.** Merge commit `dd8eb1a` merges local `main` at `eb04a75` (after
`lcft-10-normalized-valuation`) into the branch, on top of the approved `5d43495`. `origin/main`
is stale (`872c9e9`), so `origin/main...HEAD` wrongly shows lcft-10's `Foundations/Basic.lean`
valuation proof and its task file as part of this contribution. The review diffed against local
`main` (merge-base `eb04a75`). `git diff main HEAD -- LocalClassFieldTheory/Foundations
tasks/lcft-10-normalized-valuation.yaml` is empty, so the merge took lcft-10's side verbatim.
`git diff 5d43495 HEAD` touches only lcft-10 files and generated/reviewer-owned files. The Lean
in `GroupCohomology/Galois.lean` and the lcft-32 task file are unchanged since the last approval.
There are no conflict markers in `TechDebt.md`, and `annotations.json` parses.

**Gate.** The reviewer re-ran it on `dd8eb1a`: `LOCAL-CFT GATE PASS`. The axiom sweep covers 338
decls, 87 of which reach `sorryAx` (none in `GroupCohomology.Galois`). Every sorry is anchored and
naming is OK. The 72 standard-linter notices are all `declaration uses 'sorry'`. Census 75 =
baseline 75 (`main`: 76). `generate.py` leaves no diff.

**Faithfulness, stack, copying, genuineness.** Nothing has changed since the earlier lcft-32
entries. `FiniteField.tateTrivial_units` still has its pinned scaffold signature and matches
`thm:finite-field-units-trivial` (every subgroup, every `q ∈ ℤ`). The proof uses CFT_clean's
`tateTrivial_of_groupCohomology_vanishing`, Mathlib's cyclic periodic complex, finite-field norm
surjectivity and cyclic Hilbert 90. It has no sorried helper and copies nothing.

**Debt.** Since the last approval: none added, none removed. **Net delta vs `main@eb04a75`:
strict 0 → 0, soft 4 → 5.** That is −1 for `Galois::change::mem_unitsInvariants_iff`, which this
branch retires, and +2 for the two lcft-32 `change`s. Frontier vs `main`: **76 → 75** (−1,
`GroupCohomology.Galois`). The mirror table agrees with the regenerated `SUMMARY.md`.

**Still open (non-blocking, now five merges old).** The two `change`s in
`FiniteField.tateTrivial_units` still have the reviewer-verified `exact` replacements from
`43006c3` (annotation `needs`). They remain soft, which is consistent with the seven earlier
approvals. **Lesson (reinforced):** this branch has now been re-reviewed eight times only to
follow `main`. Land it now, then file the small follow-up task that applies both terms (Galois
soft 2 → 0).

### 2026-10-30 — task lcft-12-ramification (review; verdict approve)

**Scope.** Worker commit `6b7d5b3`, on top of the approved lcft-10 branch (`eb04a75`), which sits
on local `main` `872c9e9`. `origin/main...HEAD` therefore also shows lcft-10's already-approved
`Valuation` section and ledger; the lcft-12 hunk is `git show 6b7d5b3`: `Foundations/Basic.lean`
(the `FiniteExtension` section), four `content.tex` nodes, dashboard, baseline, task file. Gate
re-run by the reviewer: `LOCAL-CFT GATE PASS` (347 decls swept, 82 reach `sorryAx`; every sorry
anchored). Frontier: **76 → 70** (all six targets proved; `Foundations.Basic` now sorry-free).

**Faithfulness.** The six pinned statements are unchanged except for `omit … in` lines that drop
section instances the proofs do not use (`[FiniteDimensional K L]` on `addVal_algebraMap`; the
`K`-topology/local-field and `FiniteDimensional K _` instances on the two tower laws). That only
generalises; no hypothesis was added (lcft-50 precedent). New sorry-free helpers, each in the
`\lean{}` list of its node: `exists_mul_repr_mem_integer`, `moduleFinite_integer`,
`ValuativeExtension.isScalarTower_integer` (`thm:ef-eq-n`); `ramificationIdx_eq_addVal`,
`addVal_algebraMap_integer` (`thm:addVal-algebraMap`); `map_maximalIdeal_eq_pow`
(`thm:isUnramified-iff`). Their statements say exactly what their docstrings and the node proofs
say. The reviewer checked that `IsScalarTower 𝒪[K] 𝒪[L] 𝒪[M]` is **not** already found by Mathlib
instance search (scratch `inferInstance` fails), so the new instance is not redundant. `\leanok`
on `def:ram-inertia`, `def:unramified`, `thm:ef-eq-n`, `thm:addVal-algebraMap`,
`thm:isUnramified-iff` (statement + proof) is earned: scratch `#print axioms` on all 12 Lean names
gives `[propext, Classical.choice, Quot.sound]`. The rewritten `thm:isUnramified-iff` proof text
matches the Lean route.

**Proof genuineness.** Real proofs: `e·f = n` is Mathlib's fundamental identity with the single
prime over `𝓂[K]` made explicit; finiteness of `𝒪[L]` is proved here (spectral-norm boundedness),
not assumed; the tower laws are `Ideal.ramificationIdx_tower`/`inertiaDeg_tower` with flatness found
by instance search; `v_L = e·v_K` goes through `ϖ_K = u·ϖ_L^e`. No cohomology involved (stack check
vacuous). No kbuzzard text, no Lubin–Tate.

**Dashboard at review:** regenerated, identical to the committed copy; mirror re-synced.
**Debt added:** strict none. Soft +1: `Foundations.Basic::change::moduleFinite_integer`
(removable; verified replacement `MulMemClass.coe_mul` in the `simp only`, annotated). Not counted
by the scanner but noted: in `addVal_algebraMap_integer` a `show algebraMap 𝒪[K] 𝒪[L] v =
↑(Units.map … v) from rfl` inside the `rw` list is a defeq restatement; the reviewer verified the
replacement `IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (v.isUnit.map _)` (same scratch build).
Also the normed-structure `let` block now appears a third time (Part II, Part IV M1) and the
`hmap` rewrite chain (`maximalIdeal_eq, Ideal.map_span, …, span_singleton_pow`) is written twice
(`ramificationIdx_eq_addVal`, `map_maximalIdeal_eq_pow`). **Debt removed:** none.
**Net delta:** strict 0 → 0, soft 4 → 5, frontier −6.

**Why approve with soft debt.** lcft-14/lcft-50 precedent: soft debt does not block when it is
annotated with a verified replacement. Follow-up for the next contributor to touch
`Foundations/Basic.lean`: apply the two one-line replacements above, factor the `hmap` chain into
one private lemma, and (refactor task) factor the normed-structure block.

**Lesson.** The worker's notes say "No new tracked debt". True for the strict classes, but the
dashboard diff shows soft `change` 4 → 5. Same gap as lcft-10: workers should quote the soft row
of the regenerated dashboard, not only the strict total. Coercion of a subring product
(`↑(r * ⟨y, _⟩)`) is unfolded by `MulMemClass.coe_mul` in `simp only`; a `change` is never needed.

### 2026-10-30 — task lcft-12-ramification, re-review after merge of `main` (verdict approve)

**Scope.** Worker merge commit `c102439` brings `main` (`bdc7e05`, after lcft-32) into the
approved lcft-12 branch (`6b7d5b3` + ledger `723b221`). `git diff origin/main HEAD` equals the
three-dot diff, so `main` is fully contained and the merge dropped nothing. The Lean hunk is
unchanged from the approved `6b7d5b3`. The merge changed only the ledger mirror, the dashboard,
and the baseline (75 → 69). Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (349 decls swept,
81 reach `sorryAx`; census 69 ≤ baseline 69; every sorry anchored). `generate.py` reproduces the
committed `SUMMARY.md` byte-identically. Frontier on `main`: **75 → 69** (−6, lcft-12's six
targets; `Foundations.Basic` stays sorry-free).

**Checks re-confirmed on the merged tree.** The six pinned statements are unchanged apart from the
generalising `omit … in` lines. The six helpers are in the `\lean{}` lists of their nodes. The
`\leanok` marks on the five nodes stand. Proofs are real: finiteness of `𝒪[L]` is proved via
spectral-norm boundedness, and `e·f = n` uses the single prime over `𝓂[K]`. Stack check is vacuous
(no cohomology). No copied text, no Lubin–Tate.

**Debt added (relative to `main`):** strict none. Soft +1:
`Foundations.Basic::change::moduleFinite_integer` (already annotated, removable, with a verified
`MulMemClass.coe_mul` replacement). **Debt removed:** none. **Net delta:** strict 0 → 0, soft 5 → 6
(the previous entry's "4 → 5" was measured against the pre-lcft-32 base; lcft-32 raised
`GroupCohomology.Galois` from 1 to 2 soft sites on `main` in between), frontier −6.

**Follow-up (unchanged).** The next contributor to touch `Foundations/Basic.lean` should apply the
`change` → `MulMemClass.coe_mul` and `show … from rfl` → `addVal_eq_zero_iff.mpr (v.isUnit.map _)`
replacements and factor the duplicated `hmap` chain. A refactor task should factor the
normed-structure `let` block (Part IV M1).

### 2026-10-30 — task lcft-12-ramification, re-review after the second `main` merge (verdict approve)

**Scope.** HEAD `f0af555` merges `main` `b43903c` (lcft-30 landed) into the approved lcft-12 branch
(`6b7d5b3` + ledger commits `723b221`, `b0ba10d`, `14297bc`). `git diff b43903c HEAD` equals the
three-dot diff `main...HEAD`, so the merge dropped nothing and added no conflict edits. The
Lean hunk is byte-identical to the approved `6b7d5b3` (`git diff 6b7d5b3 HEAD --
Foundations/Basic.lean` is empty). The merge changed only the ledger mirror, the dashboard and the
baseline (69 → 66). Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (353 decls swept, 79 reach
`sorryAx`; every sorry anchored; 64 standard-linter notices). `generate.py` reproduces the committed
`SUMMARY.md` with no diff, and the mirror table above matches it (sorries 66 in 11 files; strict 0;
soft 6: Foundations.Layers 3 · GroupCohomology.Galois 2 · Foundations.Basic 1).

**Checks re-confirmed on the merged tree.** The six pinned statements are unchanged apart from the
generalising `omit … in` lines. The six helpers are in the `\lean{}` lists of their nodes. The
`\leanok` marks on `def:ram-inertia`, `def:unramified`, `thm:ef-eq-n`, `thm:addVal-algebraMap`,
`thm:isUnramified-iff` stand. `e·f = n` uses the single prime over `𝓂[K]`. Finiteness of `𝒪[L]`
is proved via spectral-norm boundedness, not assumed. No cohomology in scope (stack check vacuous).
No copied text, no Lubin–Tate.

**Debt added (relative to `main`):** strict none. Soft +1:
`Foundations.Basic::change::moduleFinite_integer` (annotated, removable, verified
`MulMemClass.coe_mul` replacement). **Debt removed:** none. **Net delta:** strict 0 → 0, soft 5 → 6,
frontier 72 → 66 (−6).

**Merge note.** `main` has moved again (`3d46076`, lcft-51 landed, baseline 71). `git merge-tree`
shows conflicts only in `TechDebt.md` (mirror paragraph/table), `dashboard/SUMMARY.md` and
`scripts/.sorry-baseline`. There are no Lean or blueprint conflicts. To resolve: keep both ledger
log entries, regenerate the dashboard, and set the baseline to the merged census (expected
65 = 71 − 6). Then re-sync the mirror.

**Follow-up (unchanged).** Same as the previous entry: the `change` → `MulMemClass.coe_mul` and
`show … from rfl` replacements, the duplicated `hmap` chain, and Part IV M1.

### 2026-10-30 — task lcft-30-valuation-ses (review; verdict approve)

**Scope.** HEAD `c1464cc` sits on the approved lcft-10 tree (`eb04a75`), which is not yet on
`main`, so `origin/main...HEAD` also shows lcft-10's `Foundations/Basic.lean` hunk and task file
(approved seven times; `git show c1464cc` does not touch them). lcft-30's own commit touches
`UnitsCohomology/Basic.lean`, two `content.tex` nodes, baseline, dashboard and its task file.
Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (340 decls swept, 86 reach `sorryAx`; every
sorry anchored; 71 standard-linter notices, all `declaration uses 'sorry'`). `#print axioms` on
`dvrAddVal_smul`, `addVal_algEquiv`, `unitsShortComplex`, `unitsShortComplex_shortExact`,
`integerUnitsRep` gives `[propext, Classical.choice, Quot.sound]`. `generate.py` reproduces the
committed `SUMMARY.md` with no diff.

**Checked.** The pinned signatures of `unitsShortComplex` and `unitsShortComplex_shortExact` are
unchanged. They match `thm:valuation-ses`: `X₁ = 𝒪[L]ˣ` (`integerUnitsRep`), `X₂ = Lˣ`
(`Rep.ofAlgebraAutOnUnits`), `X₃ = ℤ` with trivial action, `f` = the unit inclusion, `g = v_L`.
The two new helpers are honest sub-lemmas, listed in the node's `\lean{}`:
- `dvrAddVal_smul`: `σ` preserves `addVal` on `𝒪[L]`. Proof: write `a = u·ϖⁿ`; `σ ϖ` is
  irreducible by `MulEquiv.irreducible_iff`; then `IsDiscreteValuationRing.addVal_def` twice.
- `addVal_algEquiv`: `v_L ∘ σ = v_L`, via `addVal_div` on `σa/σb`.
Galois invariance goes through `integerMulSemiringAction` (from `algEquiv_vle_iff`, i.e.
`thm:extension-valuation-unique`), as the blueprint sketch says. Exactness and epi come from
`ker_addVal` and `addVal_surjective`; mono is injectivity of the unit inclusion. `\leanok` on
`def:integer-units-rep` is justified (axioms clean now that lcft-11 has landed). No cohomology in
scope, so the stack check is vacuous. No copied text, no Lubin–Tate.

**Quality notes (info, not blocking).** `addVal_algEquiv` repeats the 4-line "nonzero fraction
representative" argument that `Foundations.Basic` already has as the *private* `exists_div_eq`.
If a later task needs it a third time, make `exists_div_eq` public (it belongs to lcft-10's file)
instead of copying it again. `zero` and `exact` in `unitsShortComplex_shortExact` use a
`have hx : … ∈ (addVal L).ker` restatement checked by defeq. This is not `change`, the scanner
does not count it, and it is the idiomatic way to land in `ker_addVal`.

**Debt.** Added: none (no `set_option`, `erw`, respectTransparency, seam, `change`/`convert`).
Removed: none. `annotations.json` unchanged. **Net delta:** strict 0 → 0, soft 4 → 4. Frontier
76 → 73 (−3, this task's three listed sorries).

**Lesson (field note).** Galois invariance of a DVR's `addVal` needs no valuation-uniqueness
argument at the `ℕ∞` level. Once `σ` acts by a ring automorphism of `𝒪[L]`
(`MulSemiringAction.toRingEquiv`), `IsDiscreteValuationRing.addVal_def` with the transported
uniformiser `σ ϖ` (`MulEquiv.irreducible_iff`) and the transported unit
(`Units.map (MulDistribMulAction.toMonoidHom _ σ) u`) closes it in one `rw`. Reuse this for
`thm:units-split` and the unit filtration (`unitsFiltration.apply_mem_toSubmodule`).


### 2026-10-30 — task lcft-30-valuation-ses (re-review after merge of lcft-32; verdict approve)

**Scope.** HEAD `db78a4c` = the approved lcft-30 commit `c1464cc` + reviewer ledger `5721a94` +
merge of `main` `bdc7e05` (lcft-32 landed) as `369490e` + a ledger-only commit. `origin/main` is
`bdc7e05` and is an ancestor of HEAD, so `origin/main...HEAD` is exactly the lcft-30 contribution:
`UnitsCohomology/Basic.lean` (two helpers + the three filled obligations), two `content.tex` nodes,
baseline, dashboard, task file, ledger. The Lean/blueprint hunks are byte-identical to the ones
approved at `c1464cc`; the merge introduced no conflict edits in lcft-30's decls.
Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (census 72 ≤ baseline 72; 342 decls swept,
85 reach `sorryAx`; 70 standard-linter notices, all `declaration uses 'sorry'`). `#print axioms`
(scratch, not committed) on `dvrAddVal_smul`, `addVal_algEquiv`, `unitsShortComplex`,
`unitsShortComplex_shortExact`, `integerUnitsRep`: `[propext, Classical.choice, Quot.sound]`.
`generate.py` reproduces the committed `SUMMARY.md` with no diff; mirror table above matches it
(strict 0, soft 5: Foundations.Layers 3 · GroupCohomology.Galois 2).

**Checked.** Faithfulness, stack, copying, genuineness unchanged from the `c1464cc` entry: pinned
signatures untouched; `X₁ = 𝒪[L]ˣ`, `X₂ = Lˣ`, `X₃ = ℤ` trivial, `f` = unit inclusion, `g = v_L`;
`ShortExact` proved field by field (exact via `ker_addVal` through `forget₂ … ModuleCat`, mono by
injectivity of `𝒪[L]ˣ → Lˣ`, epi by `addVal_surjective`). Galois invariance is a real proof
(`dvrAddVal_smul` via `addVal_def` on the transported uniformiser), not an assumption. No cohomology
in scope (stack check vacuous). No copied text, no Lubin–Tate.

**Debt.** Added: none. Removed: none. `annotations.json` unchanged. **Net delta vs `main`:**
strict 0 → 0, soft 5 → 5. Frontier 75 → 72 (−3, the task's three listed sorries).
The info-level note from the `c1464cc` entry stands (the private `Foundations.Basic.exists_div_eq`
fraction-representative argument is re-inlined in `addVal_algEquiv`; publicise it on third use).

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (review; verdict request_changes)

**Scope.** Worker commit `17a71f6`, on top of `main` at `7ee9c9e`. The worker proved
`LocalField.exists_tateTrivial_unitsSubgroup` (node 4's open Tate-trivial subgroup of units) and
added a new section `ExistsTateTrivialUnitsSubgroup` (~520 lines, all sorry-free). It contains:
- the generic `groupCohomology.tateTrivial_of_isComplete_filtration`;
- the normal-basis lattice `normalBasisLattice` and its valuation comparison
  `NormalBasisLatticeBound` / `exists_normalBasisLatticeBound`;
- the coordinatewise `𝓂[K]`-adic completeness `exists_normalBasisLattice_limit`;
- the unit filtration `normalBasisUnits` and its group, Galois-stability and completeness lemmas;
- the reduced-coordinate map to `Ind_G(𝒪[K]/ϖ)`.

`\leanok` is set on `thm:exists-tateTrivial-units-subgroup` (statement and proof). The proof
sketch was rewritten to match the Lean route, which corrects the old sketch's loose
"`π^a 𝒪_L ⊆ M`" step to an explicit two-sided constant `k`. Frontier **84 → 83**.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 388 decls swept, 95 reach `sorryAx`;
anchoring and naming are OK; there are 80 linter notices, all `declaration uses 'sorry'`.
Compiling `Order.lean` directly gives no other warning. `#print axioms` (scratch file, not
committed) on `exists_tateTrivial_unitsSubgroup` and `tateTrivial_of_isComplete_filtration`
shows `[propext, Classical.choice, Quot.sound]`.

**Checks.**
- *Faithfulness.* The pinned signature is byte-identical; only `:= sorry` became `:= by …`. The
  new public helpers state what their names and docstrings say. `tateTrivial_of_isComplete_filtration`
  takes the same separated + Cauchy-complete hypotheses as the lcft-34 lemma it feeds. No helper
  assumes its conclusion.
- *Genuineness (hard node).* The proof is real, and it follows Serre's / NSW's argument with a
  correct constant: `N = 3k+1` makes `xy, x²u⁻¹ ∈ ϖ^{N+i+1}M`. Openness comes from
  `IsValuativeTopology.mem_nhds_iff'`. Finite index comes from `Subgroup.quotient_finite_of_isOpen`
  (compactness of `𝒪[L]ˣ`). The graded pieces are isomorphic to `Ind_G` via `quotKerEquivOfSurjective`,
  and the Galois compatibility uses `IsGalois.normalBasis_equivFun_smul`. Imported results are
  used only at their stated strength: lcft-11's `algEquiv_vle_iff`/`valuativeRel_eq_…`, lcft-34's
  `isZero_of_isComplete_filtration`, and CFT_clean's `tateTrivial_of_groupCohomology_vanishing` /
  `tateTrivial_of_isInduced`.
- *Stack.* The node is a finite-`G` Tate-triviality statement on `Rep ℤ Gal(L/K)`, as pinned.
  It uses CFT_clean's `TateTrivial`/`tateCohomologyIsoGroupCohomology`, which is correct at this
  level. There is no profinite-layer content to drift.
- *Copying.* There is no kbuzzard/ClassFieldTheory text and no Lubin–Tate content. The argument is
  the standard normal-basis-lattice one, written from scratch on Mathlib's `ValuativeRel` API.

**Debt.** **Debt added:** strict 0. Soft +14, all in `InvariantMap.Order`:
- `NormalBasisLatticeBound.exists_normalBasisUnits_limit`: 3;
- `NormalBasisLatticeBound.inv_mem_normalBasisUnits`: 2;
- `NormalBasisLatticeBound.mul_sub_mem`: 1;
- `tateTrivial_of_isComplete_filtration`: 1;
- `exists_tateTrivial_unitsSubgroup`: 7.

**Debt removed:** none. **Net delta: strict 0 → 0, soft 3 → 17.** The task file's "No new tracked
debt" is true only for the strict classes. All 14 are annotated in `annotations.json`. The
reviewer verified, in a scratch copy of `Order.lean` that compiles clean, replacements for 5 of
them:
- `mem_normalBasisUnits` (`Iff.rfl`) retires the `change`s at `inv_mem_normalBasisUnits`,
  `exists_normalBasisUnits_limit` and `hwS`;
- `exact ⟨Subgroup.index_toAddSubgroup.trans_ne Subgroup.FiniteIndex.index_ne_zero⟩` retires the
  `FiniteIndex` `change`;
- `exact Subrepresentation.toSubmodule_injective ((congrArg Subrepresentation.toSubmodule hF0).trans rfl)`
  retires the `change`/`rw`/`rfl` in `tateTrivial_of_isComplete_filtration`.

The four `convert … using 1` + ring closers are idiomatic and stay. **Where the difficulty lies**
for the other five `change`s (`hker`, the two in `hsurj`, and the two in the `Rep.mkIso`
compatibility): each unfolds membership in `F s : Subrepresentation (Rep.of V.toRepresentation).ρ`
or the action `(F s).toRepresentation σ x` down to `toU`/`normalBasisLatticeCoord`. That is the
"Rep carriers block `simp`/`ext`" trap again (Part II). The clean fix is structural: give
`F s` a `mem_` lemma and `ψ0` an `apply` lemma (`ψ0_apply`, `toRepresentation_apply_val`) so
that `rw` can see through. This was not attempted in review budget.

**Quality (sent back).**
1. Retire the 5 verified soft items above.
2. `exists_pow_mul_le_one` is a generic `LinearOrderedCommGroupWithZero` lemma filed as
   `LocalField.exists_pow_mul_le_one`. Make it `private`, or move it to the root namespace beside
   Mathlib's `exists_pow_lt₀` (and record it as a Part IV candidate).
3. Remove the three double blank lines (after `exists_normalBasisLatticeBound`, after
   `exists_normalBasisLattice_limit`, and after the main proof).
4. `inv_mem_normalBasisUnits` re-proves `integerUnit_mul_inv_val` inline (`hu1`). Move that lemma
   above it and use it.
5. Optional: `exists_integerUnit_val_eq` → a name that states the conclusion (e.g.
   `exists_integerUnit_coe_eq_one_add`).

**Lesson.** A hard node can be proved in one session if its route is split into small lattice and
valuation lemmas whose statements are clean Props (`NormalBasisLatticeBound`). The debt instead
accumulates in the final assembly, at the `Subrepresentation`-of-`Rep.of` carriers. Next time,
for a `Subgroup`/`Subrepresentation` built from a set-builder, write the `mem_` lemmas before the
assembly proof. That alone would have saved four of the fourteen `change`s.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, revision (re-review; verdict approve)

**Scope.** Revision commit `1ec9460` on top of `17a71f6` and the reviewer's ledger commit
`118e2a5`. The merge-base with `origin/main` is `7ee9c9e`, so `git diff origin/main...HEAD` is
exactly this task. The revision changes only `InvariantMap/Order.lean`, `SUMMARY.md` and
`annotations.json`. No statement changed: the pinned `exists_tateTrivial_unitsSubgroup`
signature, and those of all public helpers, are identical to `17a71f6`. Only proof bodies moved,
plus two additions: `mem_normalBasisUnits` (new, `Iff.rfl`), and `exists_pow_mul_le_one` moved
to the root namespace.

**Every point of the first review is done:**
1. All 5 verified soft items are retired, and 4 more besides (`hker`, both `hsurj` changes, and
   the second `Rep.mkIso` change, via a sharper `hψ` stated by `rfl`, plus local
   `hmemFU`/`hxw`).
2. `exists_pow_mul_le_one` is in the root namespace, beside Mathlib's `exists_pow_lt₀` (Part IV
   M4).
3. The three double blank lines are gone.
4. `integerUnit_mul_inv_val` now sits above `inv_mem_normalBasisUnits` and replaces the inline
   `hu1`.
5. `exists_integerUnit_val_eq` is renamed `exists_integerUnit_coe_eq_one_add`.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 389 decls swept, 95 reach `sorryAx`.
Anchoring and naming are OK. 80 linter notices, all `declaration uses 'sorry'`. Census 83 ≤
baseline 83. `generate.py` leaves the tree clean. A scratch `#print axioms` (in `/tmp`, not
committed) gives `[propext, Classical.choice, Quot.sound]` for
`exists_tateTrivial_unitsSubgroup`, `tateTrivial_of_isComplete_filtration`,
`exists_normalBasisLatticeBound`, `exists_normalBasisLattice_limit`,
`NormalBasisLatticeBound.exists_normalBasisUnits_limit` and `exists_pow_mul_le_one`. The
`\leanok` on `thm:exists-tateTrivial-units-subgroup` (statement and proof) is earned.

**Faithfulness, stack, copying, genuineness: re-checked, unchanged from the first entry.**
- The node says: an open, finite-index, `G`-stable `V ≤ 𝒪_Lˣ` with `Ĥ^q(H,V)=0` for all
  `H ≤ G` and `q ∈ ℤ`. The Lean statement says the same: a `Subrepresentation` of
  `integerUnitsRep K L`, `IsOpen`, `FiniteIndex`, and `TateTrivial (Rep.of V.toRepresentation)`.
- The revision only re-spells proof steps. No helper gained a hypothesis.

**Debt.**
- **Debt removed:** 9 soft `change`s in `InvariantMap.Order`. The FiniteIndex and
  `tateTrivial_of_isComplete_filtration` `change`s went with the verified terms. The
  `inv_mem_normalBasisUnits`, `exists_normalBasisUnits_limit` and `hwS` `change`s went with
  `mem_normalBasisUnits`. `hker`, the two in `hsurj` and one in `Rep.mkIso` went with
  `hψ`/`hmemFU`/`hxw`.
- **Debt added:** none.
- **Net delta vs `main@7ee9c9e`:** strict 0 → 0, soft 3 → 8 (+5, Order). This is down from +14
  at `17a71f6`.
- Four of the five are idiomatic `convert` closers (`removable:false, cause:idiomatic`). The
  fifth, the `Rep.mkIso` `change`, is **removable**. The reviewer verified a replacement for it
  (Part II, "Subquotient compatibilities"; exact text in `annotations.json`).
- The worker's note said the fix needs a dedicated lemma. That is half right: a local `rfl`
  `hsq` is enough. This one soft item does not block approval, by the lcft-14/lcft-50
  precedent for soft debt with a known fix. It is left for whoever next touches `Order.lean`
  (lcft-53 edits this file).
- Frontier on the branch: **84 → 83** (−1).

**Quality notes (info, not blocking).**
- In `exists_tateTrivial_unitsSubgroup`, `set N := … with hN` and `set n := … with hn` never
  use `hN`/`hn`; plain `let`/`set` without `with` is enough.
- `have key : … := by rw [hsub, hx]; exact hw i` followed by `exact key` can be one `rw … ;
  exact`.

**Merge note.**
- `origin/main` has moved to `872c9e9` (census 80) and local `main` to `eb04a75` (census 75).
- `git merge-tree` against both: every Lean file and `content.tex` auto-merge. The only
  conflicts are `TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`.
- Resolve them as follows:
  - Keep both sides' Part III entries.
  - Regenerate the dashboard.
  - Run `sorry_census.py --set-baseline`. The expected merged census is **79** against
    `origin/main`, or **74** against local `main`.
  - Then re-sync the mirror table.

**Lesson.**
- The cheapest way through a `Rep`-carrier `change` is a one-line `rfl` fact at the *repo's own*
  definition (`subquotient`), fed to `simp only`. Mathlib's general lemma
  (`Representation.quotient_apply`) has to unify through the instances.
- When `rw [general_lemma]` times out in `isDefEq`, restate the lemma locally at the concrete
  definition before reaching for `change`.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-32; verdict approve)

**Scope.** Merge commit `3e1fd39` merges `main` at `bdc7e05` (after
`lcft-32-finite-field-units-trivial`) into the branch, on top of the approved `1ec9460` and the
reviewer ledger commit `79980a5`. `origin/main` is now `bdc7e05`, which is also the merge-base, so
`git diff origin/main...HEAD` is exactly the lcft-52 contribution. `git diff 79980a5 HEAD` touches
only `main`'s files (`Foundations/{Basic,GaloisUnitsMap,Layers}.lean`, `GroupCohomology/Galois.lean`,
their blueprint nodes and task files) plus generated or reviewer-owned files.
`InvariantMap/Order.lean` is byte-identical to the approved `1ec9460`. The merge followed the
previous entry's merge note: both sides' Part III entries kept, dashboard regenerated, baseline
set to **74** (the predicted figure against local `main`), and the mirror re-synced.

**Gate.** Re-run on `3e1fd39`: `LOCAL-CFT GATE PASS`. The axiom sweep covers 413 decls, 86 of
which reach `sorryAx`. Anchoring and naming are OK. There are 71 standard-linter notices, all
`declaration uses 'sorry'`. Census 74 ≤ baseline 74. `generate.py` reproduces the committed
`SUMMARY.md` byte-identically. The lake warning that the `mathlib` package has "local changes" is
environmental: the checkout is missing non-Lean files such as `.devcontainer/` and `.github/`. It
is not a source edit.

**Faithfulness, stack, copying, genuineness.** Unchanged since the two earlier lcft-52 entries,
because no lcft-52 Lean moved. `exists_tateTrivial_unitsSubgroup` still matches
`thm:exists-tateTrivial-units-subgroup`: open, finite-index, `Gal(L/K)`-stable
`Subrepresentation` of `integerUnitsRep K L`, with CFT_clean's `TateTrivial` (every subgroup,
every `q ∈ ℤ`). There are no sorried helpers, and the `\leanok` is earned.

**Debt.**
- Added: none. Removed: none.
- **Net delta vs `main@bdc7e05`: strict 0 → 0, soft 5 → 10 (+5, all `InvariantMap.Order`).**
  These are the same five sites as at `1ec9460`.
- Four are idiomatic `convert` closers (`removable:false, cause:idiomatic`).
- One `Rep.mkIso` `change` is removable. It has the reviewer-verified `hsq` + `simp only`
  replacement (Part II, "Subquotient compatibilities").
- `annotations.json` carries all ten soft sites under eight keys. The removability flags match
  this ledger.
- Frontier: **75 → 74** (−1, `InvariantMap.Order` 5 → 4).
- The mirror table above (synced by the worker at this merge) agrees with the regenerated
  `SUMMARY.md`: Order 5 · Layers 3 · Galois 2.

**Still open (non-blocking).** The tree now carries four soft sites with a verified fix that has
not been applied: Order `Rep.mkIso` ×1, Galois `tateTrivial_units` ×2, Layers ×2 (plus the
accepted `isDiscrete_unitsRep` `convert`). The rule from the lcft-32 sixth re-review applies here
too: file one small cleanup task that applies all the verified terms together (soft 10 → 5), and
stop carrying them as merge notes.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-30; verdict approve)

**Scope.** Merge commit `19e2317` merges `main` at `b43903c` (after `lcft-30-valuation-ses`) into
the branch, on top of the approved `ae57a8b` ledger state. `git diff ae57a8b HEAD` touches only
lcft-30's files: `UnitsCohomology/Basic.lean`, the `thm:valuation-ses` and `def:integer-units-rep`
nodes, lcft-30's task file, plus the baseline, dashboard and mirror. `InvariantMap/Order.lean` is
byte-identical to the approved `1ec9460` (`git diff 1ec9460 HEAD -- …Order.lean` is empty), and so
is the `thm:exists-tateTrivial-units-subgroup` node. `origin/main` (`bdc7e05`) is stale, so
`origin/main...HEAD` also shows lcft-30's hunks; those were approved twice (entries above). Against
local `main`, the merge-base is `b43903c` and `main...HEAD` is exactly lcft-52.

**Gate.** Re-run on `19e2317`: `LOCAL-CFT GATE PASS`. The axiom sweep covers 417 decls, 84 of
which reach `sorryAx`. Anchoring and naming are OK. There are 69 standard-linter notices, all
`declaration uses 'sorry'`. Census 71 ≤ baseline 71. `generate.py` reproduces the committed
`SUMMARY.md` byte-identically. A scratch `#print axioms` (in `/tmp`, not committed) gives
`[propext, Classical.choice, Quot.sound]` for `exists_tateTrivial_unitsSubgroup`,
`tateTrivial_of_isComplete_filtration` and (from the merged side) `unitsShortComplex_shortExact`.

**Faithfulness, stack, copying, genuineness.** Unchanged, because no lcft-52 Lean moved. The pinned
statement still matches the node: an open, finite-index, `Gal(L/K)`-stable `Subrepresentation` of
`integerUnitsRep K L` with CFT_clean's `TateTrivial` (every subgroup, every `q ∈ ℤ`). The hard
proof is real (normal-basis lattice, `N = 3k+1`, graded pieces `≅ Ind_G(𝒪[K]/ϖ)`). There are no
sorried helpers, and the `\leanok` is earned. The merge brought in no conflict edits to lcft-30's
decls.

**Debt.**
- Added: none. Removed: none. `annotations.json` is unchanged since `ae57a8b`.
- **Net delta vs `main@b43903c`: strict 0 → 0, soft 5 → 10 (+5, all `InvariantMap.Order`).**
  These are the same five sites as at `1ec9460`: four idiomatic `convert` closers
  (`removable:false`), and one removable `Rep.mkIso` `change` with the verified `hsq` + `simp only`
  fix.
- Frontier: **72 → 71** (−1, `InvariantMap.Order` 5 → 4).

**Merge note.** Local `main` has moved to `3d46076` (lcft-51 landed: `GroupCohomology.OrderBound`
1 → 0, census 71, soft 5). `git merge-tree HEAD main` auto-merges every Lean file and
`content.tex`. The only conflicts are `TechDebt.md` (keep both sides' Part III entries) and
`dashboard/SUMMARY.md` (regenerate). The expected merged census is **70**
(`InvariantMap.Order` 4, `OrderBound` 0), with soft 10. This is the fourth re-review of an
unchanged lcft-52 proof. Land it at the next merge slot rather than re-merging again.

### 2026-10-30 — task lcft-16-layer-coeff-iso (review; verdict request_changes)

**Scope.** Worker commit `a7335bb` on a branch of `main` = `872c9e9` (`origin/main` = merge-base,
no drift). Touches `Foundations/Layers.lean`, the `thm:layer-coeff-iso` node (now `\leanok`,
statement and new proof env), the task file, the baseline (80 → 77) and `SUMMARY.md`.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. The axiom sweep scanned 330 decls (89
reach `sorryAx`; none of the new or filled ones), anchoring OK, naming OK, 74 standard-linter
notices (all `declaration uses 'sorry'`). Regenerating the dashboard leaves no diff.

**Faithfulness.** No pinned signature was edited; only the three `IsIso` `sorry`s were replaced.
The new helpers are faithful and anchored in `thm:layer-coeff-iso`. `isIso_map_of_mulEquiv`
(group iso + bijective `Rep` morphism ⇒ `IsIso (map e φ n)`) is a genuine Mathlib-shaped lemma
proved from `mapIso`. `bijective_layerCoeffUnitsHom` and `bijective_quotientUnitsHom` state exactly
"`F_Vˣ ↪ C_K^V` / `F_Uˣ ↪ C_K^U` is bijective". All three proofs are real, with no over-strong import
and no smuggled hypothesis. The stack is right: CFT_clean `layerCoeff`/`Rep.quotientToInvariants`
coefficients, mapped into Mathlib `groupCohomology` of the finite Galois groups exactly as the node
says. Nothing was copied and there is no Lubin–Tate content.

**Why request_changes (quality).** The surjectivity argument "a `V`-fixed unit of `Kˢᵉᵖ` and its
inverse lie in `F_V`" is pasted verbatim into both `bijective_*` lemmas, and it is also a copy of
the one already in `unitsRepInvariantsEquivFixedField` (the task text pointed at that decl for
reuse). That is three copies of a 14-line block. The reviewer verified a refactor in a scratch file
against `a7335bb`. A one-term lemma `exists_units_fixedField_eq (H) (v) (hv : ∀ σ ∈ H, σ v = v) :
∃ w : (fixedField H)ˣ, ↑↑w = v` shrinks each surjectivity branch to four lines. Optional: retire
the two new `change`s (recipe in the mirror's open-items list).

**Debt.** Added: 3 soft (`Foundations.Layers::change::_root_.groupCohomology.isIso_map_of_mulEquiv`
×2, `…::convert::…isIso_map_of_mulEquiv` ×1), annotated in `annotations.json`. Removed: none.
**Net delta: strict 0 → 0, soft 4 → 7.** Frontier **80 → 77** (−3, Foundations.Layers 5 → 2; the
remaining two are `layerCohH2UnitsIso_inf/_res`, node `thm:layer-coeff-iso-inf-res`, another task).

**Where the difficulty lies (the `convert`).** `mapIso e.symm φe he n` has `.hom = map e.symm.symm
(ofHom ⟨φe, _⟩) n`. `e.symm.symm.toMonoidHom` is defeq but not syntactically `e.toMonoidHom`, so
`rw [map_congr …]` cannot find the pattern, and `convert … using 1` + `map_congr rfl (by ext; rfl)`
is the shortest closure found. A Mathlib lemma `groupCohomology.isIso_map_of_bijective` (a
`MulEquiv` group map plus a bijective `Rep` hom gives `IsIso`) is the natural upstream home and
would retire it.

### 2026-10-30 — task lcft-16-layer-coeff-iso, revision (review; verdict approve)

**Scope.** Worker revision commit `b69f87a` on top of `a7335bb` + the first review's ledger commit
`f9856a3` (`origin/main` = `872c9e9` = merge-base, no drift). Touches only
`Foundations/Layers.lean`, the `\lean{}` list of `thm:layer-coeff-iso`, the task file,
`SUMMARY.md`, `annotations.json` and this file.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. The axiom sweep scanned 331 decls (one
more than turn 1, the new `exists_units_fixedField_eq`); 89 reach `sorryAx`, none of the new or
filled ones. Anchoring and naming are OK. Regenerating the dashboard leaves no diff.

**The first review's findings are addressed.**
1. *Three copies of the fixed-unit argument* → retired. The new
   `SeparableClosure.exists_units_fixedField_eq (H) (v) (hv : ∀ σ ∈ H, σ v = v) :
   ∃ w : (fixedField H)ˣ, ↑↑w = v` is a one-term proof. It is anchored in `thm:layer-coeff-iso`,
   placed directly above its first user, and used by `bijective_layerCoeffUnitsHom`,
   `bijective_quotientUnitsHom` and the body of `unitsRepInvariantsEquivFixedField`. The pinned
   signature of `unitsRepInvariantsEquivFixedField` is unchanged; only its body changed.
2. *Optional: the two soft `change`s in `isIso_map_of_mulEquiv`* → retired, using the recipe the
   reviewer measured in turn 1.

**Faithfulness and stack.** These are unchanged from turn 1 and re-checked against the node text.
The three bridges keep their pinned types. Each `IsIso` is now discharged by
`isIso_map_of_mulEquiv` from the real group isomorphism and the bijective explicit coefficient
inclusion, so nothing is assumed. The coefficients come from CFT_clean's `layerCoeff` and
`Rep.quotientToInvariants`. Nothing was copied, and there is no Lubin–Tate content.

**Process note.** The worker edited this reviewer-owned ledger in `b69f87a`. It deleted the two
retired `change` items from the mirror, updated the soft count and extended the "fixed units"
lesson. The edits are accurate, and the reviewer checked them and kept them. Next time, leave
`TechDebt.md` to the reviewer; workers may edit `annotations.json` only.

**Debt.** Removed: 2 soft (`Foundations.Layers::change::_root_.groupCohomology.isIso_map_of_mulEquiv`
×2; their annotation was dropped). Added: 0 in this revision. **Net delta for the revision: soft
7 → 5.** **Net delta for the whole task vs `main`: strict 0 → 0, soft 4 → 5** (+1, the annotated
`convert` in `isIso_map_of_mulEquiv`). Frontier **80 → 77** (−3). The two remaining
Foundations.Layers sorries are `layerCohH2UnitsIso_inf/_res` (node `thm:layer-coeff-iso-inf-res`,
another task).

**Lesson learnt (debt removed).** The two `change`s restated a `Rep.hom_comm_apply` goal so that
`MulEquiv.apply_symm_apply` could fire under `(Rep.res e A).ρ`. They were replaced by
`have hx := Rep.hom_comm_apply φ (e.symm h) x; simp only [Rep.res_obj_ρ, MonoidHom.coe_comp,
Function.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hx; exact hx`.
`simpa only … using hx` does not work here: the `LinearEquiv.ofBijective` coercion in the goal
stays folded, and the final `exact` closes it by defeq. This is recorded in Part II
("`Rep.res` actions unfold through `Rep.res_obj_ρ`").

**Where the difficulty lies (the remaining `convert`).** This is unchanged from turn 1:
`(mapIso e.symm φe he n).hom` is `map e.symm.symm … n`, and `e.symm.symm.toMonoidHom` is only
defeq to `e.toMonoidHom`, so a `rw` cannot match it. The upstream fix is filed as Part IV M4.

### 2026-10-30 — task lcft-16-layer-coeff-iso, re-review after the merge of `main` (verdict approve)

**Scope.** Worker merge commit `2f30096` merges `main` = `b43903c` (after `lcft-30-valuation-ses`)
into the approved revision `b69f87a` + ledger commit `b3cbb34`. Against `main` the branch still
touches only `Foundations/Layers.lean`, the `thm:layer-coeff-iso` node, the task file, the baseline
(72 → 69), `SUMMARY.md`, `annotations.json` (the `convert` key) and this file. No Lean file other
than `Foundations/Layers.lean` differs from `main`, so the merge brought in no unreviewed code.

**Gate.** Re-run by the reviewer on `2f30096`: `LOCAL-CFT GATE PASS`. The axiom sweep scanned 349
decls, 82 reach `sorryAx`, none of them lcft-16's. Anchoring and naming are OK, with 67
standard-linter notices. Regenerating the dashboard leaves no diff.

**Faithfulness, stack, copying, genuineness.** Unchanged since the turn-2 approval and re-checked.
The three bridge isos keep their pinned types, each `IsIso` comes from the real group iso plus a
bijective explicit coefficient inclusion, the coefficients are CFT_clean's
`layerCoeff`/`Rep.quotientToInvariants`, and nothing was copied.

**Correction (the `convert` difficulty note was wrong).** Turns 1 and 2 said the `convert` in
`isIso_map_of_mulEquiv` had no local replacement. That is false. In a scratch file at `2f30096`,
`exact (groupCohomology.mapIso e.symm φe he n).isIso_hom` closes the goal instantly and is
axiom-clean. `exact` unifies `e.symm.symm.toMonoidHom` with `e.toMonoidHom` and the rebuilt
`ofHom ⟨φe.toLinearMap, _⟩` with `φ` by defeq. Only `rw` needed syntactic equality. The item stays
open as a measured worker follow-up, like the two `GroupCohomology.Galois` `change`s. It is soft,
the turn-2 approval already accepted it, and the reviewer's write scope excludes Lean. The mirror,
the Part II lesson, M4 and the annotation have been updated.

**Debt.** Added: 0. Removed: 0. **Net delta of this re-review: strict 0 → 0, soft 6 → 6.** For the
whole task against `main`: strict 0 → 0, soft 5 → 6 (+1, the `convert`, now with a verified
replacement). Frontier **72 → 69** (−3, Foundations.Layers 5 → 2).

### 2026-10-30 — task lcft-16-layer-coeff-iso, re-review after the merge of `main` through lcft-51 (verdict approve)

**Scope.** Worker merge commit `9612557` merges local `main` = `3d46076` (after
`lcft-51-card-h2-dvd-abstract`) into the approved branch `2f30096` + ledger commit `713519c`.
`origin/main` (`bdc7e05`) is stale, so the review diffed against local `main`. Against `main` the
branch still touches only `Foundations/Layers.lean`, the `thm:layer-coeff-iso` node, the task file,
the baseline (71 → 68), `SUMMARY.md`, `annotations.json` (the `convert` key) and this file. The
merge itself only brought in `main`'s already-reviewed lcft-51 content (`GroupCohomology/OrderBound.lean`,
its task file, its blueprint `\leanok`, its ledger entries), so there is no unreviewed code. There are
no conflict markers in this file or in `annotations.json` (valid JSON).

**Gate.** Re-run by the reviewer on `9612557`: `LOCAL-CFT GATE PASS`. The axiom sweep scanned 364
decls, 81 reach `sorryAx`, none of them lcft-16's. Anchoring and naming are OK, with 66
standard-linter notices (all `declaration uses 'sorry'`). Regenerating the dashboard leaves no diff,
and the mirror table matches `SUMMARY.md` (68 sorries / 11 files; strict 0; soft 6 = Layers 4 ·
Galois 2).

**Faithfulness, stack, copying, genuineness.** `Foundations/Layers.lean` is byte-identical to the
approved `2f30096` version, so these checks are unchanged. The three bridge isos keep their pinned
types. Each `IsIso` comes from `isIso_map_of_mulEquiv` applied to the real group iso and the
bijective explicit coefficient inclusion. The coefficients are CFT_clean's
`layerCoeff`/`Rep.quotientToInvariants`, and nothing was copied.

**Debt.** Added: 0. Removed: 0. **Net delta of this re-review: strict 0 → 0, soft 6 → 6.** For the
whole task against `main`: strict 0 → 0, soft 5 → 6 (+1, the annotated `convert` in
`isIso_map_of_mulEquiv`, which has a measured `exact` replacement and remains open as a worker
follow-up). Frontier **71 → 68** (−3, Foundations.Layers 5 → 2).

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract (review; verdict approve)

**Scope.** Worker commit `902eb1a`, on top of `6aea136`. The review diffed against the merge base
because `origin/main` is stale and local `main` has moved on to `lcft-14`. Changes: a proof of
`groupCohomology.natCard_H2_dvd_of_cyclic_layers`, plus two private sorry-free helpers
(`natCard_dvd_of_exact`, `resSubgroupOfIso`) and one private lemma (`natCard_H2_dvd_of_isPGroup`).
Also `\leanok` on `thm:card-h2-dvd-abstract` (statement and proof), the baseline, the dashboard
and the task notes. **No signature changed.** Gate re-run by the reviewer: `LOCAL-CFT GATE PASS`
(296 decls swept, 128 reach `sorryAx`). Frontier: **98 → 97** on the branch (92 after merging with
`lcft-14`).

**Checks.**
- *Statement.* The statement was re-read against the node. (i) is stated for every subgroup;
  that is equivalent to the node's "every `N ⊴ H ≤ G`" (take `H = N`). (ii) uses `N ≤ H`, relative
  normality `(N.subgroupOf H).Normal`, cyclic `H ⧸ N`, and `Nat.card H²(H/N, A^N) ∣ N.relIndex H`.
  The conclusion uses `Nat.card`, so it also gives finiteness: `Nat.card = 0` would force
  `|G| = 0`. The statement is faithful.
- *Axioms.* A scratch `#print axioms` (not committed) gives `propext`/`Classical.choice`/
  `Quot.sound`, so the `\leanok` is earned.
- *Route.* The proof follows the blueprint sketch: Sylow reduction via cor∘res, then a normal
  index-`p` subgroup and degree-2 inf-res, by induction. Every imported fact is a general
  CFT_clean/Mathlib lemma, and nothing is assumed. The private helpers are sorry-free, so no
  anchoring is needed.
- *Stack.* This is an abstract finite-group lemma on Mathlib `groupCohomology` plus CFT_clean
  `TateCohomology`, as the scaffold pinned it. That stack is appropriate here. No kbuzzard text
  and no Lubin–Tate.
- *Linter.* `lake env lean` on the module reports no warnings at all.

**Dashboard at review:** branch regenerated, byte-identical to the committed copy. The mirror is
re-synced to the post-merge projection (see its header). **Debt added:** none, strict or soft.
**Debt removed:** none. **Net delta:** strict 0 → 0, soft 0 → 0 (the two soft `change`s from
`lcft-14` are untouched). `annotations.json` is unchanged in content: it is `main`'s, carried so
that the merge is clean.

**Untracked nits (info, not blocking; for the next person to touch `OrderBound.lean`).**
1. The `classical` at the start of `natCard_H2_dvd_of_cyclic_layers` is unused. The reviewer
   checked that a copy without it compiles.
2. There is a double blank line after `resSubgroupOfIso`.
3. The `hfg` step (`congrArg (x ∈ ·)` + `eq_iff_iff`) could be shortened by mapping the
   `LinearMap.range = ker` equality through `Submodule.toAddSubgroup`.

**Lesson.** The task brief warned that cor∘res might be missing. It was not: CFT_clean's
`TateCohomology/Sylow.lean` has the whole Sylow-reduction toolkit (Part II, "Finite-group
cohomology counting"). Next time, grep `CFT/RepresentationTheory/Homological/TateCohomology/`
before planning an anchored helper.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, re-review after merging `main` (verdict approve)

**Scope.** Branch head `cd1deda`: the worker's `902eb1a`, the first review's ledger commit
`da31d95`, and a merge of `main` through `lcft-14`. The Lean, blueprint and task diffs against the
merge base are the same as in the first review. The merge brought in no new code on this branch.
Gate re-run: `LOCAL-CFT GATE PASS` (299 decls swept, 116 reach `sorryAx`; 89 standard-linter
notices, all `declaration uses 'sorry'`). A fresh scratch `#print axioms
groupCohomology.natCard_H2_dvd_of_cyclic_layers` gives `[propext, Classical.choice, Quot.sound]`,
and `lake env lean` on `OrderBound.lean` reports no warnings.

**Checks.** The statement was re-read against `thm:card-h2-dvd-abstract` and is still faithful
(same analysis as the first review). The proof route and its CFT_clean lemmas were re-confirmed.
The whole proof is new text; nothing is copied from kbuzzard and there is no Lubin–Tate. The diff
adds no tracked marker: no `set_option`, `erw`, `change`/`convert`, flag or seam.

**Dashboard / merge note.** `origin/main` is 4 commits ahead (`lcft-33`). A trial `git merge-tree`
conflicts only on `TechDebt.md` and `dashboard/SUMMARY.md`, both generated or ledger files. Both
sides lowered `scripts/.sorry-baseline` 93 → 92, so it merges cleanly but is stale by one. After
merging, regenerate the dashboard and run `sorry_census.py --set-baseline` (expected 91). Keep both
ledger log entries (lcft-33's and this one) when resolving.

**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 2 → 2 (the
`lcft-14` `change`s in `Foundations.Layers` are untouched). `annotations.json` is unchanged.

**Further untracked nits** (info; to fold into the next touch of `OrderBound.lean`, together with
the three from the first review):
4. In `natCard_H2_dvd_of_isPGroup`, the body after `| _ m ih =>` is not indented. Mathlib style
   indents the alternative's body, or uses `induction' … with m ih`.
5. `set Bp := … with hBp`: `hBp` is never used, so drop the `with`.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, third review after the worker's merge of `main` (verdict approve)

**Scope.** Branch head `fb7bcba`, which merges `origin/main` (`0583c5b`, through `lcft-33`) into the
branch. The merge base is now `origin/main` itself, so `git diff origin/main...HEAD` is exactly
this task. The Lean, blueprint and task-file content is the same as at `902eb1a`. The merge
resolved `TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline` (→ 91) as the
second review asked. Gate re-run by the reviewer: `LOCAL-CFT GATE PASS` (300 decls swept, 115
reach `sorryAx`; census 91 ≤ baseline 91; dashboard fresh; 88 standard-linter notices, all
`declaration uses 'sorry'`). A fresh scratch `#print axioms
groupCohomology.natCard_H2_dvd_of_cyclic_layers` gives `[propext, Classical.choice, Quot.sound]`,
and `lake env lean` on `OrderBound.lean` prints no warnings.

**Checks.** The statement was re-read against `thm:card-h2-dvd-abstract` and is unchanged from
the scaffold. It is faithful: (i) is stated for all subgroups, which is equivalent to the node's
form; (ii) is relative normality plus cyclic quotient plus `Nat.card H² ∣ relIndex`; and the
`Nat.card` conclusion gives finiteness. The stack is Mathlib `groupCohomology` plus CFT_clean
`TateCohomology` (Sylow, cor∘res, degree-`n` inf-res), as pinned for this abstract finite-group
node. The proof text is new: no copying, no Lubin–Tate. The private helpers are sorry-free.

**Frontier:** 92 → 91 against the current `origin/main`. **Debt added:** none. **Debt
removed:** none. **Net delta:** strict 0 → 0, soft 2 → 2. `annotations.json` is unchanged and
matches `main`.

**Correction to nit 4 above.** Do not switch to `induction'`. Mathlib now discourages it. The fix
is to indent the body under `| _ m ih =>`. The five nits stay info-level and untracked; fold them
into the next edit of `OrderBound.lean`.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, fourth review after the worker's merge of `main` through lcft-11 (verdict approve)

**Scope.** Branch head `993fcec`, which merges `main` through `lcft-11` (`414f44a`) into the
branch. `origin/main` (`0583c5b`) is stale. Local `main` has since moved on to `lcft-50`
(`fa5823d`, baseline 85). So the review diffed `main...HEAD`, whose merge base is `414f44a`. The
OrderBound Lean, the blueprint `\leanok` pair and the task-file content are byte-for-byte those of
`902eb1a`. The merge only brought in lcft-11's already-reviewed `Foundations.Basic` work. Gate
re-run by the reviewer: `LOCAL-CFT GATE PASS` (311 decls swept, 98 reach `sorryAx`; census 86 ≤
baseline 86; 83 standard-linter notices, all `declaration uses 'sorry'`). A fresh scratch
`#print axioms groupCohomology.natCard_H2_dvd_of_cyclic_layers` gives
`[propext, Classical.choice, Quot.sound]`. `lake env lean` on `OrderBound.lean` prints no
warnings. `dashboard/generate.py` re-run leaves the committed `SUMMARY.md` unchanged.

**Checks.** Everything is unchanged from the third review. The statement is faithful to
`thm:card-h2-dvd-abstract`. The stack is Mathlib `groupCohomology` plus CFT_clean
`TateCohomology` Sylow/cor∘res/inf-res, the right stack for this abstract finite-group node.
The proof text is new, with no kbuzzard text and no Lubin–Tate. The proof is genuine: every
imported fact is a general, sorry-free lemma. No tracked marker was added.

**Merge note.** A trial `git merge-tree main HEAD` conflicts only on `TechDebt.md`,
`dashboard/SUMMARY.md` and `scripts/.sorry-baseline`. These are the ledger and generated
files: `main` has 85 after lcft-50 and the branch has 86. Resolve by keeping both sides' log
entries, then regenerating the dashboard and running `sorry_census.py --set-baseline`
(expected **84**). No Lean file conflicts.

**Frontier:** −1 against the merge base (87 → 86); −1 against current `main` once merged
(85 → 84). **Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft
2 → 2 (lcft-14's `change`s in `Foundations.Layers`). `annotations.json` is unchanged and
matches `main`.

**Nits 1–5 still open** (info, untracked): the unused `classical`, the double blank line, the
`hfg` shortening, the unindented `| _ m ih =>` body and the unused `with hBp`. They are
cosmetic and do not block. They are restated as review comments so the next edit of
`OrderBound.lean` folds them in.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, fifth review after the worker's merge of `main` through lcft-50 (verdict approve)

**Scope.** Branch head `80f350d`. It merges local `main` (`fa5823d`, through lcft-50) into the
branch, as the fourth review's merge note asked. `origin/main` is still stale, so the review
diffed `main...HEAD`, whose merge base is now `fa5823d` itself. The diff against `main` is exactly
this task: `GroupCohomology/OrderBound.lean` (the proof plus three private sorry-free helpers and
two new CFT_clean imports, `TateCohomology.InflationRestriction` and `TateCohomology.Sylow`), the
`\leanok` pair on `thm:card-h2-dvd-abstract`, the baseline 85 → 84, the dashboard, the task file
and this ledger. **No signature changed.** The OrderBound Lean is byte-for-byte that of `902eb1a`.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (323 decls swept, 96 reach `sorryAx`;
census 84 ≤ baseline 84; every sorry anchored; no umbrella namespace; 81 standard-linter notices,
all `declaration uses 'sorry'`). A fresh scratch `#print axioms
groupCohomology.natCard_H2_dvd_of_cyclic_layers` (not committed) gives
`[propext, Classical.choice, Quot.sound]`. `lake build` of the module prints no warnings from
`OrderBound.lean`. The only warnings are CFT_clean's own unused-simp-arg notices in
`CompleteResolutionTateBridge.lean`, which are upstream and not ours.

**Checks.** All unchanged from the fourth review. The statement is faithful to the node. (i) is
stated for every subgroup, which is equivalent to the node's form with `H = N`. (ii) is relative
normality plus cyclic `H ⧸ N` plus `Nat.card H²(H/N, A^N) ∣ relIndex`. The `Nat.card` conclusion
gives finiteness. The stack is Mathlib `groupCohomology` plus CFT_clean `TateCohomology`, which is
right for this abstract finite-group node. The proof text is new: no kbuzzard text, no Lubin–Tate.
The proof is genuine, since every imported fact is a general sorry-free lemma and nothing is
assumed. The diff adds no tracked marker.

**Frontier:** 85 → 84 against `main` (−1). **Debt added:** none. **Debt removed:** none. **Net
delta:** strict 0 → 0. Soft stays 3 → 3: lcft-14's two `change`s in `Foundations.Layers` and
lcft-50's one in `GroupCohomology.Galois`, all already annotated. `annotations.json` is unchanged
and matches `main`.

**Nits 1–5 still open** (info, untracked, non-blocking): the unused `classical`, the double blank
line after `resSubgroupOfIso`, the `hfg` shortening via `Submodule.toAddSubgroup`, the unindented
`| _ m ih =>` body, and the unused `with hBp`. Fold them into the next edit of `OrderBound.lean`.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, sixth review after the worker's merge of `main` through lcft-34 (verdict approve)

**Scope.** Branch head `e15d210`. It merges `main` at `7ee9c9e` (through lcft-34) into the branch.
`origin/main` is that same commit, so `git diff origin/main...HEAD` is exactly this task:
`GroupCohomology/OrderBound.lean`, the `\leanok` pair on `thm:card-h2-dvd-abstract`, the baseline
84 → 83, the dashboard, the task file and this ledger. `git diff 902eb1a HEAD` on
`OrderBound.lean` is empty, so the Lean is still the worker's original text. **No signature
changed.**

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (329 decls swept, 95 reach `sorryAx`;
census 83 ≤ baseline 83; every sorry anchored; no umbrella namespace; 80 standard-linter notices,
all `declaration uses 'sorry'`). A fresh scratch `#print axioms
groupCohomology.natCard_H2_dvd_of_cyclic_layers` (not committed) gives
`[propext, Classical.choice, Quot.sound]`. `lake env lean` on `OrderBound.lean` prints no
warnings. `dashboard/generate.py` re-run leaves the committed `SUMMARY.md` unchanged.

**Checks.** All unchanged from the fifth review. The statement is faithful to the node: (i) for
all subgroups, which is equivalent to the node's form; (ii) relative normality plus cyclic
`H ⧸ N` plus `Nat.card H² ∣ relIndex`; the `Nat.card` conclusion gives finiteness. The stack is
Mathlib `groupCohomology` plus CFT_clean `TateCohomology` (Sylow, cor∘res, degree-`n` inf-res),
which is right for this abstract finite-group node. The proof text is new: no copying, no
Lubin–Tate. The proof is genuine, with no assumption smuggled into the private helpers. No tracked
marker was added.

**Merge note (local `main` moved again).** Local `main` is 14 commits ahead (`c07fa13`, through
lcft-15, baseline 83). A trial `git merge-tree main HEAD` conflicts only on `TechDebt.md`.
`dashboard/SUMMARY.md` and `scripts/.sorry-baseline` auto-merge, **but both come out stale**. Both
sides independently went 84 → 83, with the same "83 sorries across 13 files" line, so the
textual merge keeps 83/13. The true merged census is **82** across 12 files, because lcft-15
clears `Foundations.GaloisUnitsMap` and this task clears `GroupCohomology.OrderBound`. After
merging, keep both ledger log entries, then run `python3 dashboard/generate.py` and
`sorry_census.py --set-baseline` (expected **82**), or the gate's dashboard-freshness check fails.

**Frontier:** 84 → 83 against `origin/main` (−1). **Debt added:** none. **Debt removed:** none.
**Net delta:** strict 0 → 0, soft 3 → 3 (lcft-14's two `change`s in `Foundations.Layers`,
lcft-50's one in `GroupCohomology.Galois`, all annotated). `annotations.json` is unchanged and
matches `main`.

**Nits 1–5 still open** (info, untracked, non-blocking): the unused `classical`, the double blank
line after `resSubgroupOfIso`, the `hfg` shortening via `Submodule.toAddSubgroup`, the unindented
`| _ m ih =>` body and the unused `with hBp`. Fold them into the next edit of `OrderBound.lean`.
They are deliberately not a re-open: the Lean has been stable across six reviews, and re-opening
only to fix whitespace would cost another merge cycle against a fast-moving `main`.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, seventh review after the worker's merge of `main` through lcft-15 (verdict approve)

**Scope.** Branch head `4370aec`. It merges `main` at `c07fa13` (through lcft-15) into the branch.
`origin/main` is stale (`7ee9c9e`), so `git diff origin/main...HEAD` also shows lcft-15's
`GaloisUnitsMap` proof. The real contribution is `git diff main...HEAD` from the merge base
`c07fa13`: `GroupCohomology/OrderBound.lean`, the `\leanok` pair on `thm:card-h2-dvd-abstract`,
the baseline, the dashboard, the task file and this ledger. `git diff 902eb1a HEAD` on
`OrderBound.lean` is empty, so the Lean is still the worker's original text. **No signature
changed.** The worker resolved the merge as the sixth review asked. Both ledgers' log entries
are kept, the dashboard was regenerated, and the baseline went to **82** (12 files), not to the
stale textual 83/13.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (331 decls swept, 94 reach `sorryAx`;
census 82 ≤ baseline 82; every sorry anchored; no umbrella namespace; 79 standard-linter notices,
all `declaration uses 'sorry'`). `dashboard/generate.py` re-run leaves the committed `SUMMARY.md`
unchanged, and the mirror table above matches it (82/12; strict 0; soft 3 in 2 files).

**Checks.** Unchanged from the sixth review. The statement matches the node. (i) quantifies over
all subgroups, which is equivalent to the node's form. (ii) asks for relative normality, cyclic
`H ⧸ N` and `Nat.card H² ∣ relIndex`. The `Nat.card` conclusion gives finiteness. The stack is
Mathlib `groupCohomology` plus CFT_clean `TateCohomology` (Sylow, cor∘res, degree-2 inf-res),
which is right for this abstract finite-group node. The proof is new text, with no copying and no
Lubin–Tate. It is genuine: the private helpers are sorry-free and assume nothing the statement
does not give. No tracked marker was added.

**Merge note (local `main` moved again).** Local `main` is now at `872c9e9` (lcft-13 merged,
baseline 80, `Foundations.Layers` 8 → 5, soft `change`/`convert` 3 → 4 with
`Foundations.Layers::convert::isDiscrete_unitsRep`). A trial `git merge-tree main HEAD` conflicts
only on `TechDebt.md`, `dashboard/SUMMARY.md` and `scripts/.sorry-baseline`. No Lean conflict.
The true merged census is **79**: main's 80 − 1, because `GroupCohomology.OrderBound` clears.
Twelve files carry sorries. After merging, keep both ledgers' log entries and main's Part II
`Additive`/`Rep` field note. Keep main's soft-debt list with this branch's `OrderBound` section.
Then run `python3 dashboard/generate.py` and `sorry_census.py --set-baseline` (expected 79).

**Frontier:** 83 → 82 against the merge base `c07fa13` (−1). **Debt added:** none. **Debt
removed:** none. **Net delta:** strict 0 → 0, soft 3 → 3. The three soft items are lcft-14's two
`change`s in `Foundations.Layers` and lcft-50's one in `GroupCohomology.Galois`, all annotated.
`annotations.json` is unchanged and matches the merge base.

**Nits 1–5 still open** (info, untracked, non-blocking): the unused `classical`, the double blank
line after `resSubgroupOfIso`, the `hfg` shortening via `Submodule.toAddSubgroup`, the unindented
`| _ m ih =>` body and the unused `with hBp`. Fold them into the next edit of `OrderBound.lean`.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, eighth review after the worker's merge of `main` through lcft-13 (verdict approve)

**Scope.** Branch head `360a446`. It merges `main` at `872c9e9` (through lcft-13) into the branch.
`origin/main` is that same commit and is the merge base, so `git diff origin/main...HEAD` is
exactly this task: `GroupCohomology/OrderBound.lean` (proof plus three private sorry-free helpers
and the two CFT_clean imports `TateCohomology.InflationRestriction` and `TateCohomology.Sylow`),
the `\leanok` pair on `thm:card-h2-dvd-abstract`, the baseline 80 → 79, the dashboard, the task
file and this ledger. `git diff 902eb1a HEAD` on `OrderBound.lean` is empty, so the Lean is still
the worker's original text. **No signature changed.** The worker resolved the merge as the seventh
review asked. Both ledgers' log entries are kept, main's Part II notes and soft-debt list
(including lcft-13's `isDiscrete_unitsRep` `convert`) are kept, the dashboard was regenerated and
the baseline went to **79** (12 files).

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (339 decls swept, 91 reach `sorryAx`;
census 79 ≤ baseline 79; every sorry anchored; no umbrella namespace; 76 standard-linter notices,
all `declaration uses 'sorry'`). `dashboard/generate.py` re-run leaves the committed `SUMMARY.md`
byte-identical, and the mirror table above matches it (79/12; strict 0; soft 4 in 2 files:
Foundations.Layers 3 · GroupCohomology.Galois 1).

**Checks.** Unchanged from the seventh review. The statement was re-read against the node and
matches it. (i) quantifies over all subgroups, which is equivalent to the node's form (take
`H = N`). (ii) asks for relative normality, cyclic `H ⧸ N` and `Nat.card H²(H/N, A^N) ∣ relIndex`.
The `Nat.card` conclusion gives finiteness. The stack is Mathlib `groupCohomology` plus CFT_clean
`TateCohomology` (Sylow, cor∘res, degree-2 inf-res), as pinned for this abstract finite-group
node. The proof is new text, with no kbuzzard text and no Lubin–Tate. It is genuine: the private
helpers are sorry-free and assume nothing the statement does not give, and the gate's axiom sweep
confirms the decl is axiom-clean. No tracked marker was added.

**Frontier:** 80 → 79 against `origin/main` (−1). **Debt added:** none. **Debt removed:** none.
**Net delta:** strict 0 → 0, soft 4 → 4 (lcft-14's two `change`s and lcft-13's `convert` in
`Foundations.Layers`, lcft-50's `change` in `GroupCohomology.Galois`, all annotated).
`annotations.json` is unchanged and matches `main`.

**Nits 1–5 still open** (info, untracked, non-blocking): the unused `classical`, the double blank
line after `resSubgroupOfIso`, the `hfg` shortening via `Submodule.toAddSubgroup`, the unindented
`| _ m ih =>` body and the unused `with hBp`. Fold them into the next edit of `OrderBound.lean`.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, merge of `main` through lcft-10 (worker)

Local `main` moved to `eb04a75` (lcft-10 landed, Foundations.Basic 10 → 6, baseline 76) before
lcft-51 landed. Conflicts were only in `TechDebt.md`, `dashboard/SUMMARY.md` and
`scripts/.sorry-baseline`; `content.tex` auto-merged and no Lean file conflicted. Resolution:
`sorry_census.py --set-baseline` gives **75** (= 76 − 1, GroupCohomology.OrderBound clears; 12
files), dashboard regenerated, all log entries kept (lcft-10's first, as it landed first), mirror
table re-synced, linter-notice list merged from both sides. `OrderBound.lean` is unchanged from
`902eb1a`.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, ninth review after the worker's merge of `main` through lcft-10 (verdict approve)

**Scope.** Branch head `9f3674a`. It merges `main` at `eb04a75` (through lcft-10) into the branch.
`origin/main` in this worktree is stale (`872c9e9`), so `git diff origin/main...HEAD` also shows
lcft-10's already-reviewed `Foundations/Basic.lean` work. The real task diff is
`git diff eb04a75 HEAD`: `GroupCohomology/OrderBound.lean`, the `\leanok` pair on
`thm:card-h2-dvd-abstract`, the baseline 76 → 75, the dashboard, the task file and this ledger.
`git diff 902eb1a HEAD` on `OrderBound.lean` is empty, so the Lean is still the worker's original
text and **no signature changed**.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (351 decls swept, 87 reach `sorryAx`;
every sorry anchored; no umbrella namespace; 72 standard-linter notices, all
`declaration uses 'sorry'`). `dashboard/generate.py` re-run leaves `SUMMARY.md` byte-identical.
The mirror table matches it (75/12; strict 0; soft 4 in 2 files).

**Checks.** Unchanged from the eighth review. The statement still matches
`thm:card-h2-dvd-abstract`. The stack is Mathlib `groupCohomology` plus CFT_clean
`TateCohomology`, as pinned for this abstract finite-group node. There is no copied text and no
Lubin–Tate. The proof is genuine and axiom-clean, and no tracked marker was added.

**Merge note for the orchestrator.** Local `main` has since moved to `bdc7e05` (lcft-32 landed,
GroupCohomology.Galois 1 → 0, baseline still 75). `git merge-tree main HEAD` conflicts only in
`TechDebt.md` and `dashboard/SUMMARY.md`. The Lean, `content.tex` and the baseline merge cleanly.
After the merge the true census is **74** (OrderBound 1 → 0 and Galois 1 → 0). The resolution
should re-run `sorry_census.py --set-baseline` (75 → 74), regenerate the dashboard, keep both
ledgers' log entries and re-sync the mirror table. lcft-32's soft-debt changes to the Galois
`change` come from main's side.

**Frontier:** 76 → 75 against `eb04a75` (−1). **Debt added:** none. **Debt removed:** none.
**Net delta:** strict 0 → 0, soft 4 → 4. `annotations.json` is unchanged.

**Nits 1–5 still open** (info, untracked, non-blocking): the unused `classical`, the double blank
line after `resSubgroupOfIso`, the `hfg` shortening via `Submodule.toAddSubgroup`, the unindented
`| _ m ih =>` body and the unused `with hBp`.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract (tenth review, after the lcft-32 merge)

**Scope.** Branch head `9b15ec8`, which merges `main` at `bdc7e05` (lcft-32 landed) into the
branch. `origin/main` = local `main` = `bdc7e05` = merge base, so `git diff origin/main...HEAD` is
exactly this task: `GroupCohomology/OrderBound.lean`, the `\leanok` pair on
`thm:card-h2-dvd-abstract`, the baseline 75 → 74, the dashboard, the task file and this ledger.
`git diff 902eb1a HEAD -- OrderBound.lean` is empty: the Lean is still the worker's original text,
**no signature changed**.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (353 decls swept, 86 reach `sorryAx`;
census 74 ≤ baseline 74; every sorry anchored; no umbrella namespace; 71 standard-linter notices,
all `declaration uses 'sorry'`). A scratch `#print axioms
groupCohomology.natCard_H2_dvd_of_cyclic_layers` gives `[propext, Classical.choice, Quot.sound]`.
`dashboard/generate.py` re-run leaves `SUMMARY.md` byte-identical; the mirror table (re-synced in
the worker's merge commit) matches it: 74 sorries / 11 files, strict 0, soft 5 in 2 files.

**Merge resolution check.** The worker resolved the `TechDebt.md`/`SUMMARY.md` conflicts as the
ninth-review merge note asked: both ledgers' log entries kept, baseline tightened with
`--set-baseline` to 74, dashboard regenerated, mirror table re-synced (lcft-32's two Galois soft
`change`s and the retirement of `mem_unitsInvariants_iff`'s `change` come from main's side).

**Checks.** Unchanged from the ninth review: statement faithful to `thm:card-h2-dvd-abstract`;
stack = Mathlib `groupCohomology` + CFT_clean `TateCohomology` (Sylow cor∘res, degree-2 inf-res),
as pinned for this abstract finite-group node; no copied text, no Lubin–Tate; proof genuine and
axiom-clean; no tracked marker added.

**Frontier:** 75 → 74 against `bdc7e05` (−1; GroupCohomology.OrderBound 1 → 0).
**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 5 → 5.
`annotations.json` unchanged.

**Nits 1–5 still open** (info, untracked, non-blocking) — fold into the next edit of
`OrderBound.lean`: unused `classical`; double blank line after `resSubgroupOfIso`; `hfg` shortening
via `Submodule.toAddSubgroup`; unindented `| _ m ih =>` body; unused `with hBp`.

### 2026-10-30 — task lcft-51-card-h2-dvd-abstract, eleventh review after the worker's merge of `main` through lcft-30 (verdict approve)

**Scope.** Branch head `267974e`, which merges local `main` at `b43903c` (lcft-30 landed:
`UnitsCohomology.Basic` 10 → 7, baseline 72) into the branch. `origin/main` in this worktree is
stale, so `git diff origin/main...HEAD` also shows lcft-30's already-reviewed valuation-SES work.
The real task diff is `git diff main...HEAD` (merge base = `main` = `b43903c`):
`GroupCohomology/OrderBound.lean`, the `\leanok` pair on `thm:card-h2-dvd-abstract`, the baseline
72 → 71, the dashboard, the task file and this ledger. `git diff 902eb1a HEAD -- OrderBound.lean`
is empty: the Lean is still the worker's original text, and **no signature changed**.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (357 decls swept, 84 reach `sorryAx`;
census 71 ≤ baseline 71; every sorry anchored; no umbrella namespace; 69 standard-linter notices,
all `declaration uses 'sorry'`). `dashboard/generate.py` re-run leaves `SUMMARY.md` byte-identical.
The mirror table (re-synced in the worker's merge commit) matches it: 71 sorries in 11 files,
strict 0, soft 5 in 2 files.

**Merge resolution check.** Conflicts were only in the ledger and generated files. Both sides'
log entries are kept. The baseline was tightened with `--set-baseline` to 71 (= 72 − 1,
`GroupCohomology.OrderBound` clears). The mirror's sorry row carries lcft-30's
`UnitsCohomology.Basic 7`. `annotations.json` is byte-identical to `main`'s.

**Checks.** Unchanged from the tenth review. The statement is faithful to
`thm:card-h2-dvd-abstract`. The stack is Mathlib `groupCohomology` plus CFT_clean
`TateCohomology` (Sylow cor∘res, degree-2 inf-res), as pinned for this abstract finite-group
node. There is no copied text and no Lubin–Tate. The proof is genuine and axiom-clean (the gate's
sweep covers it), and no tracked marker was added.

**Frontier:** 72 → 71 against `b43903c` (−1; GroupCohomology.OrderBound 1 → 0).
**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 5 → 5.
`annotations.json` unchanged.

**Housekeeping.** The tenth-review heading was promoted to `##` by mistake. It was demoted to
`###` to match the rest of Part III.

**Nits 1–5 still open** (info, untracked, non-blocking; fold them into the next edit of
`OrderBound.lean`): the unused `classical`, the double blank line after `resSubgroupOfIso`, the
`hfg` shortening via `Submodule.toAddSubgroup`, the unindented `| _ m ih =>` body and the unused
`with hBp`.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-51; verdict approve)

**Scope.** Branch head `dca0745`. It is the worker merge `88d8fc5`, which merges local `main` at
`3d46076` (lcft-51 landed: `GroupCohomology.OrderBound` 1 → 0) into the branch on top of the
approved ledger commit `4b2f46d`, plus a one-line ledger touch (the linter-notice count).
`git diff 4b2f46d HEAD` touches only lcft-51's files (`OrderBound.lean`, the `\leanok` pair on
`thm:card-h2-dvd-abstract`, lcft-51's task file) plus the baseline, dashboard and ledger.
`git diff 1ec9460 HEAD -- InvariantMap/Order.lean` is empty: the lcft-52 Lean is still the approved
revision, and **no signature moved**. `git diff 3d46076 HEAD -- LocalClassFieldTheory blueprint`
is exactly `Order.lean` plus the `thm:exists-tateTrivial-units-subgroup` node. `origin/main` in
this worktree is still stale (`bdc7e05`), so `origin/main...HEAD` also shows the lcft-30 and lcft-51
hunks. Each of those was approved in its own entries above.

**Gate.** The reviewer re-ran it on `dca0745` and got `LOCAL-CFT GATE PASS`. The axiom sweep
covers 432 decls, 83 of which reach `sorryAx`. Anchoring and naming are OK. There are 68
standard-linter notices, all `declaration uses 'sorry'`. Census 70 ≤ baseline 70.
`generate.py` reproduces the committed `SUMMARY.md` byte-identically, and the mirror table at
the top of this file matches it (70 sorries in 11 files; strict 0; soft 10 =
Order 5 · Layers 3 · Galois 2). The working tree is clean after the gate.

**Merge resolution check.** The worker kept both sides' Part III entries. The baseline was
tightened to 70 (= 71 on `3d46076` − 1). `OrderBound.lean` and its blueprint node are
byte-identical to `main@3d46076`. `annotations.json` carries the same eight keys as at `ae57a8b`.

**Faithfulness, stack, copying, genuineness, quality.** These are unchanged from the three earlier
lcft-52 entries, because no lcft-52 Lean moved. `exists_tateTrivial_unitsSubgroup` still matches
`thm:exists-tateTrivial-units-subgroup`: an open, finite-index, `Gal(L/K)`-stable
`Subrepresentation` of `integerUnitsRep K L`, with CFT_clean's `TateTrivial` (every subgroup,
every `q ∈ ℤ`). The proof is the blueprint route (normal-basis lattice, `N = 3k+1`, graded pieces
`≅ Ind_G(𝒪[K]/ϖ)`, `tateTrivial_of_isComplete_filtration`). It has no sorried helpers, and the
gate's axiom sweep confirms it is axiom-clean. The `\leanok` is earned.

**Debt.**
- Added: none. Removed: none. `annotations.json` is unchanged.
- **Net delta vs `main@3d46076`: strict 0 → 0, soft 5 → 10 (+5, all `InvariantMap.Order`).**
  These are the same five sites as at `1ec9460`. Four are idiomatic `convert` closers
  (`removable:false, cause:idiomatic`). One `Rep.mkIso` `change` is removable, with the
  verified `hsq` + `simp only` fix (Part II, "Subquotient compatibilities").
- Frontier: **71 → 70** (−1, `InvariantMap.Order` 5 → 4).

**Merge note.** Local `main` has moved again, to `8c5e8ed`: lcft-20 landed, `Unramified.Basic`
changed, census 69, soft 5. `git merge-tree --write-tree HEAD main` auto-merges every Lean file and
`content.tex`. The only conflicts are in `TechDebt.md` (keep both sides' Part III entries),
`dashboard/SUMMARY.md` (regenerate) and `scripts/.sorry-baseline`. The expected merged census is
**68** (69 − 1), with soft 10. This is the fifth review of an unchanged lcft-52 proof. **Land it at
the next merge slot rather than doing another re-merge-and-re-review cycle.** The orchestrator can
resolve those three trivially at merge time.

### 2026-10-30 — task lcft-20-integer-galois-action (re-review after merge `28ba111`; verdict approve)

**Scope.** HEAD `28ba111` is the tree approved at `e2f6959`, plus ledger commit `23c95a4`, plus a
merge of local `main` at `3d46076` (lcft-51, `GroupCohomology.OrderBound` 1 → 0). `origin/main` is
stale (`bdc7e05`), so `git diff origin/main...HEAD` also shows lcft-30's and lcft-51's
already-approved diffs. Measured against local `main` (`git diff main...HEAD`, merge base =
`3d46076`): the code delta is still only `ec3823a`, i.e. the two closed sorries in
`Unramified/Basic.lean` (+16/−4) and the three `\leanok`s in `content.tex`. No signature changed,
no helper added. `git merge-tree main HEAD` is conflict-free; no conflict markers anywhere. The
resolution follows the recipe: baseline **69** (71 − 2, via `--set-baseline`), `SUMMARY.md`
regenerated (69 / 11 files), both sides' Part III entries kept, mirror re-synced.

**Gate.** Re-run by the reviewer on `28ba111`: `LOCAL-CFT GATE PASS`. 357 decls swept, 79 reach
`sorryAx`, every sorry anchored, no umbrella namespace, 67 standard-linter notices on own modules
(the `sorry` echo). Census 69 = baseline 69, ratchet tight. `dashboard/generate.py` regenerates
`SUMMARY.md` byte-identically and the Part I mirror matches it (69 / 11; strict 0; soft 5 =
Foundations.Layers 3 · GroupCohomology.Galois 2, all inherited and annotated removable).

**Re-checked.** `isInvariant_integer : Algebra.IsInvariant 𝒪[K] 𝒪[L] Gal(L/K)` under
`[IsGalois K L]` is exactly `thm:integer-isInvariant`; `mem_stabilizer_maximalIdeal` (every `σ`
stabilises `𝓂[L]`) is exactly the stabiliser claim of `def:gal-residue-hom`. All five `\lean{}`
decls of the two nodes are sorry-free (axiom sweep), so the three `\leanok`s stay earned. No
cohomology in scope (stack check vacuous), no copied text, no Lubin–Tate, and the two proofs use no
`simp`, `erw`, `change` or `set_option`.

**Minor (not blocking, third time noted).** The task `notes:` still stop at the `b3e6382` merge
(73); the lcft-30 (72 → 70) and lcft-51 (71 → 69) merges are unrecorded. Purely bookkeeping.

**Debt.** Added: none. Removed: none. **Net delta:** strict 0 → 0, soft 5 → 5 (inherited,
untouched). Frontier on local `main` `3d46076`: 71 → 69 (−2). `annotations.json` unchanged and
consistent.

**Merge note.** Land now — the merge into local `main` is clean and the generated files already
hold their merged values. A seventh re-merge of a 16-line diff buys nothing.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-20; verdict approve)

**Scope.** Branch head `f0f6f4b`: the worker merge `fcd3c6b` of `main` at `8c5e8ed` (lcft-20
landed, `Unramified.Basic` 12 → 10) on top of the approved ledger commit `80fd17e`, plus a one-line
ledger touch (linter-notice count 66). `origin/main` = `8c5e8ed` = merge base, so
`git diff origin/main...HEAD` is exactly lcft-52: `InvariantMap/Order.lean` (+654, one `sorry`
removed, no `-` line other than the old `:= sorry`), the `thm:exists-tateTrivial-units-subgroup`
node (`\lean{}` list extended, `\leanok` on statement and proof), baseline 69 → 68, the dashboard,
the task file, `annotations.json` (the four lcft-52 keys) and this ledger.
`git diff 1ec9460 HEAD -- InvariantMap/Order.lean` is empty: the Lean is still the approved
revision, and the pinned signature of `exists_tateTrivial_unitsSubgroup` is untouched.

**Gate.** Re-run by the reviewer on `f0f6f4b`: `LOCAL-CFT GATE PASS`. The axiom sweep covers 432
decls, 78 of which reach `sorryAx`. Every sorry is anchored, there is no umbrella namespace, and
the 66 standard-linter notices are all `declaration uses 'sorry'`. Census 68 = baseline 68.
`generate.py` reproduces `SUMMARY.md` byte-identically, and the mirror table above matches it (68 in
11 files; strict 0; soft 10 = Order 5 · Layers 3 · Galois 2). The tree is clean after the gate.

**Merge resolution check.** The merge touched only lcft-20's files (`Unramified/Basic.lean`, three
`\leanok`s, its task file) plus the generated files and the ledger. Both sides' Part III entries are
kept. The baseline is 68 (= 69 on `8c5e8ed` − 1).

**Checks.** Unchanged from the four earlier lcft-52 entries, because no lcft-52 Lean moved.
The statement is faithful to the node: an open, finite-index `Subrepresentation` of
`integerUnitsRep K L` (so it is `Gal(L/K)`-stable by construction) that is CFT_clean-`TateTrivial`
(every subgroup, every `q ∈ ℤ`). The generic helper `tateTrivial_of_isComplete_filtration`
reproduces the node's final bullet exactly (separated + complete filtration with `F 0 = ⊤`,
Tate-trivial graded pieces). It uses the CFT_clean `TateCohomology` vanishing bridge rather than
Mathlib's finite-`G` Tate stack. There is no copied text and no Lubin–Tate. No helper is sorried,
the sweep confirms the proof is axiom-clean, and the `\leanok` is earned.

**Debt.** Added: none. Removed: none. `annotations.json` is unchanged.
**Net delta vs `main@8c5e8ed`: strict 0 → 0, soft 5 → 10 (+5, all `InvariantMap.Order`).** Four
sites are idiomatic `convert` closers (`removable:false`). One `Rep.mkIso` `change` is removable,
with the verified `hsq` + `simp only` fix still open as a worker follow-up.
**Frontier:** 69 → 68 (−1, `InvariantMap.Order` 5 → 4).

**Merge note.** Local `main` has moved again, to `8c7cdd1` (lcft-16 landed, `Foundations.Layers`,
baseline 66). `git merge-tree --write-tree HEAD main` auto-merges every Lean file and `content.tex`.
The only conflicts are in `TechDebt.md` (keep both Part III sides), `dashboard/SUMMARY.md`
(regenerate), `dashboard/annotations.json` (take the union of keys) and `scripts/.sorry-baseline`.
The expected merged census is **65** (66 − 1). This is the sixth review of an unchanged proof.
**Land it at the next merge slot.** The orchestrator can resolve these four generated or ledger
conflicts mechanically.

### 2026-10-30 — task lcft-12-ramification, re-review after the third `main` merge (verdict approve)

**Scope.** HEAD `64bff7e` merges `main` `3d46076` (lcft-51 landed, baseline 71) into the approved
lcft-12 branch. `origin/main` in this worktree is stale (`bdc7e05`), so `git diff
origin/main...HEAD` also shows the already-reviewed lcft-30 and lcft-51 work. The real task diff is
`git diff 3d46076 HEAD`: `Foundations/Basic.lean`, the five `\leanok` nodes in `content.tex`, the
dashboard, the baseline 71 → 65, the one annotation, the task file and this ledger. The merge
dropped nothing. `git diff 6b7d5b3 HEAD -- Foundations/Basic.lean` is empty, so the Lean is the
approved text.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (368 decls swept, 78 reach `sorryAx`; every
sorry anchored; no umbrella namespace; 63 standard-linter notices, all `declaration uses 'sorry'`).
`generate.py` leaves `SUMMARY.md` byte-identical. The mirror table matches it: 65 sorries in 10
files, strict 0, soft 6 in 3 files.

**Checks re-confirmed.** Statements: the six pinned ones are unchanged apart from the generalising
`omit … in` lines, and the six helpers are in the `\lean{}` lists of their nodes. The `\leanok`
marks on `def:ram-inertia`, `def:unramified`, `thm:ef-eq-n`, `thm:addVal-algebraMap` and
`thm:isUnramified-iff` still hold. Proofs: `e·f = n` uses the single prime over `𝓂[K]`, and
finiteness of `𝒪[L]` is proved, not assumed. Stack check is vacuous (no cohomology). No copied
text, no Lubin–Tate.

**Frontier:** 71 → 65 against `3d46076` (−6; `Foundations.Basic` 6 → 0).
**Debt added (relative to `main`):** strict none. Soft +1:
`Foundations.Basic::change::moduleFinite_integer` (annotated, removable, verified replacement
`MulMemClass.coe_mul`). **Debt removed:** none. **Net delta:** strict 0 → 0, soft 5 → 6.

**Merge note.** `main` has moved again (`8c5e8ed`, lcft-20 landed: `Unramified.Basic` 12 → 10,
baseline 69). `git merge-tree` shows conflicts only in `TechDebt.md`, `dashboard/SUMMARY.md` and
`scripts/.sorry-baseline`. There are no Lean or blueprint conflicts. To resolve: keep both ledger
entries, regenerate the dashboard, and set the baseline to the merged census (expected
63 = 69 − 6). Then re-sync the mirror.

**Follow-up (unchanged).** Three items for the next contributor to touch `Foundations/Basic.lean`:
the `change` → `MulMemClass.coe_mul` replacement, the `show … from rfl` →
`addVal_eq_zero_iff.mpr (v.isUnit.map _)` replacement, and factoring the duplicated `hmap` chain.
Part IV M1 is separate (a refactor task). The task file's notes still say "Census 76 -> 70", the
figure from the original session; the merged figure is in this log.

### 2026-10-30 — task lcft-12-ramification, re-review after the fourth `main` merge (verdict approve)

**Scope.** HEAD `ae64f88` merges `main` `8c5e8ed` (lcft-20 landed, baseline 69) into the approved
lcft-12 branch (ledger `0c9766b`). `origin/main` = `8c5e8ed`, and `git diff origin/main HEAD` equals
the three-dot diff (7 files), so `main` is fully contained and the merge dropped nothing. `git diff
6b7d5b3 HEAD -- Foundations/Basic.lean` is empty: the Lean is the approved text. The merge itself
touched only the ledger, the dashboard, the baseline (65 → 63) and the task notes (which now give
the merged census, closing the previous entry's "76 -> 70" remark).

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (368 decls swept, 73 reach `sorryAx`;
every sorry anchored; no umbrella namespace; 61 standard-linter notices). `sorry_census.py`: 63 =
baseline 63. `generate.py` leaves `SUMMARY.md` byte-identical; the mirror table matches it (63
sorries in 10 files, strict 0, soft 6 in 3 files).

**Checks re-confirmed.** Statements of the six pinned decls are unchanged apart from the
generalising `omit … in` lines; the six helpers sit in the `\lean{}` lists of their nodes; the
`\leanok` marks on `def:ram-inertia`, `def:unramified`, `thm:ef-eq-n`, `thm:addVal-algebraMap`,
`thm:isUnramified-iff` hold (all sorry-free decls pass the gate's axiom sweep). Proofs real
(single prime over `𝓂[K]`; finiteness of `𝒪[L]` proved via spectral-norm boundedness). Stack check
vacuous (no cohomology). No copied text, no Lubin–Tate.

**Frontier:** 69 → 63 against `8c5e8ed` (−6; `Foundations.Basic` 6 → 0).
**Debt added (relative to `main`):** strict none. Soft +1:
`Foundations.Basic::change::moduleFinite_integer` (annotated, removable, verified replacement
`MulMemClass.coe_mul`). **Debt removed:** none. **Net delta:** strict 0 → 0, soft 5 → 6.

**Merge note.** Local `main` has moved again (`8c7cdd1`, lcft-16 landed: `Foundations/Layers.lean`).
`git merge-tree` shows conflicts only in `TechDebt.md`, `dashboard/SUMMARY.md`,
`dashboard/annotations.json` and `scripts/.sorry-baseline` — generated/ledger files; no Lean or
blueprint conflicts. **Land now** (lcft-51 precedent): resolve by keeping both ledger entries and
both annotation keys, regenerating the dashboard and setting the baseline to the merged census.
A fifth re-merge of an unchanged Lean hunk buys nothing.

**Follow-up (unchanged).** For the next contributor to touch `Foundations/Basic.lean`: the
`change` → `MulMemClass.coe_mul` replacement, the `show … from rfl` →
`addVal_eq_zero_iff.mpr (v.isUnit.map _)` replacement, factoring the duplicated `hmap` chain.
Part IV M1 (normed-structure block) is a refactor task.

### 2026-10-30 — task lcft-16-layer-coeff-iso, re-review after the merge of `main` through lcft-20 (verdict approve)

**Scope.** Worker merge commit `ad20ec5` merges local `main` = `8c5e8ed` (after
`lcft-20-integer-galois-action`) into the approved branch `9612557` + ledger commit `a1c27d3`.
`origin/main` (`bdc7e05`) is stale, so the review diffed against local `main`. Against `main` the
branch still touches only `Foundations/Layers.lean`, the `thm:layer-coeff-iso` node, the task file,
the baseline (69 → 66), `SUMMARY.md`, `annotations.json` (the `convert` key) and this file.
`git diff 9612557 HEAD` shows the merge brought in only `main`'s already-approved lcft-20 content
(`Unramified/Basic.lean`, its task file, its three `\leanok`s, its ledger entries).
`Foundations/Layers.lean` is byte-identical to the approved version. The worker's conflict
resolution in this file (mirror re-sync and the Part II lessons kept) is accurate, and no conflict
markers remain.

**Gate.** Re-run by the reviewer on `ad20ec5`: `LOCAL-CFT GATE PASS`. The axiom sweep scanned 364
decls, and 76 reach `sorryAx`, none of them lcft-16's. Anchoring and naming are OK, with 64
standard-linter notices on own modules. Census 66 = baseline 66. Regenerating the dashboard leaves
no diff, and the mirror matches `SUMMARY.md` (66 sorries / 11 files; strict 0; soft 6 = Layers 4 ·
Galois 2).

**Faithfulness, stack, copying, genuineness.** These are unchanged since the turn-2 approval and
were re-checked against the node text. The three bridge isos keep their pinned types. Each `IsIso`
comes from `isIso_map_of_mulEquiv`, applied to the real group iso (`layerMulEquiv` /
`normalAutEquivQuotient`) and the bijective explicit coefficient inclusion. The coefficients are
CFT_clean's `layerCoeff`/`Rep.quotientToInvariants`. Nothing was copied and there is no Lubin–Tate
content.

**Minor (not blocking).** The task `notes:` still say "No new tracked debt", but the task adds one
annotated soft `convert`. Purely bookkeeping.

**Debt.** Added: 0. Removed: 0. **Net delta of this re-review: strict 0 → 0, soft 6 → 6.** For the
whole task against `main`: strict 0 → 0, soft 5 → 6 (+1, the annotated `convert` in
`isIso_map_of_mulEquiv`, which has a measured `exact` replacement and is still open as a worker
follow-up). Frontier **69 → 66** (−3, Foundations.Layers 5 → 2).

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, merge of `main` through lcft-16 (worker)

**Scope.** Worker merge of local `main` = `8c7cdd1` (after `lcft-16-layer-coeff-iso`) into the
approved lcft-52 branch `35c15f7`. Lean files and `content.tex` auto-merged;
`InvariantMap/Order.lean` is byte-identical to the approved version. Conflicts resolved:
`TechDebt.md` (both Part III sides kept, mirror re-synced), `dashboard/annotations.json` (union of
keys: lcft-52's four `InvariantMap.Order` keys plus lcft-16's `Foundations.Layers` `convert` key),
`dashboard/SUMMARY.md` (regenerated on the merged tree) and `scripts/.sorry-baseline`
(`sorry_census.py --set-baseline` → 65).

**Debt.** Added: 0. Removed: 0. Census 65 = 66 on `main` − 1 (`InvariantMap.Order` 5 → 4);
soft 11 = 6 on `main` + 5 (lcft-52). Strict 0 → 0.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-16; verdict approve)

**Scope.** Branch head `a22d948`, the worker merge of local `main` = `8c7cdd1` (after lcft-16)
into the approved branch `35c15f7`. `origin/main` (`8c5e8ed`) is stale, so the review diffed
against local `main`. The merge base with `main` is `8c7cdd1`. Against it, `main...HEAD` is exactly
lcft-52: `InvariantMap/Order.lean` (+654, the only `-` line is the old `:= sorry`), the
`thm:exists-tateTrivial-units-subgroup` node, baseline 66 → 65, `SUMMARY.md`, `annotations.json`
(the four lcft-52 keys), the task file and this ledger. `git diff 1ec9460 HEAD --
InvariantMap/Order.lean` is empty, so the Lean is still the approved revision and the pinned
signature is untouched.

**Gate.** Re-run by the reviewer on `a22d948`: `LOCAL-CFT GATE PASS`. The axiom sweep covers 439
decls, 75 of which reach `sorryAx`, none of them lcft-52's. Anchoring and naming are OK, and the 63
standard-linter notices are all `declaration uses 'sorry'`. Census 65 = baseline 65.
`generate.py` reproduces `SUMMARY.md` byte-identically, and the mirror table matches it (65 in 11
files; strict 0; soft 11 = Order 5 · Layers 4 · Galois 2). The tree is clean after the gate, and
`annotations.json` parses with the union of keys.

**Checks.** Unchanged from the six earlier lcft-52 entries, because no lcft-52 Lean moved.
The statement is faithful: an open, finite-index `Subrepresentation` of `integerUnitsRep K L` that is
`TateTrivial`. `tateTrivial_of_isComplete_filtration` matches the node's last bullet and goes
through CFT_clean's profinite/`TateCohomology` stack. Nothing is copied, there is no Lubin–Tate, no
helper is sorried, and the `\leanok` is earned.

**Debt.** Added: 0. Removed: 0. `annotations.json` is unchanged by this review.
**Net delta of this re-review: strict 0 → 0, soft 11 → 11.** For the whole task against
`main@8c7cdd1`: strict 0 → 0, soft 6 → 11 (+5, all `InvariantMap.Order`). Four are idiomatic
`convert` closers (`removable:false`). One `Rep.mkIso` `change` is removable, and the verified
`hsq` + `simp only` fix is still open as a worker follow-up.
**Frontier:** 66 → 65 (−1, `InvariantMap.Order` 5 → 4).

**Merge note.** Local `main` has moved again, to `23660f8` (lcft-60, `Hilbert90` 1 → 0, baseline
66 → 65). `git merge-tree --write-tree HEAD main` auto-merges every Lean file, `content.tex`,
`annotations.json` and `.sorry-baseline`. The only conflicts are in `TechDebt.md` (keep both Part
III sides) and `dashboard/SUMMARY.md` (regenerate). **The census after the merge will be 64, but
both sides changed the baseline 66 → 65 identically, so the auto-merged baseline stays at 65.** The
gate still passes, since the census has not risen. To lock in the fall, the integrator should run
`sorry_census.py --set-baseline` (→ 64) after the merge. **Lesson:** when two tasks each lower the
baseline by the same amount, git merges the change silently with no conflict. Always re-derive
the baseline after a merge; never trust the auto-merged value.

### 2026-10-30 — task lcft-12-ramification, re-review after the fifth `main` merge (verdict approve)

**Scope.** HEAD `e397e1c` merges local `main` `8c7cdd1` (lcft-16 landed: `Foundations/Layers.lean`,
baseline 66) into the approved lcft-12 branch (ledger `6d05b8b`). `origin/main` in this worktree is
stale (`8c5e8ed`), so `git diff origin/main...HEAD` also shows lcft-16's already-approved
`Layers.lean` work. Diffed against local `main` instead. `main` is an ancestor of HEAD, and the
two-dot and three-dot diffs agree (7 files: `Foundations/Basic.lean`, `content.tex`, `SUMMARY.md`,
`annotations.json`, baseline, task file, this ledger). `git diff 6b7d5b3 HEAD --
Foundations/Basic.lean` and `git diff main HEAD -- Foundations/Layers.lean` are both empty. The
Lean is therefore the approved text, and lcft-16's content came in intact. The merge resolved
conflicts only in generated and ledger files: both annotation keys kept, both ledger entries kept,
mirror re-synced, baseline 60. No conflict markers remain.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. The axiom sweep scanned 375 decls; 70
reach `sorryAx`, none of them lcft-12's. Every sorry is anchored, there is no umbrella namespace,
and the own modules carry 58 standard-linter notices, all `declaration uses 'sorry'`. Census 60 =
baseline 60. `generate.py` leaves `SUMMARY.md` byte-identical. The mirror table matches it: 60
sorries in 10 files, strict 0, soft 7 in 3 files (Layers 4 · Galois 2 · Basic 1).

**Checks re-confirmed.** None of these changed. The six pinned statements are unchanged apart
from the generalising `omit … in` lines. The six helpers are in the `\lean{}` lists of their
nodes. The `\leanok` marks on `def:ram-inertia`, `def:unramified`, `thm:ef-eq-n`,
`thm:addVal-algebraMap` and `thm:isUnramified-iff` hold, and so do lcft-16's on
`thm:layer-coeff-iso`. The proofs are real: `e·f = n` goes through the single prime over
`𝓂[K]`, and finiteness of `𝒪[L]` is proved via spectral-norm boundedness. The stack check is
vacuous (no cohomology). No copied text, no Lubin–Tate.

**Frontier:** 66 → 60 against `8c7cdd1` (−6; `Foundations.Basic` 6 → 0).
**Debt added (relative to `main`):** strict none. Soft +1:
`Foundations.Basic::change::moduleFinite_integer`, annotated as removable, with the verified
replacement `MulMemClass.coe_mul`. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 6 → 7.

**Merge note.** Local `main` is still `8c7cdd1`, so this branch fast-forwards. Land now.

**Follow-up (unchanged).** Three items for the next contributor to touch `Foundations/Basic.lean`:
- replace the `change` with `MulMemClass.coe_mul`;
- replace `show … from rfl` with `addVal_eq_zero_iff.mpr (v.isUnit.map _)`;
- factor out the duplicated `hmap` chain.

The lcft-16 follow-up (`convert` → `exact (mapIso e.symm φe he n).isIso_hom` in
`isIso_map_of_mulEquiv`) is also still open.

### 2026-10-30 — task lcft-60-layer-h1-zero (review; verdict approve)

**Scope.** Worker commit `471022f` on local `main` = `8c7cdd1` (lcft-16 landed). `origin/main`
(`8c5e8ed`) is stale, so `git diff origin/main...HEAD` also shows lcft-16's already-approved
layer-bridge work; the review diffed `main...HEAD`. The real diff touches only
`Hilbert90.lean` (the body of `isZero_layerCohH1_unitsRep`), the `\leanok` pair on
`thm:layer-h1-zero`, the baseline (66 → 65), `SUMMARY.md` and the task file. **No signature
changed**; no helper added.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (364 decls swept, 75 reach `sorryAx`;
census 65 ≤ baseline 65; every sorry anchored; no umbrella namespace; 63 standard-linter notices,
all `declaration uses 'sorry'`). A scratch `#print axioms SeparableClosure.isZero_layerCohH1_unitsRep`
(not committed) gives `[propext, Classical.choice, Quot.sound]`. `dashboard/generate.py` re-run
leaves `SUMMARY.md` byte-identical.

**Checks.**
- *Statement.* Pinned and unchanged: `IsZero (layerCohH1 (unitsRep K) U V hVU)` for open
  `V ≤ U ≤ G_K` with `(V.subgroupOf U).Normal`. This is exactly the node's
  "`Ĥ¹(U/V, C_K^V) = 0` for open `V ⊴ U`" in CFT_clean's profinite `layerCohH1`, i.e. axiom (I)
  of a formation module. Faithful.
- *Stack.* CFT_clean `layerCohH1`, transported along lcft-16's `layerCohH1UnitsIso` to Mathlib
  `groupCohomology (Rep.ofAlgebraAutOnUnits F_U F_V) 1`, as the node's proof sketch says.
- *Genuineness.* The proof is three lines: install the `F_U → F_V` algebra, take
  `FiniteDimensional F_U F_V` from `isGalois_fixedField_of_normal` (sorry-free), then
  `IsZero.of_iso` along the bridge with `ModuleCat.isZero_iff_subsingleton` fed by Mathlib's
  `groupCohomology.H1ofAutOnUnitsUnique` (Noether's Hilbert 90). The bridge's `IsIso` is
  discharged by lcft-16's real `isIso_map_of_mulEquiv`, so nothing is assumed. `\leanok` on the
  statement and proof is earned.
- *Copying.* None; no Lubin–Tate.
- *Quality.* Docstring present; no `simp`, `erw`, `change`, `convert` or `set_option`. The
  anonymous `let := fixedFieldAlgebra …` matches the existing house style in `Foundations.Layers`
  (`isGalois_fixedField_of_normal`).

**Debt.** Added: none. Removed: none. `annotations.json` unchanged. **Net delta:** strict 0 → 0,
soft 6 → 6 (all inherited, annotated, removable). Frontier **66 → 65** (−1; `Hilbert90` cleared).

**Lesson (field note).** Once a layer bridge `layerCohHn ≅ groupCohomology (Rep.ofAlgebraAutOnUnits
F_U F_V) n` is proved, any vanishing statement on the Galois side transfers in one line:
`IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.2 inferInstance) bridge`, provided the
`Algebra F_U F_V` and `FiniteDimensional` instances are in context before elaboration (take both
from `fixedFieldAlgebra` and `isGalois_fixedField_of_normal … |>.1`). Reuse this for the degree-2
layer statements once the corresponding Galois-side facts exist.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, merge of `main` through lcft-60 (worker)

**Scope.** Worker merge of local `main` = `23660f8` (after `lcft-60-layer-h1-zero`) into the
approved lcft-52 branch `a17d4ea`. Lean files, `content.tex` and `annotations.json` auto-merged;
`InvariantMap/Order.lean` is unchanged from the approved revision. Conflicts resolved:
`TechDebt.md` (both Part III sides kept, mirror re-synced, linter-notice history merged) and
`dashboard/SUMMARY.md` (regenerated on the merged tree). Following the previous entry's merge note,
the auto-merged baseline (65, set identically by both sides) was re-derived with
`sorry_census.py --set-baseline` → 64.

**Gate.** `LOCAL-CFT GATE PASS` on the merged tree: 439 decls swept, 74 reach `sorryAx`; census
64 ≤ baseline 64; anchoring and naming OK; 62 standard-linter notices, all
`declaration uses 'sorry'`.

**Debt.** Added: 0. Removed: 0. Census 64 = 65 on `main` − 1 (`InvariantMap.Order` 5 → 4);
soft 11 = 6 on `main` + 5 (lcft-52). Strict 0 → 0.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-60; verdict approve)

**Scope.** Branch head `44fdc25`, the worker merge of local `main` = `23660f8` (after lcft-60) into
the approved branch `a17d4ea`. `origin/main` (`8c5e8ed`) is stale again, so `origin/main...HEAD`
also shows lcft-16 and lcft-60 work already on `main`. The review diffed against local `main`.
`git diff a17d4ea HEAD` contains only `main`'s lcft-60 delta (`Hilbert90.lean`, the
`thm:layer-h1-zero` `\leanok` pair, its task file), the re-derived baseline 65 → 64, the
regenerated `SUMMARY.md` and this ledger. `git diff 1ec9460 HEAD -- InvariantMap/Order.lean` is
empty. The Lean is still the approved revision, and the pinned signature of
`LocalField.exists_tateTrivial_unitsSubgroup` is untouched.

**Gate.** Re-run by the reviewer on `44fdc25`: `LOCAL-CFT GATE PASS`. The axiom sweep covers 439
decls, 74 of which reach `sorryAx`, none of them lcft-52's. Anchoring and naming are OK, and the 62
standard-linter notices are all `declaration uses 'sorry'`. Census 64 = baseline 64. The worker
followed the previous entry's merge note: the baseline was re-derived rather than left at the
auto-merged 65. `generate.py` reproduces `SUMMARY.md` byte-identically, the tree is clean after
the gate, and the mirror table matches (64 in 10 files; strict 0; soft 11 = Order 5 · Layers 4 ·
Galois 2).

**Checks.** No lcft-52 Lean moved, so these are unchanged from the earlier lcft-52 entries.
- *Statement.* Faithful: an open, finite-index `Subrepresentation` of `integerUnitsRep K L` that is
  `TateTrivial`.
- *Stack.* `tateTrivial_of_isComplete_filtration` goes through CFT_clean's
  profinite/`TateCohomology` stack.
- *Other.* Nothing is copied, there is no Lubin–Tate, no helper is sorried, and the `\leanok` is
  earned.

**Ledger housekeeping.** The worker's merge entry had been appended *after* Part IV. The reviewer
moved it into Part III, where it belongs (Part III is append-only, newest last, and comes before
Part IV). **Next time:** insert new log entries directly above the `# Part IV` heading.

**Debt.** Added: 0. Removed: 0. `annotations.json` is unchanged by this review.
**Net delta of this re-review: strict 0 → 0, soft 11 → 11.** For the whole task against
`main@23660f8`: strict 0 → 0, soft 6 → 11 (+5, all `InvariantMap.Order`). Four are idiomatic
`convert` closers (`removable:false`). One `Rep.mkIso` `change` is removable, and the verified
`hsq` + `simp only` fix is still open as a worker follow-up.
**Frontier:** 65 → 64 (−1, `InvariantMap.Order` 5 → 4).

**Merge note.** Local `main` has moved again, to `fb45305` (lcft-12-ramification; `main` census
59, baseline 59). `git merge-tree --write-tree HEAD main` auto-merges every Lean file and
`content.tex`. The conflicts are in `TechDebt.md` (keep both Part III sides), `SUMMARY.md`
(regenerate), `annotations.json` (union of keys) and `.sorry-baseline` (this time it is a true
conflict, 64 vs 59). The census after the merge should be 58 (= 59 − 1). The integrator must
resolve the baseline with `sorry_census.py --set-baseline` on the merged tree, not by picking
either side.

### 2026-10-30 — task lcft-17-layer-coeff-iso-inf-res (review; verdict request_changes)

**Scope.** The branch is stacked on the approved lcft-16 branch, and lcft-16 is not yet on
`origin/main`, so `origin/main...HEAD` also shows lcft-16. The lcft-17 work is the single commit
`b4a3b19`. It touches `Foundations/Layers.lean` (bodies of `layerCohH2UnitsIso_inf`/`_res`, plus
the new sorry-free spec lemma `layerMulEquiv_mk_apply`), the node `thm:layer-coeff-iso-inf-res`
(gains `\lean{…layerMulEquiv_mk_apply}`, `\leanok`, and a proof env with `\uses`), `SUMMARY.md`,
the baseline (66 → 64) and the task file. No signature was edited.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. The axiom sweep scanned 365 decls, and
74 reach `sorryAx`. Anchoring and naming are OK, with 62 standard-linter notices on own modules
(all `declaration uses 'sorry'`). `#print axioms` on `layerCohH2UnitsIso_inf`, `_res`,
`layerMulEquiv_mk_apply` and `layerCohH2UnitsIso` gives `[propext, Classical.choice, Quot.sound]`.

**Faithfulness / stack / copying / genuineness: PASS.** The pinned statements are unchanged and
match the node: inflation is `galoisUnitsMap F_U F_U F_V F_W` (restriction `Gal(F_W/F_U) →
Gal(F_V/F_U)`, inclusion `F_Vˣ → F_Wˣ`), and restriction is `galoisUnitsMap F_U F_V F_W F_W`. Both
sides use CFT_clean's `layerInf`/`layerRes`. The proof is real: functoriality of
`groupCohomology.map`, a pointwise check of the group homs through `layerMulEquiv_mk_apply` +
`restrictNormal_commutes`, and the coefficient maps agreeing by `rfl`. No imported over-strong
lemma, and no copying.

**Quality: FAIL (one item).** The 8-line in-proof `have aux : ∀ {A B C D : ModuleCat ℤ} (I : A ≅ C)
(J : B ≅ D) …` is pasted verbatim into both proofs. This is the same pattern as lcft-16's
duplicated fixed-unit argument (Part II). **Reviewer-verified fix** (scratch copy, compiles with the
lakefile options, with no warnings besides the frontier's `declaration uses 'sorry'`): one
top-level lemma above `layerCohH2UnitsIso_inf`,
```
/-- Transport a commutative square along the inverses of two isomorphisms, at a point. -/
theorem _root_.ModuleCat.hom_apply_eq_of_inv_comp_eq {A B C D : ModuleCat ℤ} (I : A ≅ C)
    (J : B ≅ D) {f : A ⟶ B} {g : C ⟶ D} (h : I.inv ≫ f = g ≫ J.inv) (x : A) :
    J.hom.hom (f.hom x) = g.hom (I.hom.hom x) :=
  congr($(((CommSq.mk h).horiz_inv (f := I.symm) (i := J.symm)).w.symm).hom x)
```
Each proof then ends `exact ModuleCat.hom_apply_eq_of_inv_comp_eq _ _ key x`. That is a net −9 lines,
and the manual `rw [← Iso.inv_comp_eq, …]` chain is replaced by Mathlib's `CommSq.horiz_inv`.
(Applying `CommSq.horiz_inv` directly to the concrete bridge isos times out; see Part II.) Also
recommended while the file is open: the open lcft-16 soft `convert` in `isIso_map_of_mulEquiv`
(measured `exact` replacement in the mirror's open items).

**Debt.** Added: 0. Removed: 0. **Net delta: strict 0 → 0, soft 6 → 6** (Foundations.Layers 4 ·
GroupCohomology.Galois 2, all annotated, unchanged). Frontier **66 → 64** (−2, Foundations.Layers
2 → 0; that module is now sorry-free). `annotations.json` is unchanged: no new marker, and the
lcft-16 `convert` key is still accurate.

### 2026-10-30 — task lcft-12-ramification, re-review after the sixth `main` merge (verdict approve)

**Scope.** HEAD `080a4d4` merges local `main` `23660f8` (lcft-60 landed: `Hilbert90.lean`,
baseline 65) into the approved lcft-12 branch (ledger `03689a2`). `origin/main` in this worktree is
still stale (`8c5e8ed`), so the review diffed against local `main`. `main` is an ancestor of HEAD,
and `git diff main HEAD` has the same 7 files as before (`Foundations/Basic.lean`, `content.tex`,
`SUMMARY.md`, `annotations.json`, baseline, task file, this ledger). `git diff 6b7d5b3 HEAD --
Foundations/Basic.lean` is empty, and `git diff main HEAD -- Foundations/Layers.lean Hilbert90.lean`
is empty. So the Lean is still the approved text, and lcft-16's and lcft-60's work came in intact.
There are no conflict markers, and `annotations.json` parses.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. Build green (5163 jobs). Census 59 ≤
baseline 59. The axiom sweep scanned 375 decls; 69 reach `sorryAx`, none of them lcft-12's. Every
sorry is anchored, there is no umbrella namespace, and there are 57 standard-linter notices.
`generate.py` leaves `SUMMARY.md` byte-identical. The mirror table matches it: 59 sorries in 9
files, strict 0, soft 7 in 3 files (Layers 4 · Galois 2 · Basic 1).

**Checks re-confirmed (unchanged Lean).** The six pinned statements match `thm:ef-eq-n`,
`thm:addVal-algebraMap` and `thm:isUnramified-iff`, apart from the generalising `omit … in` lines.
The six helpers are in their nodes' `\lean{}` lists. The `\leanok` marks on the five nodes hold.
The proofs are real: finiteness of `𝒪[L]` is proved, not assumed, and there is a single prime over
`𝓂[K]`. The stack check is vacuous (no cohomology). No copied text, no Lubin–Tate.

**Frontier:** 65 → 59 against `23660f8` (−6; `Foundations.Basic` 6 → 0).
**Debt added (relative to `main`):** strict none. Soft +1:
`Foundations.Basic::change::moduleFinite_integer`, annotated as removable, with the verified
replacement `MulMemClass.coe_mul`. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 6 → 7.

**Nit (not blocking).** The task file's census line still reads "merged census is 60 = 66 on
`main` - 6 … Baseline set to 60". After this merge the figures are 59 = 65 − 6. This log entry
holds the current figures.

**Merge note.** Local `main` is still `23660f8`, so the branch fast-forwards. Land now: six re-merges
of an unchanged Lean hunk are enough.

**Follow-up (unchanged).** For the next contributor to touch `Foundations/Basic.lean`:
- replace the `change` with `MulMemClass.coe_mul`;
- replace `show … from rfl` with `addVal_eq_zero_iff.mpr (v.isUnit.map _)`;
- factor out the duplicated `hmap` chain.

The lcft-16 `convert` follow-up and Part IV M1 are also still open.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, merge of `main` through lcft-12 (worker)

**Scope.** Worker merge of local `main` = `fb45305` (after `lcft-12-ramification`) into the
approved lcft-52 branch `2d5dfc3`. Lean files (`Foundations/Basic.lean`), `content.tex` and
lcft-12's task file auto-merged; `InvariantMap/Order.lean` is unchanged from the approved revision.
Conflicts resolved: `TechDebt.md` (all Part III sides kept, mirror re-synced, open-debt lists
merged), `dashboard/annotations.json` (union of keys: lcft-52's four `InvariantMap.Order` keys plus
lcft-12's `Foundations.Basic::change::moduleFinite_integer`), `dashboard/SUMMARY.md` (regenerated on
the merged tree) and `scripts/.sorry-baseline` (true conflict 64 vs 59; re-derived with
`sorry_census.py --set-baseline` → 58, picking neither side, as the previous entry's merge note
asked).

**Gate.** `LOCAL-CFT GATE PASS` on the merged tree: build green (5163 jobs), 450 decls swept, 68
reach `sorryAx`; census 58 ≤ baseline 58; dashboard fresh; anchoring and naming OK; 56
standard-linter notices, all `declaration uses 'sorry'`.

**Debt.** Added: 0. Removed: 0. Census 58 = 59 on `main` − 1 (`InvariantMap.Order` 5 → 4);
soft 12 = 7 on `main` + 5 (lcft-52). Strict 0 → 0.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-12; verdict approve)

**Scope.** Branch head `8ea6420`, the worker merge of `main` = `fb45305` (lcft-12-ramification)
into the approved branch `2d5dfc3`. `origin/main` = local `main` = `fb45305` this time, and it is an
ancestor of HEAD, so `origin/main...HEAD` is exactly lcft-52's delta (7 files: `Order.lean`,
`content.tex`, `SUMMARY.md`, `annotations.json`, baseline, task file, this ledger).
`git diff 1ec9460 HEAD -- InvariantMap/Order.lean` is empty: the Lean is still the approved
revision. `git diff fb45305 HEAD -- LocalClassFieldTheory/Foundations/` is empty: lcft-12's
`Basic.lean` came in intact. The only lcft-52 `-` lines in `Order.lean` are the removed `sorry`;
the pinned signature of `LocalField.exists_tateTrivial_unitsSubgroup` is untouched.

**Gate.** Re-run by the reviewer on `8ea6420`: `LOCAL-CFT GATE PASS`. 450 decls swept, 68 reach
`sorryAx`, none of them lcft-52's. Anchoring and naming OK. 56 standard-linter notices, all
`declaration uses 'sorry'`. Census 58 = baseline 58. The baseline was re-derived (not picked from
either side), as the previous merge note asked. `generate.py` reproduces `SUMMARY.md`
byte-identically and the tree is clean afterwards. The mirror table matches: 58 in 9 files;
strict 0; soft 12 = Order 5 · Layers 4 · Galois 2 · Basic 1. `annotations.json` parses and is the
union of the two sides (lcft-52's four `InvariantMap.Order` keys plus lcft-12's
`Foundations.Basic::change::moduleFinite_integer`).

**Checks (Lean unchanged, so re-confirmed rather than re-derived).**
- *Statement.* Faithful to `thm:exists-tateTrivial-units-subgroup`: an open, finite-index
  `Subrepresentation` of `integerUnitsRep K L` that is `TateTrivial` (every subgroup, every degree).
- *Stack.* `tateTrivial_of_isComplete_filtration` restricts the filtration to each `H` and closes
  through lcft-34's `isZero_of_isComplete_filtration` and CFT_clean's
  `tateTrivial_of_groupCohomology_vanishing`. That is the profinite/`TateCohomology` stack.
- *Other.* Nothing is copied and there is no Lubin–Tate. No helper is sorried; the 4 remaining
  `Order.lean` sorries belong to other nodes. The `\leanok` pair is earned.

**Debt.** Added: 0. Removed: 0. `annotations.json` is unchanged by this review.
**Net delta of this re-review: strict 0 → 0, soft 12 → 12.** For the whole task against
`main@fb45305`: strict 0 → 0, soft 7 → 12 (+5, all `InvariantMap.Order`). Four are idiomatic
`convert` closers (`removable:false`). One `Rep.mkIso` `change` is removable, and the verified
`hsq` + `simp only` fix is still open as a worker follow-up.
**Frontier:** 59 → 58 (−1, `InvariantMap.Order` 5 → 4).

**Merge note.** `main` has not moved past `fb45305`, so the branch fast-forwards. Land now.

### 2026-10-30 — task lcft-17-layer-coeff-iso-inf-res (worker revision)

**Changes.** Applied the reviewer's required fix: the duplicated in-proof `have aux` in
`layerCohH2UnitsIso_inf`/`_res` is replaced by one top-level lemma
`ModuleCat.hom_apply_eq_of_inv_comp_eq` (via Mathlib's `CommSq.horiz_inv`), added to the
`\lean{}` list of `thm:layer-coeff-iso-inf-res`. Applied the recommended lcft-16 follow-up:
`groupCohomology.isIso_map_of_mulEquiv` now ends `exact (groupCohomology.mapIso e.symm φe he
n).isIso_hom` (no `convert`), and its annotation key is deleted. Merged local `main` (lcft-60);
conflicts in `SUMMARY.md`/baseline resolved by regeneration, log entries kept in order.

**Debt.** Added: 0. Removed: 1 soft (`convert` in `isIso_map_of_mulEquiv`). **Net delta: strict
0 → 0, soft 6 → 5.** Frontier on merged tree **63** (65 on `main` − 2), baseline 63.

### 2026-10-30 — task lcft-17-layer-coeff-iso-inf-res (re-review of `78f9ab5`; verdict request_changes)

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (axiom sweep 366 decls, 73 reach
`sorryAx`; anchoring + naming OK; 61 standard-linter notices on own modules, all `declaration uses
'sorry'`). `python3 dashboard/generate.py` regenerates `SUMMARY.md` byte-identically.

**Lean: PASS.** Both turn-1 items are done and correct. `ModuleCat.hom_apply_eq_of_inv_comp_eq` is a
faithful, top-level, anchored (`thm:layer-coeff-iso-inf-res` `\lean{}`) abstract lemma; both
squares now end in a single `exact … key x`. `isIso_map_of_mulEquiv` ends in the measured `exact
(mapIso e.symm φe he n).isIso_hom`. Pinned statements unchanged; NSW stack (`layerInf`/`layerRes`
vs. `galoisUnitsMap`) unchanged; nothing copied; proofs genuine.

**Repo hygiene: FAIL (two blockers, neither in Lean).**
1. *Stray file `tasks/lcft-17*.yaml`* (a literal `*` in the name — a shell-glob redirect gone
   wrong). It holds the revision note that was meant to be appended to the `notes:` of
   `tasks/lcft-17-layer-coeff-iso-inf-res.yaml`, is **not valid YAML** (`yaml.safe_load` fails at
   line 2: an indented scalar with backticks and no key), and sits in `tasks/`, where every
   `*.yaml` is read as a task. The real task file therefore lacks the revision note.
   **Lesson:** append to a task's `notes:` by editing the file (or `cat >> "tasks/<exact id>.yaml"`
   with the full name quoted), never with a glob on the redirect target: the tool shell here is
   `/bin/sh` (dash), which performs no pathname expansion on redirection targets, so
   `>> tasks/lcft-17*.yaml` creates a file literally named `lcft-17*.yaml`.
2. *Stale against `main`.* Local `main` now carries lcft-12 (baseline 59);
   `git merge-tree main HEAD` conflicts in `TechDebt.md`, `dashboard/SUMMARY.md`,
   `dashboard/annotations.json`, `scripts/.sorry-baseline`. Re-merge, regenerate, re-set baseline.

**Debt.** Added: 0. Removed: 1 soft (lcft-16 `convert` in `isIso_map_of_mulEquiv`, by the
reviewer-measured `exact`; key deleted from `annotations.json` — consistent). **Net delta vs. the
turn-1 tip `b4a3b19`: strict 0 → 0, soft 6 → 5** (Foundations.Layers 3 · GroupCohomology.Galois 2,
all annotated `removable:true`). Frontier on this branch **63** (lcft-17 contributes −2).

### 2026-10-30 — task lcft-17-layer-coeff-iso-inf-res (re-review of `6656a50`; verdict approve)

**Scope.** Since the turn-4 review the worker (a) deleted the stray `tasks/lcft-17*.yaml` and moved
its note into the `notes:` of `tasks/lcft-17-layer-coeff-iso-inf-res.yaml` (now valid YAML), and
(b) merged local `main` `fb45305` (lcft-12). `git log HEAD..origin/main` is empty: the branch is
current. `origin/main...HEAD` now shows only lcft-17: the bodies of `layerCohH2UnitsIso_inf`/`_res`,
two new sorry-free anchored helpers (`SeparableClosure.layerMulEquiv_mk_apply`,
`ModuleCat.hom_apply_eq_of_inv_comp_eq`), the retired `convert` in `isIso_map_of_mulEquiv`, the node
`thm:layer-coeff-iso-inf-res` (`\lean{}` extended, `\leanok` on statement and new proof env),
the regenerated `SUMMARY.md`, the baseline 59 → 57, and the annotation-key deletion.

**Gate.** Re-run by the reviewer on `6656a50`: `LOCAL-CFT GATE PASS` (axiom sweep 377 decls, 67
reach `sorryAx`; anchoring + naming OK; 55 standard-linter notices on own modules). `python3 dashboard/generate.py`
regenerates `SUMMARY.md` byte-identically.

**Faithfulness / stack / copying / genuineness: PASS** (unchanged Lean since `78f9ab5`, re-read).
The pinned signatures are untouched; inflation is compared with `galoisUnitsMap F_U F_U F_V F_W`
and restriction with `galoisUnitsMap F_U F_V F_W F_W`, against CFT_clean's profinite
`layerInf`/`layerRes`, as the node says. The proofs are genuine `map_comp`/`map_congr`
functoriality plus a pointwise group-hom check; no smuggled assumption.

**Quality: PASS.** No duplicated helper; no `set_option`, `erw`, `convert`/`change` added.
Minor style note, not blocking: the tactic-mode `let := fixedFieldAlgebra …` lines could read
`letI`, matching the statements' term-mode `letI`.

**Debt.** Added: 0. Removed: 0 this turn (the 1 soft `convert` removal was recorded at turn 4).
**Net delta of the whole contribution vs. `main`: strict 0 → 0, soft 7 → 6** (Foundations.Layers
4 → 3). Frontier **59 → 57** (−2). The mirror table above was re-synced at this tip.

### 2026-10-30 — task lcft-31-units-split (review; verdict approve)

**Scope.** Worker commit `22a4834` on `main` = `fb45305` (lcft-12 landed). The diff touches only
`UnitsCohomology/Basic.lean` (new helpers immediately above `IsUnramified.unitsRepIsoBiprod`, its
body, and two pinning spec lemmas right after it), the `thm:units-split` node in `content.tex`
(`\lean{}` list extended, `\leanok` on statement and a new `proof` environment), the baseline
(59 → 58), `SUMMARY.md` and the task file. **The pinned signature of `unitsRepIsoBiprod` is
unchanged.**

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (403 decls swept, 68 reach `sorryAx`;
census 58 ≤ baseline 58; every sorry anchored; no umbrella namespace; 56 standard-linter notices,
all `declaration uses 'sorry'`; no lint from the new lines 126–282). A scratch `#print axioms`
(not committed) on `unitsRepIsoBiprod`, `…_hom_snd`, `…_hom_fst_apply` and
`IsUnramified.addVal_uniformizerUnit` gives `[propext, Classical.choice, Quot.sound]` for each.

**Checks.**
- *Statement / data faithfulness.* `unitsRepIsoBiprod` was sorry-valued **data**. It is now the
  blueprint's explicit map, not an arbitrary iso. `uniformizerUnit K` is a chosen irreducible of
  `𝒪[K]`. Then `unitsSplitAux` is `x ↦ x − v_L(x)•π` (additive notation for `x π^{-v_L(x)}`), and
  `unitsAddEquivProd` is `x ↦ (retraction x, v_L x)` with inverse `(u, n) ↦ u + n•π`. This is
  upgraded to a `Representation.Equiv` onto `ρ_{𝒪ˣ}.prod ρ_ℤ`, then composed with the canonical
  `biprod.uniqueUpToIso … (Rep.binaryBiconeIsBilimit _ _)`. Two spec lemmas pin the data:
  `hom ≫ biprod.snd = (unitsShortComplex K L).g` (that is, `v_L`), and the first component equals
  `unitsRetraction`. Together they determine the iso, so a downstream user cannot be fooled by an
  opaque choice. The helper statements match the node text: `v_K(π)=1`, `v_L(π)=e·1=1` for
  `e=1`, `σπ=π`, `v_L(xπ^{-v_L x})=0`, and equivariance from `v_L∘σ=v_L`. All 16 helpers are in
  the node's `\lean{}` list.
- *Stack.* No cohomology here. The objects are CFT_clean / Mathlib `Rep ℤ Gal(L/K)` modules, the
  same ones `unitsShortComplex` uses, so they feed the profinite stack downstream.
- *Genuineness.* The proof uses only lcft-12's `addVal_algebraMap` and
  `isUnramified_iff_ramificationIdx_eq_one`, and lcft-30's `ker_addVal` and `addVal_algEquiv`.
  All four are sorry-free. `e = 1` is used where it should be (`v_L(π)=1`), and nothing is assumed.
- *Copying.* None. No Lubin–Tate.
- *Quality.* Docstrings on every public decl. Every `simp only` is terminal, and there is no
  `erw`, `change`, `convert` or `set_option`. `omit … in` trims the unused `L` instances. Non-blocking
  nits:
  - `uniformizerUnit` re-binds `(K : Type) [Field K] …` even though `K` is already a section
    variable. The re-binding is redundant and shadows the variable.
  - `units_map_integer_subtype_injective` is essentially
    `Units.map_injective Subtype.val_injective` transported through `toAdditive`, and could be
    written that way.

**Debt.** Added: none (strict 0, soft 0 in this diff). Removed: none. `annotations.json` unchanged.
**Net delta:** strict 0 → 0, soft 7 → 7 (all inherited, annotated, removable). Frontier **59 → 58**
(−1).

**Lesson (field note; from the worker's notes, confirmed in review).** The statement of
`unitsRepIsoBiprod` mixes two instance paths. `Rep.ofAlgebraAutOnUnits K L` elaborates its
`AlgEquiv` over `CommRing.toCommSemiring K`, while `integerUnitsRep` and `Rep.trivial` sit over
`Semifield.toCommSemiring K`. As a result, `simp` and `rw` with `biprod.lift_fst`/`lift_snd` and
the `Iso` lemmas fail to match syntactically on this iso. The spec lemmas instead use term-mode
`(Category.assoc _ _ _).trans (congrArg _ (biprod.lift_snd _ _))`, which unifies at default
transparency, and need no flag. Downstream (lcft-35/36) should do the same rather than reach for
`erw`. Also: going through `Representation.Equiv` onto `ρ.prod` and then
`biprod.uniqueUpToIso … Rep.binaryBiconeIsBilimit` is the clean way to build an *explicit* iso into
a `Rep` biproduct.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, merge of `main` through lcft-31 (worker)

**Scope.** Worker merge of local `main` = `52d07f4` (after `lcft-31-units-split`) into the
approved lcft-52 branch `f1b87da`. Lean files, `content.tex` and lcft-31's task file auto-merged;
`InvariantMap/Order.lean` is unchanged from the approved revision and lcft-31's
`UnitsCohomology/Basic.lean` came in intact. Conflicts resolved: `TechDebt.md` (both Part III log
sides kept, mirror re-synced) and `dashboard/SUMMARY.md` (regenerated on the merged tree).
`scripts/.sorry-baseline` auto-merged to 58 (both sides said 58) but the merged tree has 57; it was
re-derived with `sorry_census.py --set-baseline` → 57.

**Debt.** Added: 0. Removed: 0. Census 57 = 58 on `main` − 1 (`InvariantMap.Order` 5 → 4);
soft 12 = 7 on `main` + 5 (lcft-52). Strict 0 → 0.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-31; verdict approve)

**Scope.** Branch head `896af3f`, the worker merge of local `main` = `52d07f4` (lcft-31-units-split)
into the approved branch `f1b87da`. `origin/main` (`fb45305`) lags local `main`, so
`origin/main...HEAD` also shows lcft-31's already-approved `UnitsCohomology/Basic.lean` and task
file. Against local `main` the merge-base is `52d07f4` and `main...HEAD` is exactly lcft-52 (7
files: `Order.lean` +652/−2, `content.tex` (only the `thm:exists-tateTrivial-units-subgroup`
node), `SUMMARY.md`, `annotations.json` (the four lcft-52 keys), baseline, task file, this ledger).
`git diff 1ec9460 HEAD -- InvariantMap/Order.lean` is empty: the Lean is still the approved
revision. `git diff main HEAD -- LocalClassFieldTheory/` touches only `Order.lean`, so lcft-31's
`UnitsCohomology/Basic.lean` came in intact. The pinned signature of
`LocalField.exists_tateTrivial_unitsSubgroup` is untouched.

**Gate.** Re-run by the reviewer on `896af3f`: `LOCAL-CFT GATE PASS`. Build green (5163 jobs);
478 decls swept, 67 reach `sorryAx`, none of them lcft-52's. Census 57 ≤ baseline 57, and the
baseline was re-derived rather than taken from the auto-merge (both sides said 58). Anchoring and
naming OK; 55 standard-linter notices, all `declaration uses 'sorry'`. `generate.py` reproduces
`SUMMARY.md` byte-identically and the tree is clean afterwards. `annotations.json` parses. The
mirror table matches: 57 in 9 files; strict 0; soft 12 = Order 5 · Layers 4 · Galois 2 · Basic 1.

**Checks (Lean unchanged, so re-confirmed rather than re-derived).** Statement faithful to the node
(open, finite-index `Subrepresentation` of `integerUnitsRep K L`, `TateTrivial`); profinite /
`TateCohomology` stack via lcft-34's `isZero_of_isComplete_filtration` and CFT_clean's
`tateTrivial_of_groupCohomology_vanishing`; nothing copied, no Lubin–Tate; no sorried helper, so
the `\leanok` pair is earned. Diff-scan of the new `Order.lean` lines: no `erw`, `set_option`,
respectTransparency or seam; the five soft markers are the four idiomatic `convert` closers and the
one removable `Rep.mkIso` `change`, all already annotated.

**Debt.** Added: 0. Removed: 0. `annotations.json` unchanged by this review.
**Net delta of this re-review: strict 0 → 0, soft 12 → 12.** For the whole task against
`main@52d07f4`: strict 0 → 0, soft 7 → 12 (+5, all `InvariantMap.Order`; the `hsq` + `simp only`
fix for the `Rep.mkIso` `change` remains an open worker follow-up).
**Frontier:** 58 → 57 (−1, `InvariantMap.Order` 5 → 4).

**Merge note.** `main` is still `52d07f4`, so the branch fast-forwards. Land now; this is the
ninth review of an unchanged proof.

### 2026-10-30 — task lcft-17-layer-coeff-iso-inf-res (re-review after merge `15b5fe3`; verdict approve)

**Scope.** The orchestrator merged local `main` `52d07f4` (lcft-31) into the branch to resolve a
merge race. `origin/main` is stale (`fb45305`), so `origin/main...HEAD` also shows lcft-31's
`UnitsCohomology/Basic.lean`. The true base is local `main`. `git diff main...HEAD` equals
`git diff main HEAD`, and it shows only the lcft-17 work: `Foundations/Layers.lean` (the bodies of
`layerCohH2UnitsIso_inf`/`_res`, the two anchored sorry-free helpers, and the retired `convert`),
node `thm:layer-coeff-iso-inf-res`, the baseline 58 → 56, `SUMMARY.md`, the annotation-key
deletion and the task file. `git diff 52d07f4 15b5fe3` does not touch `UnitsCohomology/Basic.lean`,
so lcft-31's Lean came through the merge byte-identical. The merge resolution added no Lean change.

**Gate.** Re-run by the reviewer on `15b5fe3`: `LOCAL-CFT GATE PASS`. The axiom sweep covered 405
decls, 66 of which reach `sorryAx`. Anchoring and naming are OK. There are 54 standard-linter
notices on own modules, all `declaration uses 'sorry'`. `generate.py` regenerates `SUMMARY.md`
byte-identically.

**Faithfulness / stack / copying / genuineness / quality: PASS.** The Lean is unchanged since the
approved `6656a50`, and the reviewer re-read it. The pinned signatures are untouched. The proofs
are profinite `layerInf`/`layerRes` against `galoisUnitsMap`, using real `map_comp`/`map_congr`
functoriality. The `let :=` → `letI` nit from the previous entry still stands and does not block.

**Debt.** Added: 0. Removed: 0. **Net delta vs. `main`: strict 0 → 0, soft 7 → 6**
(Foundations.Layers 4 → 3, from the `isIso_map_of_mulEquiv` `convert` retired at `78f9ab5`).
Frontier **58 → 56** (−2; `Foundations.Layers` is now sorry-free). The mirror table was re-synced
at this tip. `annotations.json` is consistent: five soft keys, all `removable:true`.

**Lesson (process).** After a merge race, review against local `main`, not `origin/main`: the
remote ref can lag, and then the diff picks up unrelated, already-approved work. Confirm the merge
added no Lean of its own by checking `git diff <main> <merge>` per Lean file.

### 2026-10-30 — task lcft-21-unramified-splitting (review; verdict approve)

**Scope.** Worker commit `2c0c98f` on `fb45305` (= `origin/main` in this worktree). Files:
`Unramified/Basic.lean` (+329/−7: bodies of the three pinned theorems and 11 new sorry-free
helpers), `\leanok` on `thm:unramified-splitting-field` and `thm:unramified-isGalois` (statement and proof)
plus a Lean-route paragraph in the first proof, the baseline (59 → 56), `SUMMARY.md`, and the
task file. **No pinned signature changed** (checked in the diff: the three statements are
byte-identical, only `:= sorry` became `:= by …`).

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 397 decls swept, 66 reach `sorryAx`.
Census 56 ≤ baseline 56. Every sorry is anchored, there is no umbrella namespace, and there are 54
standard-linter notices, all `declaration uses 'sorry'`. `lake env lean` on the module with the
lakefile options shows only the 7 remaining sorry warnings. A scratch `#print axioms` on
`IsUnramified.isSplittingField`, `isUnramified_of_isSplittingField`, `IsUnramified.isGalois`,
`IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete` and `nodup_roots_X_pow_sub_X` gives
`[propext, Classical.choice, Quot.sound]` for each. `generate.py` leaves `SUMMARY.md` byte-identical.

**Checks.**
- *Statement.* The node says: degree-`n` `L/K` is unramified iff `L` is a splitting field of
  `X^{q^n} - X`, and unramified implies Galois. The Lean statements say exactly that:
  `IsSplittingField K L (X ^ (Nat.card 𝓀[K] ^ finrank K L) - X)` in both directions, and
  `IsGalois K L`. The helpers are general, correctly stated lemmas (no hidden hypotheses).
  Faithful.
- *Stack.* No cohomology in these nodes; Mathlib field theory and adic completeness only. N/A.
- *Copying.* None. The Teichmüller lift is a hand-written `a^(N^k)` limit; no Lubin–Tate.
- *Genuineness.* Real proofs. `IsAdicComplete 𝓂[L] 𝒪[L]` is Mathlib's instance, not an
  assumption. The splitting direction counts `q^n` distinct lifted roots against
  `natDegree = q^n`. Generation goes by `[K(x):K] ≥ [ℓ:k] = n` for the lift `x` of a primitive
  element. The converse injects the `q^n` roots into `ℓ` (simplicity mod `𝔪`) and gets `n ≤ f`,
  then uses `e·f = n`. Galois follows from separability via `nodup_roots_iff_of_splits`.
  `\leanok` is earned.
- *Quality.* Docstrings on every new decl, no `erw`, no `set_option`, the linter is clean, and
  mid-proof `simp only … at` lists are explicit. Non-blocking follow-ups:
  (a) the soft `convert` below;
  (b) `rw [h3, pow_one] at *` in the same lemma; replace with
      `have h1 : f 1 - x ∈ maximalIdeal R := by simpa using hx 1` and `rw [h3]` (reviewer-verified
      in the same scratch copy);
  (c) the preamble `q, n, hq, hn, hN1, hN` is copied verbatim into all three theorems; factor it
      into a `natCast_card_pow_finrank_mem_maximalIdeal` helper;
  (d) the module docstring's "Main declarations" doesn't list the new results.
  The task note "No new debt" is true only for strict debt: one soft `convert` was added.

**Debt added:** strict none. Soft +1:
`Unramified.Basic::convert::_root_.IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete`,
annotated as removable with the verified `sub_add_sub_cancel` replacement. Unscanned: two helpers
duplicate `Mathlib.RingTheory.Henselian`, which is not prebuilt here (see the mirror note and the
Part II field note). **Debt removed:** none. **Net delta:** strict 0 → 0, soft 7 → 8.
**Frontier:** 59 → 56 (−3; Unramified.Basic 10 → 7).

**Merge note.** Local `main` is now `52d07f4` (lcft-31). `git merge-tree` shows conflicts only in
generated files (`scripts/.sorry-baseline`, `dashboard/SUMMARY.md`) and, once this entry lands, in
this ledger's Part III tail and the mirror table. Resolve by keeping both log entries, setting the
baseline to 55, and regenerating the dashboard. There is no Lean conflict: lcft-31 touches only
`UnitsCohomology/Basic.lean`.

### 2026-10-30 — task lcft-21-unramified-splitting, re-review after the merge of `main` through lcft-31 (verdict approve)

**Scope.** Merge commit `d65f57b` = worker `2c0c98f` + ledger `d114dbb`, merged with local `main`
`52d07f4` (lcft-31). (`origin/main` in this worktree is stale at `fb45305`; the review diff is
taken against local `main`.) Against `main`, the tree differs only in lcft-21's own files:
`Unramified/Basic.lean`, the two `\leanok` nodes, baseline, `SUMMARY.md`, `annotations.json`, the
task file and this ledger. `git diff 2c0c98f HEAD -- LocalClassFieldTheory` touches only
`UnitsCohomology/Basic.lean` (lcft-31's content, byte-identical to `main`). So the merge resolved
with no Lean conflict, as the previous entry predicted. The pinned signatures of
`IsUnramified.isSplittingField`, `isUnramified_of_isSplittingField` and `IsUnramified.isGalois`
are still byte-identical to the scaffold.

**Gate.** Re-run by the reviewer on `d65f57b`: `LOCAL-CFT GATE PASS`. 425 decls swept, 65 reach
`sorryAx`. Census 55 ≤ baseline 55. Every sorry is anchored, there is no umbrella namespace, and
the 53 standard-linter notices are all `declaration uses 'sorry'`. `python3 dashboard/generate.py`
leaves `SUMMARY.md` byte-identical (the tree stays clean), and the mirror table above agrees with
it.

**Checks.** The statement, stack, copying and genuineness findings of the previous entry carry
over unchanged, because the Lean under review is byte-identical to `2c0c98f`. In particular, all
three theorems match `thm:unramified-splitting-field` / `thm:unramified-isGalois`, there is no
cohomology, and nothing is assumed beyond Mathlib's `IsAdicComplete` instance. Quality follow-ups
(a)–(d) from the previous entry are still open and non-blocking: the soft `convert` at line 200,
`rw [h3, pow_one] at *` at line 222, the triplicated `q/n/hN` preamble, and the module docstring.

**Debt added:** none. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 8 → 8. That is
lcft-21's +1 soft `convert`, already annotated, now reflected on the merged tree. **Frontier:**
58 on `main` → 55 (−3; Unramified.Basic 10 → 7).

### 2026-10-30 — task lcft-21-unramified-splitting, re-review after the merge of `main` through lcft-17 (verdict approve)

**Scope.** Merge commit `03bd7fb` = ledger `311bb0e` merged with local `main` `e3a1619`
(lcft-17). `origin/main` in this worktree is still stale at `fb45305`, so the review diff is again
taken against local `main`. Against `main`, the only Lean file that differs is
`Unramified/Basic.lean`, and `git diff 2c0c98f HEAD -- LocalClassFieldTheory/Unramified` is
empty. So the Lean under review is byte-identical to the worker commit already reviewed twice, and
the merge added no Lean of its own. The non-Lean differences from `main` are lcft-21's own: the two
`\leanok` nodes plus the Lean-route paragraph, baseline 53, `SUMMARY.md`, the single added
`annotations.json` key (none of lcft-17's retired keys came back), the task file, and this ledger
(lcft-17's entries were kept; the mirror was re-synced by the merger and agrees with the
regenerated dashboard).

**Gate.** Re-run by the reviewer on `03bd7fb`: `LOCAL-CFT GATE PASS`. 427 decls swept, 63 reach
`sorryAx`. Census 53 ≤ baseline 53. Every sorry is anchored, there is no umbrella namespace, and
the 51 standard-linter notices are all `declaration uses 'sorry'`. `python3 dashboard/generate.py`
leaves `SUMMARY.md` byte-identical.

**Checks.** The Lean is unchanged, so the statement, stack, copying and genuineness findings
carry over: the pinned signatures still match `thm:unramified-splitting-field` and
`thm:unramified-isGalois`, there is no cohomology, there is no Lubin–Tate content, and the only
thing taken from Mathlib is its `IsAdicComplete` instance. Quality follow-ups (a)–(d) are still
open and non-blocking:
- the soft `convert` at line 200;
- `rw [h3, pow_one] at *` at line 222;
- the `q/n/hN` preamble, still copied into all three theorems;
- the module docstring's "Main declarations", which doesn't list the new results.

**Debt added:** none in this merge. **Debt removed:** none. **Net delta vs. current `main`:**
strict 0 → 0, soft 6 → 7. The +1 is lcft-21's annotated, removable `convert`. `main`'s soft count
fell from 7 to 6 when lcft-17 retired `isIso_map_of_mulEquiv`. **Frontier:** 56 on `main` → 53
(−3; Unramified.Basic 10 → 7).

### 2026-10-30 — task lcft-22-frobenius (review; verdict approve)

**Scope.** Worker commit `6b88aff` on `main` = `origin/main` = `c32bd1a`. Files:
`Unramified/Basic.lean` (+77/−10: bodies of the five pinned theorems and five new sorry-free
helpers placed immediately above their users), `content.tex` (`\lean{}` lists of
`def:gal-residue-hom`, `thm:gal-residue-bijective`, `def:frobenius`, `thm:frobenius-generator`
extended; `\leanok` on the last three nodes' statements and proofs; `thm:frobenius-generator`
gains `\uses{thm:gal-residue-bijective}`, which matches its new proof), baseline 53 → 48,
`SUMMARY.md`, task file. **No pinned signature changed** (each hunk only turns `:= sorry` into
`:= by …`).

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 434 decls swept, 58 reach `sorryAx`;
census 48 ≤ baseline 48; anchoring and naming OK; 46 standard-linter notices (= 51 − 5, all
`declaration uses 'sorry'`; the new lines add no lint). A scratch `#print axioms` on the five
pinned theorems, the five helpers, `frobenius` and `isArithFrobAt_frobenius` gives
`[propext, Classical.choice, Quot.sound]` for each. `generate.py` leaves `SUMMARY.md` byte-identical.

**Checks.**
- *Statement faithfulness.* `galResidueHom_bijective` is bijectivity of the reduction
  `Gal(L/K) →* Gal((𝒪[L]⧸𝓂[L])/(𝒪[K]⧸𝓂[K]))` under `IsUnramified` (node: "is an isomorphism").
  `eq_frobenius` is uniqueness of an `IsArithFrobAt 𝒪[K] σ 𝓂[L]` element (node: Frob is canonical
  in the unramified case). `zpowers_frobenius`/`orderOf_frobenius`/`isCyclic` are exactly
  "generates", "order `n = [L:K]`", "cyclic". The helpers are true general lemmas with no hidden
  hypotheses: surjectivity for `[IsGalois K L]`; `#Gal(ℓ/k) = f(L/K)`; the representative formula
  (`rfl`); "an arithmetic Frobenius reduces to `x ↦ x^q`"; "`Frob` reduces to
  `FiniteField.frobeniusAlgEquivOfAlgebraic`". All anchored in the right node. PASS.
- *Stack.* No cohomology in these nodes (Mathlib Galois/Frobenius API only). N/A, PASS.
- *Copying.* None; no Lubin–Tate. The route is the node's own sketch (stabilizerHom
  surjectivity + order count; generation via `𝔽_{q^n}/𝔽_q`). PASS.
- *Genuineness.* Real proofs. Surjectivity is Mathlib's `Ideal.Quotient.stabilizerHom_surjective`
  (needs `IsGalois`, discharged by lcft-21's sorry-free `IsUnramified.isGalois`). The counting uses
  `FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow`, `IsGalois.card_aut_eq_finrank` and
  lcft-12's `isUnramified_iff_inertiaDeg_eq_finrank`. Uniqueness goes through injectivity, not an
  assumed lemma. `\leanok` is earned on all three nodes. PASS.
- *Quality.* Docstrings on every new decl; no `erw`, `change`, `convert`, `set_option`; the one
  non-terminal `simp only [zpow_natCast, map_pow]` is an explicit list. PASS, with non-blocking
  nits:
  (a) `isCyclic`'s body (nested `have … := by rw …; trivial; exact this`) can be the one-liner
      `isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, h.zpowers_frobenius⟩` (after `have :=
      h.isGalois`), and `orderOf_frobenius`'s `fun σ => by rw [h.zpowers_frobenius]; trivial` can be
      `fun σ => h.zpowers_frobenius ▸ Subgroup.mem_top σ`. Both reviewer-verified in a scratch file
      with the lakefile options, no warnings.
  (b) `galResidueHom_frobenius` carries three `letI`s in its *statement* (`Ideal.Quotient.field`
      is not an instance, and `frobeniusAlgEquivOfAlgebraic` needs `Field`/`Fintype`). This is
      acceptable as a helper, but if it is upstreamed, prefer stating it pointwise (which is
      `galResidueHom_apply_of_isArithFrobAt`) or over `𝓀[·]`.
  (c) The tactic-mode `let : Field … := Ideal.Quotient.field _` lines would read better as
      `letI` (the same house-style nit as lcft-17).
  (d) The module docstring's "Main declarations" still omits the lcft-21/22 results.

**Debt added:** none (strict 0, soft 0 in this diff). **Debt removed:** none (the lcft-21 soft
`convert` in `exists_pow_eq_self_sub_mem_of_isAdicComplete` is still open; the worker did not touch
it). `annotations.json` unchanged. **Net delta:** strict 0 → 0, soft 7 → 7. **Frontier:** 53 → 48
(−5; Unramified.Basic 7 → 2, leaving only the two `Compositum` sorries).

**Lesson (field note).** For a finite residue extension, `#Gal(ℓ/k) = [ℓ:k]` is a one-line `rw`
with no `IsGalois` instance search on `ℓ/k`: use
`Nat.card_congr (Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k ℓ))`
and `Fintype.card_fin`, after installing `Field` on both quotients via `Ideal.Quotient.field`
and `Fintype.ofFinite` on `k`. Then `Surjective.bijective_of_nat_card_le` turns surjectivity plus
the order count into bijectivity. To compare two automorphisms of `L`, compare their reductions and
use `galResidueHom_bijective.1`.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, merge of `main` through lcft-17 (worker)

**Scope.** Worker merge of local `main` = `e3a1619` (after `lcft-17-layer-coeff-iso-inf-res`) into
the approved lcft-52 branch `bfd59ff`. Lean files, `content.tex` and `annotations.json` auto-merged
(the merged `annotations.json` drops lcft-16's retired `isIso_map_of_mulEquiv` key and keeps
lcft-52's four `InvariantMap.Order` keys). `InvariantMap/Order.lean` is unchanged from the approved
revision and lcft-17's `Foundations/Layers.lean` came in intact. Conflicts resolved: `TechDebt.md`
(all Part III log sides kept, mirror re-synced, open-debt list merged), `dashboard/SUMMARY.md`
(regenerated on the merged tree) and `scripts/.sorry-baseline` (true conflict 57 vs 56; re-derived
with `sorry_census.py --set-baseline` → 55, picking neither side).

**Debt.** Added: 0. Removed: 0. Census 55 = 56 on `main` − 1 (`InvariantMap.Order` 5 → 4);
soft 11 = 6 on `main` + 5 (lcft-52). Strict 0 → 0.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-17; verdict approve)

**Scope.** Branch head `868f841`, the worker merge of local `main` = `e3a1619` (lcft-17) into the
approved branch `bfd59ff`. `origin/main` (`fb45305`) is stale again, so `origin/main...HEAD` also
shows the already-approved lcft-17 (`Foundations/Layers.lean`) and lcft-31
(`UnitsCohomology/Basic.lean`) work. Against local `main` the merge-base is `e3a1619`, and
`main...HEAD` is exactly lcft-52: `Order.lean` +652/−2, the `thm:exists-tateTrivial-units-subgroup`
node, `SUMMARY.md`, the four lcft-52 annotation keys, the baseline, the task file and this ledger.
`git diff 1ec9460 HEAD -- InvariantMap/Order.lean` and `git diff e3a1619 HEAD -- Foundations/` are
both empty. So the Lean is still the approved revision, and lcft-17 came through byte-identical.
The `annotations.json` auto-merge dropped lcft-16's `isIso_map_of_mulEquiv` key. That is correct:
`main` retired the `convert` at `78f9ab5`, and the scanner no longer reports it.

**Gate.** Re-run by the reviewer on `868f841`: `LOCAL-CFT GATE PASS`. Build green; 480 decls swept,
65 reach `sorryAx`, none of them lcft-52's. Census 55 ≤ baseline 55. The baseline was re-derived
by the worker on a true conflict (57 vs 56), not taken from either side. Anchoring and naming are
OK. There are 53 standard-linter notices, all `declaration uses 'sorry'`. `generate.py`
reproduces `SUMMARY.md` byte-identically, and the tree is clean afterwards. The mirror table matches:
55 in 8 files; strict 0; soft 11 = Order 5 · Layers 3 · Galois 2 · Basic 1.

**Checks (Lean unchanged, so re-confirmed).** The statement was re-read against the node. It is
an open, finite-index `Subrepresentation (integerUnitsRep K L).ρ` with
`groupCohomology.TateTrivial (Rep.of V.toRepresentation)`. CFT_clean's `TateTrivial` is
`∀ H ≤ G, ∀ n : ℤ, IsZero (tateCohomology (Rep.res H.subtype A) n)`, exactly "Ĥ^q(H,V)=0 for every
subgroup and every q". The stack is right: lcft-34's `isZero_of_isComplete_filtration`, then
CFT_clean's `tateTrivial_of_groupCohomology_vanishing`. Nothing is copied and there is no
Lubin–Tate. No helper is sorried, so the `\leanok` pair is earned. No strict marker; the five soft
markers are unchanged and annotated.

**Ledger housekeeping.** Part IV had two entries headed "M4". The lcft-52 `exists_pow_mul_le_one`
entry is renumbered **M5**. Downstream references to "M4" mean `isIso_map_of_mulEquiv`.

**Debt.** Added: 0. Removed: 0. `annotations.json` unchanged by this review.
**Net delta of this re-review: strict 0 → 0, soft 11 → 11.** For the whole task against
`main@e3a1619`: strict 0 → 0, soft 6 → 11 (+5, all `InvariantMap.Order`). The `hsq` +
`simp only` fix for `InvariantMap.Order::change::exists_tateTrivial_unitsSubgroup` is still an open
worker follow-up.
**Frontier:** 56 → 55 (−1, `InvariantMap.Order` 5 → 4).

**Lesson (process).** This is the tenth review of an unchanged proof (counting as the lcft-31 entry did), all caused by merge races.
Each one costs a full gate run (~10 min) and a ledger conflict. Land an approved branch
*immediately* after approval, before the next sibling merges, or have the orchestrator serialise
merges. A merge-only re-review needs exactly three checks: `git diff <approved-rev> HEAD` on the
task's Lean is empty; `git diff <main> HEAD` touches only the task's files; and the baseline and
`SUMMARY.md` are re-derived rather than auto-merged.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, merge of `main` through lcft-21 (worker)

**Scope.** Worker merge of local `main` = `c32bd1a` (after `lcft-21-unramified-splitting`) into the approved
lcft-52 branch `d0e05a6`. Lean files, `content.tex` and `annotations.json` auto-merged: lcft-21
touches only `Unramified/Basic.lean`, two blueprint nodes and one annotation key, lcft-52 only
`InvariantMap/Order.lean`, its node and its four keys. `InvariantMap/Order.lean` is unchanged from
the approved revision. Conflicts resolved: `TechDebt.md` (all Part III log sides kept, mirror
re-synced, open-debt lists merged, the unscanned-debt note kept, the duplicate Part IV "M5"
resolved by renumbering lcft-21's Teichmüller entry **M6**), `dashboard/SUMMARY.md` (regenerated
on the merged tree) and `scripts/.sorry-baseline` (true conflict 55 vs 53; re-derived with
`sorry_census.py --set-baseline` → 52).

**Debt.** Added: 0. Removed: 0. Census 52 = 53 on `main` − 1 (`InvariantMap.Order` 5 → 4);
soft 12 = 7 on `main` + 5 (lcft-52). Strict 0 → 0.

**Gate.** Run by the worker on the merge commit `c30bae1`: `LOCAL-CFT GATE PASS`. 502 decls swept,
62 reach `sorryAx`. Census 52 ≤ baseline 52. Anchoring and naming OK; 50 standard-linter notices,
all `declaration uses 'sorry'`.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-21; verdict approve)

**Scope.** Branch head `a5ca225` = the worker merge `c30bae1` of local `main` = `c32bd1a` (lcft-21)
into the approved branch `d0e05a6`, plus a ledger-only commit. `origin/main` = `main` = `c32bd1a`,
so `origin/main...HEAD` is exactly lcft-52 this time: `Order.lean` +652/−2, the
`thm:exists-tateTrivial-units-subgroup` node, `SUMMARY.md`, the four lcft-52 annotation keys, the
baseline, the task file and this ledger. The three merge-only checks: `git diff 1ec9460 HEAD --
InvariantMap/Order.lean` is empty (Lean = the approved revision); `git diff main HEAD` touches only
the seven lcft-52 files (lcft-21's `Unramified/Basic.lean` came through byte-identical); the
baseline (52) and `SUMMARY.md` were re-derived on the merged tree, not auto-merged.

**Gate.** Re-run by the reviewer on `a5ca225`: `LOCAL-CFT GATE PASS`. 502 decls swept, 62 reach
`sorryAx`, none of them lcft-52's (the four `sorry`s left in `Order.lean` belong to sibling
tasks lcft-53/54/55). Census 52 ≤ baseline 52; dashboard fresh and census-agreeing; anchoring and
naming OK; 50 standard-linter notices, all `declaration uses 'sorry'`. `generate.py` leaves the
tree clean. Mirror matches: 52 in 8 files; strict 0; soft 12 in 5 files.

**Checks (Lean unchanged, re-confirmed).** Statement still the node's: open, finite-index
`Subrepresentation (integerUnitsRep K L).ρ` with `groupCohomology.TateTrivial`; profinite/CFT_clean
stack; no copying, no Lubin–Tate; no sorried helper, so `\leanok` stays earned; no strict marker.

**Debt.** Added: 0. Removed: 0. `annotations.json` unchanged by this review.
**Net delta of this re-review: strict 0 → 0, soft 12 → 12.** For the whole task against
`main@c32bd1a`: strict 0 → 0, soft 7 → 12 (+5, all `InvariantMap.Order`, annotated; the `hsq` +
`simp only` fix for `InvariantMap.Order::change::exists_tateTrivial_unitsSubgroup` remains an open
worker follow-up).
**Frontier:** 53 → 52 (−1, `InvariantMap.Order` 5 → 4).

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, merge of `main` through lcft-22 (worker)

**Scope.** Worker merge of local `main` = `7e4d5fc` (after `lcft-22-frobenius`) into the approved
lcft-52 branch `133eb41`. Lean files, `content.tex` and `annotations.json` auto-merged. Conflicts
were bookkeeping only: `scripts/.sorry-baseline` (52 vs 48 → re-derived 47 on the merged tree),
`dashboard/SUMMARY.md` (regenerated with `generate.py`), and `TechDebt.md` (mirror re-synced,
notice list unioned, both log entries kept).
**Gate.** `LOCAL-CFT GATE PASS` on the merged tree: 509 decls swept, 57 reach `sorryAx`; census 47 ≤
baseline 47; anchoring and naming OK; 45 standard-linter notices, all `declaration uses 'sorry'`.
**Debt added/removed:** none in this merge. Strict 0 → 0; soft 7 on `main` → 12 (+5, lcft-52's
annotated `InvariantMap.Order` sites, unchanged). **Frontier:** 48 on `main` → 47 (−1,
`InvariantMap.Order` 5 → 4).

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-22; verdict approve)

**Scope.** Branch head `bde271b` is the worker merge of local `main` `7e4d5fc` (lcft-22) into the
approved branch `133eb41`. `origin/main` is stale (`c32bd1a`, behind local `main`), so
`origin/main...HEAD` also shows lcft-22's already-approved `Unramified/Basic.lean`, its blueprint
nodes and its task file. The review was done against local `main`: `main...HEAD` is exactly the seven
lcft-52 files. Merge-only checks: `git diff 1ec9460 HEAD -- InvariantMap/Order.lean` is empty, so the
Lean is the approved revision. Baseline 47 and `SUMMARY.md` were re-derived on the merged tree, and
`generate.py` leaves the tree clean.

**Gate.** Re-run by the reviewer on `bde271b`: `LOCAL-CFT GATE PASS`. 509 decls swept, 57 reach
`sorryAx`, none of them lcft-52's. Census 47 ≤ baseline 47. Anchoring and naming OK. There are 45
standard-linter notices, all `declaration uses 'sorry'`.

**Checks (Lean unchanged, re-confirmed).** The statement still matches
`thm:exists-tateTrivial-units-subgroup`: an open, finite-index, Galois-stable
`Subrepresentation (integerUnitsRep K L).ρ` with `groupCohomology.TateTrivial`. It uses the
CFT_clean/profinite stack. There is no copying and no Lubin–Tate. No helper is sorried, so the
`\leanok` is earned. No strict marker.

**Debt.** Added: 0. Removed: 0. `annotations.json` is unchanged by this review.
**Net delta of this re-review: strict 0 → 0, soft 12 → 12.** For the whole task against
`main@7e4d5fc`: strict 0 → 0, soft 7 → 12 (+5, all in `InvariantMap.Order` and annotated). The
`hsq` + `simp only` retirement of `InvariantMap.Order::change::exists_tateTrivial_unitsSubgroup`
is still an open worker follow-up. **Frontier:** 48 → 47 (−1, `InvariantMap.Order` 5 → 4).

### 2026-10-30 — task lcft-23-unramified-of-degree (review; verdict approve)

**Scope.** Worker commit `e0cfa29` on top of `c32bd1a`, against `origin/main`. The only Lean file
touched is `Unramified/MaximalUnramified.lean`. It fills the four `thm:unramified-of-degree`
sorries (`finrank_unramifiedOfDegree`, `isUnramified_unramifiedOfDegree`, `eq_unramifiedOfDegree`,
`unramifiedOfDegree_le_iff`) and adds five helpers, all anchored in `\lean{}`:
- `Polynomial.separable_X_pow_sub_X_of_isUnit`, `separable_X_pow_card_pow_sub_X`,
  `exists_isSplittingField_finrank_eq` and `isSplittingField_unramifiedOfDegree`, anchored in
  `thm:unramified-of-degree`;
- the instance `finiteDimensional_unramifiedOfDegree`, anchored in `def:unramified-of-degree`.

Both nodes are now `\leanok`, and the theorem gained a proof environment that matches the Lean
route. The one signature change is `omit [IsSepClosure K Ω]` on `eq_unramifiedOfDegree`. That
drops an unused instance hypothesis, so the statement is strictly more general and keeps the same
explicit arguments; it is accepted.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 436 decls swept, 58 reach `sorryAx`,
census 49 ≤ baseline 49. Every sorry is anchored, there is no umbrella namespace, and compiling the
module emits only the five `declaration uses 'sorry'` warnings (the `thm:gal-max-unramified`
decls). Reviewer `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all four
filled decls, the five helpers and `unramifiedOfDegree`.

**Checks.**
- *Statements.* All four pinned statements are unchanged apart from the `omit`, and they match the
  node: `[Kₙ:K] = n`; unramified for any compatible structure; every unramified `L ⊆ Ω` equals
  `K_{[L:K]}`; and `Kₘ ≤ Kₙ ↔ m ∣ n` for `m, n ≥ 1`.
- *Stack.* There is no cohomology in this node.
- *Copying.* No Lubin–Tate content and nothing copied: the existence proof is the textbook
  lift-an-irreducible-residue-polynomial argument.
- *Genuineness.* The existence step is a real proof: it builds `AdjoinRoot F'` and gets
  `n ≤ f ≤ [L:K] ≤ n` from `ramificationIdx_mul_inertiaDeg` and the residue minpoly. Uniqueness
  and unramifiedness reduce to lcft-21's `IsUnramified.isSplittingField` /
  `isUnramified_of_isSplittingField` via `valuativeRel_eq_valuativeRelOfFinite` plus `subst`. All
  of these are axiom-clean.

**Debt added:** one soft `change`,
`Unramified.MaximalUnramified::change::exists_isSplittingField_finrank_eq`. It is removable: the
reviewer verified a `rw [aeval_def, ← Subring.coe_subtype, hom_eval₂, …]` replacement, now in
Part II and annotated. Also untracked: a bare `simp only` used as a beta step in `hℓ`;
`beta_reduce` is reviewer-verified as a drop-in. **Debt removed:** none. **Net delta:** strict
0 → 0, soft 7 → 8. **Frontier:** 53 → 49 (−4; Unramified.MaximalUnramified 9 → 5); after merging `main`
(lcft-22, 48) the combined census is 44.

**Follow-ups (non-blocking).**
- (a) Apply the verified `rw` for the soft `change`.
- (b) Replace the bare `simp only` with `beta_reduce`.
- (c) The new global instance `finiteDimensional_unramifiedOfDegree` makes the `haveI :
  FiniteDimensional …` binder in `frobeniusMaximalUnramified_apply`'s statement redundant. That
  statement belongs to another task, so it is left alone here. Drop the binder when that task is
  worked.
- (d) `Polynomial.separable_X_pow_sub_X_of_isUnit` is a characteristic-free generalisation of
  Mathlib's `galois_poly_separable`, and is a Mathlib candidate (Part IV M7).

### 2026-10-30 — task lcft-23-unramified-of-degree, re-review after the merge of `main` = `7e4d5fc` (verdict approve)

**Scope.** Merge `2cdcd25` brings `main` (lcft-22, `6b88aff` + its ledger commit `7e4d5fc`) into
the already-approved lcft-23 branch. Against `main`, the branch diff is exactly the lcft-23
contribution: `Unramified/MaximalUnramified.lean`, `content.tex` (the two nodes made `\leanok` and
the new proof environment), the baseline, the dashboard, the annotation and this ledger. Nothing
from lcft-22 is lost or rewritten. The merge touches no Lean outside lcft-22's own
`Unramified/Basic.lean` changes. `MaximalUnramified.lean` imports that file, so the lcft-23 proofs
were rebuilt against the new `Basic`.

**Gate.** Re-run on the merged tree: `LOCAL-CFT GATE PASS`. 443 decls swept and 53 reach
`sorryAx`. Census 44 ≤ baseline 44. Every sorry is anchored, the naming lint is OK, and there are
42 standard-linter notices. A scratch `#print axioms` on the merged tree gives
`[propext, Classical.choice, Quot.sound]` for all four filled decls, the four helper theorems, the
instance `finiteDimensional_unramifiedOfDegree` and `unramifiedOfDegree`. The lcft-21 lemmas they
rely on (`IsUnramified.isSplittingField`, `isUnramified_of_isSplittingField`,
`valuativeRel_eq_valuativeRelOfFinite`) therefore still compile sorry-free after lcft-22 edited
`Basic.lean`.

**Checks.**
- *Statements.* Re-read against `thm:unramified-of-degree` and unchanged since the first review.
  The `omit [IsSepClosure K Ω]` on `eq_unramifiedOfDegree` is still sound. An unramified `L` is a
  splitting field of `X^{q^n}-X`, so all `q^n` roots of the polynomial in `Ω` already lie in `L`,
  and no separable-closure hypothesis is needed.
- *Stack, copying, genuineness.* As in the first review.

**Dashboard.** Regenerating the dashboard gives no diff. The mirror above is in sync: strict 0,
soft 8 sites in 5 modules.

**Debt.** Added: none. Removed: none. **Net delta:** strict 0 → 0, soft 8 → 8. **Frontier:** 44
(unchanged by the merge; lcft-23's own contribution is −4). Follow-ups (a)–(d) above are still
open and non-blocking.

### 2026-10-30 — task lcft-24-unramified-compositum (review; verdict approve)

**Scope.** Worker commit `a16597c`. The branch also carries the lcft-22 commits (`6b88aff` and
the ledger commit `7e4d5fc`), which were reviewed in the previous entry and are not on `origin/main`
(`c32bd1a`) yet. That is why `git diff origin/main...HEAD` shows both tasks. This entry covers
`a16597c` only. Files: `Unramified/Basic.lean` (bodies of `IsUnramified.sup` and
`frobenius_restrict`, plus two new sorry-free helpers `algebraMap_mem_integer_of_mem_integer` and
`mem_maximalIdeal_of_algebraMap_mem` placed immediately above their user). `content.tex`:
`thm:unramified-compositum` lists both helpers in `\lean{}` (multi-line list, as at lines
573/1106), gains `\uses{thm:gal-residue-bijective}` (which the proof does use) and `\leanok` on
statement and proof, and its proof sketch is expanded to the formalised route. Also the baseline
48 → 46, `SUMMARY.md` and the task file. **Signature change:** only the binder name `hN` → `_hN` in
`frobenius_restrict`. The type is unchanged and the pinned statement is untouched. The hypothesis is
mathematically unused: any arithmetic Frobenius at `𝓂[N]` satisfies the identity, and unramifiedness
is what makes `frobenius L N` canonical. Keeping the blueprint hypothesis with the `_` prefix is the
right call, not a weakening.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 443 decls swept, 56 reach `sorryAx`;
census 46 ≤ baseline 46; anchoring and naming OK; 44 standard-linter notices (= 46 − 2, all
`declaration uses 'sorry'`). `lake env lean` on `Unramified/Basic.lean` prints no warning at all:
the module is now sorry-free. A scratch `#print axioms` on `IsUnramified.sup`, `frobenius_restrict`
and `mem_maximalIdeal_of_algebraMap_mem` gives `[propext, Classical.choice, Quot.sound]`.
`generate.py` leaves `SUMMARY.md` byte-identical to the committed one.

**Checks.**
- *Statement faithfulness.* Both statements were pinned at lcft-01 and are unchanged. `sup`: `M/K`
  unramified and `N` generated by the images of `L` and `M` give `N/L` unramified. This is the node's
  "`LM/L` is unramified", with the compositum encoded by the two towers plus `fieldRange ⊔ fieldRange
  = ⊤`. `frobenius_restrict`: `Frob_{N/L}|_M = Frob_{M/K}^{f(L/K)}`, exactly the node. Neither
  assumes `ValuativeExtension M N`. The worker *derived* compatibility (integers of `M` are integral
  over `𝒪[K]`, so they have valuation `≤ 1` in `N`), so no hypothesis was smuggled in. The helpers
  are true general lemmas with no extra hypotheses. PASS.
- *Stack.* No cohomology in this node. N/A, PASS.
- *Copying.* None, and no Lubin–Tate. The route is the node's `LM = L(μ_{q^n-1})` sketch, made
  precise. PASS.
- *Genuineness.* Real proofs. `sup` proves that `N` is a splitting field over `L` of the separable
  `X^Q - X` (`Q = q^{[M:K]}`; separability from lcft-21's `nodup_roots_X_pow_sub_X`), hence
  `IsGalois L N`. Reduction `Gal(N/L) → Gal(ℓ_N/ℓ_L)` is injective: roots of `X^Q - X` with equal
  residues are equal (lcft-21's `eq_of_pow_eq_self_of_sub_mem`), and they generate `N`. So
  `[N:L] ≤ f(N/L) ≤ e·f = [N:L]`. `frobenius_restrict` compares reductions on `Gal(M/K)` through the
  lcft-22 injectivity. Every dependency is sorry-free. `\leanok` is earned. PASS.
- *Quality.* Docstrings on every new decl, and `frobenius_restrict`'s docstring states honestly that
  `hN` is unused. No `erw`, `set_option` or `change`. The `simp`/`simpa` calls are terminal or
  `simp only` with explicit lists. One soft `convert` (below). PASS, with non-blocking nits:
  (a) the helpers take `K`, `L` implicitly through `include K L in`, but neither is determined by the
      statement, so every call site has to write `(K := K) (L := L)`. Making them explicit (or
      stating the helper with only the `K → N` compatibility it actually needs) would read better
      upstream;
  (b) the long `omit […] in` lists are a symptom of the section's variable block carrying more
      instances than these lemmas need. That is acceptable here, but for upstreaming the helpers
      belong in a smaller section;
  (c) the lcft-22 nits (a)–(d) still stand. In particular the module docstring's "Main declarations"
      now also omits the compositum results.

**Debt added:** soft +1, `Unramified.Basic::convert::frobenius_restrict`. It is annotated
`removable:true` with a reviewer-verified `refine Eq.subst …` replacement (dashboard mirror,
open items). Strict +0. **Debt removed:** none. The lcft-21 soft `convert` in
`exists_pow_eq_self_sub_mem_of_isAdicComplete` is still open. **Net delta:** strict 0 → 0,
soft 7 → 8. **Frontier:** 48 → 46 (−2). `Unramified.Basic` is now sorry-free and the module drops
out of the census table.

**Lessons (field notes).**
- *Ring of integers under a non-tower map.* When `M → N` is an algebra map with no
  `ValuativeExtension M N` but `K → L → N` and `K → M` are valuative, `𝒪[M] → 𝒪[N]` still follows.
  Take the monic `𝒪[K]`-polynomial of `x ∈ 𝒪[M]` (`Algebra.IsIntegral.isIntegral`), map it to `N`,
  and apply `vle_one_of_eval_eq_zero`. Coefficients are handled by chaining
  `ValuativeExtension.vle_iff_vle` along `K → L → N`. `𝓂[N] ∩ 𝒪[M] = 𝓂[M]` then follows because
  units map to units. Reuse this instead of adding a `ValuativeExtension M N` hypothesis.
- *Unramified via the residue Galois group.* To show `N/L` unramified, show `#Gal(N/L) ≤ f(N/L)`
  through injectivity of `galResidueHom`, using `natCard_residueGal_eq_inertiaDeg` (lcft-22). The
  reverse inequality `f ≤ e·f = [N:L]` is `ramificationIdx_mul_inertiaDeg`. No inertia group or
  different is needed.
- *`convert … using 1` on a membership* is a soft marker here. The scanner-clean equivalent is
  `refine Eq.subst (motive := (· ∈ I)) (Subtype.ext ?_) h`.

### 2026-10-30 — merge of `main` into lcft-24-unramified-compositum (worker; ledger-only)

**Scope.** `git merge main` (lcft-23 on top of lcft-22) into the lcft-24 branch. The only textual
conflicts were ledger files (`TechDebt.md`, `dashboard/SUMMARY.md`, `dashboard/annotations.json`,
`scripts/.sorry-baseline`); `Unramified/Basic.lean`, `Unramified/MaximalUnramified.lean` and
`content.tex` merged cleanly. Both soft annotations (lcft-23's `change` and lcft-24's `convert`)
are kept. Dashboard regenerated on the merged tree.

**Debt.** Added: none by the merge. **Net delta:** soft 8 (main) + 1 (lcft-24) = 9 sites in 5
modules; strict 0. **Frontier:** 44 (main) − 2 (lcft-24) = 42; baseline 42.

### 2026-10-30 — task lcft-24-unramified-compositum, re-review after the merge of `main` = `37d5b65` (verdict approve)

**Scope.** Merge `ccdc0b6` brings `main` (lcft-22 + lcft-23, through ledger commit `37d5b65`) into
the already-approved lcft-24 branch. Against `origin/main`, the branch diff is now exactly the
lcft-24 contribution: `Unramified/Basic.lean` (the two filled bodies and the two helpers),
`content.tex` (`thm:unramified-compositum` gets `\leanok`, the helper `\lean{}` entries and
`\uses{thm:gal-residue-bijective}`), the baseline 44 → 42, the dashboard, one annotation, the task
file and this ledger. The worker resolved only ledger conflicts. No Lean outside lcft-24's own
decls changed. lcft-23's `MaximalUnramified.lean` imports `Basic.lean`, so the merged gate rebuilt
it against the lcft-24 `Basic`.

**Gate.** Re-run on the merged tree: `LOCAL-CFT GATE PASS`. 452 decls swept and 51 reach
`sorryAx`. Census 42 ≤ baseline 42. Every sorry is anchored, the naming lint is OK, and there are
40 standard-linter notices (= 42 − 2, all `declaration uses 'sorry'`). A scratch `#print axioms`
on the merged tree gives `[propext, Classical.choice, Quot.sound]` for `IsUnramified.sup`,
`frobenius_restrict`, `algebraMap_mem_integer_of_mem_integer` and
`mem_maximalIdeal_of_algebraMap_mem`.

**Checks.**
- *Statements.* Re-read against `thm:unramified-compositum`. They are unchanged since the first
  review. The only signature edit is still the binder rename `hN` → `_hN`, and the type is the same.
- *Stack, copying, genuineness, quality.* As in the first review. Nits (a)–(c) there remain open
  and non-blocking.

**Dashboard.** Regenerating the dashboard gives no diff. The mirror above is in sync: strict 0,
soft 9 sites in 5 modules.

**Debt.** Added: none by the merge. Removed: none. **Net delta:** strict 0 → 0, soft 9 → 9 on the
branch (main 8 + lcft-24's `convert` 1). **Frontier:** 42 (lcft-24's own contribution is −2).
The soft `Unramified.Basic::convert::frobenius_restrict` is still open as a worker follow-up, with
the reviewer-verified `refine Eq.subst …` replacement recorded in the annotation.

### 2026-10-30 — task lcft-35-units-filtration-graded (review; verdict approve)

**Scope.** Worker commit `2ce2add`, on lcft-22's approved tip `7e4d5fc`. That is also its merge base
with local `main` `37d5b65`, so `git diff origin/main...HEAD` (stale `origin/main` `c32bd1a`) also
shows lcft-22's already-reviewed commits. Only `2ce2add` was reviewed here. Files:
- `UnitsCohomology/Basic.lean` (+192/−3): the three pinned bodies plus 15 sorry-free helpers;
- `content.tex`: `\lean{}` lists extended, `\leanok` on `def:units-filtration` and on
  `thm:units-filtration-graded` (statement, and a new proof sketch);
- baseline 48 → 45, `SUMMARY.md`, and the task file.

**No pinned type changed.** The only signature edit renames the binder `h` to `_h` in
`unitsFiltrationGradedZeroIso`. The type is unchanged: degree 0 genuinely does not need
unramifiedness.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`.
- Axiom sweep: 470 decls, 55 reach `sorryAx`.
- Census 45 ≤ baseline 45. Every sorry is anchored, and there is no umbrella namespace.
- 43 standard-linter notices, all `declaration uses 'sorry'`.
- A scratch `#print axioms` on `unitsFiltration`, both graded isos and
  `subquotientEquivOfSurjective` gives `[propext, Classical.choice, Quot.sound]`.
- `generate.py` leaves `SUMMARY.md` byte-identical.

**Checks.**
- *Statement faithfulness.* The node says: `U⁰/U¹ ≅ ℓˣ`, and `Uⁱ/Uⁱ⁺¹ ≅ ℓ` via
  `1 + πⁱx ↦ x̄` for `i ≥ 1`, compatibly with `G ≅ Gal(ℓ/k)`. The pinned types still say exactly
  that, with `Rep.res galResidueHom`. Both isos are explicit `Rep.mkIso`s of the node's maps, not a
  choice of an arbitrary iso.
  - The degree-0 iso is reduction `u ↦ ū`: surjective because `𝒪_L` is local, kernel `U¹`.
  - The `i ≥ 1` iso is `1 + πⁱa ↦ ā`. It uses `π` = `uniformizerInteger`, which is the same
    `exists_irreducible.choose` as `uniformizerUnit`. The choice of `a` is pinned by
    `unitsFiltrationGradedSuccFun_eq` (uniqueness by cancellation in the domain `𝒪_L`), so the map
    is canonical.
  - The helpers are true general lemmas, with no extra hypotheses.

  PASS.
- *Stack.* No cohomology in these nodes (`Subrepresentation`/`Rep` only). PASS.
- *Copying.* None; no Lubin–Tate. PASS.
- *Genuineness.* Real proofs:
  - Galois stability is `Ideal.map_pow` plus `map_maximalIdeal_of_surjective`.
  - `𝓂_L = (π)` comes from `map_maximalIdeal_eq_pow` with `e = 1`.
  - The kernel `Uⁱ⁺¹` comes from `mul_dvd_mul_iff_left`.
  - Equivariance comes from `σπ = π` and `galResidueHom_apply_mk`.

  `\leanok` is earned on both nodes. PASS.
- *Quality.* Docstrings are on every new decl. There is no `erw`, no `set_option`, and the
  linter is clean. PASS, with non-blocking nits:
  - (a) the three soft `change`s below;
  - (b) the repeated `(@Additive.toMul 𝒪[L]ˣ) x.1` would read better as a type-ascribed `let`
    (Part II "`Additive`/`Rep` carriers");
  - (c) `units_map_residue_surjective` would be more Mathlib-like as
    `surjective_units_map_residue`, or stated over `IsLocalRing.residue`;
  - (d) `def:units-filtration` is now `\leanok`, but its "decreasing" and "complete and
    separated" clauses have no Lean lemma yet. lcft-34/36 will need `unitsFiltration_antitone`;
    anchor it there.

  The task note "No debt introduced" is true only for strict debt.

**Debt added:** strict none. Soft +3: `UnitsCohomology.Basic::change::IsUnramified.unitsFiltrationGradedSuccIso`
(3 sites), annotated `removable:true` with the reviewer-verified terms (mirror open items).
**Debt removed:** none. **Net delta:** strict 0 → 0, soft 7 → 10. **Frontier:** 48 → 45 (−3;
UnitsCohomology.Basic 6 → 3; the three left are node-2 `tateTrivial_integerUnits` and the two
downstream isos, owned by lcft-36).

**Merge note.** Against local `main` `37d5b65` (lcft-23), `git merge-tree` conflicts only in
`scripts/.sorry-baseline` and `dashboard/SUMMARY.md`. Once this entry lands, it also conflicts in
this ledger's mirror/log tail and in `annotations.json`, where both sides append a key. There is no
Lean conflict. Resolve by keeping both log entries and both annotation keys, setting the baseline
to 41, regenerating the dashboard (soft 11) and re-syncing the mirror.

**Lesson (field note).** If a `rw [foo_apply]` with `foo_apply := rfl` "did not find the pattern"
on a `→ₗ[ℤ]` map, look for an instance-path mismatch. Here it was `Int.instSemiring` against
`CommRing.toCommSemiring.toSemiring`; the error's "not type-correct under `implicit` transparency"
note is the tell. Do not reach for `change`. Close the goal with an `exact`/`refine` term
(`(Iff.of_eq (congrArg (· = 0) e)).trans ?_`, `congrArg f e`), because default-transparency
unification gets through the instance mismatch. Better still, build the hom over the same
`Module ℤ` instance as the pinned type.

### 2026-10-30 — task lcft-35-units-filtration-graded, re-review after the merge of `main` = `37d5b65` (verdict approve)

**Scope.** Merge `22eb3aa` brings `main` (lcft-23, `e0cfa29` + its ledger commits up to `37d5b65`)
into the already-approved lcft-35 branch (`2ce2add` + ledger `1f6ed64`). The conflicts were only in
`TechDebt.md`, `dashboard/SUMMARY.md`, `dashboard/annotations.json` and `scripts/.sorry-baseline`.
They were resolved as the merge note above asks: both log entries and both annotation keys kept,
baseline 41, dashboard regenerated. Against `main`, the branch diff is exactly the lcft-35
contribution plus its ledger: `UnitsCohomology/Basic.lean`, `content.tex` (two nodes `\leanok`,
new proof environment), baseline 44 → 41, `SUMMARY.md`, one annotation key, the task file. The
merge brings in no Lean outside lcft-23's own `Unramified/MaximalUnramified.lean`.

**Gate.** Re-run on the merged tree: `LOCAL-CFT GATE PASS`. 479 decls swept and 50 reach
`sorryAx`. Census 41 ≤ baseline 41. Every sorry is anchored, the naming lint is OK, and there are
39 standard-linter notices, all `declaration uses 'sorry'`.

**Checks.** Statements (pinned types unchanged; only the `h` → `_h` binder rename), stack,
copying and genuineness are as in the first review. Nothing in the merge touches the lcft-35 decls.

**Dashboard.** Regenerating the dashboard gives no diff. The mirror above is in sync: strict 0,
soft 11 sites in 6 modules. The merge left the lcft-35 annotation key's closing brackets
mis-indented in `annotations.json`. The JSON was valid; the reviewer re-indented it, with no content
change.

**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main`:** strict 0 → 0, soft
8 → 11 (the three lcft-35 `change` sites, annotated removable). **Frontier:** 44 → 41 (−3, all
lcft-35). Follow-ups (a)–(d) of the first lcft-35 review are still open and non-blocking.

### 2026-10-30 — merge of `main` (lcft-24) into lcft-35-units-filtration-graded (worker; ledger-only)

**Scope.** `git merge main` (`be690a1`, lcft-24 on top of lcft-23) into the approved lcft-35 branch
(`6f98638`). The only textual conflicts were ledger files (`TechDebt.md`, `dashboard/SUMMARY.md`,
`dashboard/annotations.json`, `scripts/.sorry-baseline`); `Unramified/Basic.lean` and
`content.tex` merged cleanly, and no Lean in `UnitsCohomology/Basic.lean` was touched by the merge.
Both log entries and both new annotation keys (lcft-35's `change`, lcft-24's `convert`) are kept;
dashboard regenerated on the merged tree and the mirror re-synced.

**Debt.** Added by the merge: none. **Net delta:** soft 9 (main) + 3 (lcft-35) = 12 sites in 6
modules under 9 keys; strict 0. **Frontier:** 42 (main) − 3 (lcft-35) = 39; baseline 39.

### 2026-10-30 — task lcft-35-units-filtration-graded, re-review after the merge of `main` = `be690a1` (verdict approve)

**Scope.** Merge `ee7995e` brings local `main` (lcft-24, tip `be690a1`) into the approved lcft-35
branch. `origin/main` (`37d5b65`) is stale, so `git diff origin/main...HEAD` also shows lcft-24's
already-reviewed `Unramified/Basic.lean` and its task file. Against local `main` the diff is
exactly the lcft-35 contribution plus its ledger: `UnitsCohomology/Basic.lean` (byte-identical to
`2ce2add`, `git diff 2ce2add HEAD` empty on that file), `content.tex` (the two lcft-35 nodes
only), baseline 42 → 39, `SUMMARY.md`, one annotation key, the task file and this ledger. No Lean
conflict; nothing in the merge touches the lcft-35 decls.

**Gate.** Re-run by the reviewer on `ee7995e`: `LOCAL-CFT GATE PASS`. Axiom sweep 488 decls, 48
reach `sorryAx`. Census 39 ≤ baseline 39. Every sorry anchored; naming lint OK; 37 standard-linter
notices, all `declaration uses 'sorry'`.

**Checks.** Pinned types unchanged (only the `h` → `_h` binder rename on
`unitsFiltrationGradedZeroIso`). Statement faithfulness, stack (no cohomology in these nodes),
copying and genuineness are as in the first review; re-read against `def:units-filtration` and
`thm:units-filtration-graded`. All PASS.

**Dashboard.** `generate.py` leaves `SUMMARY.md` byte-identical; `annotations.json` parses (two
top-level keys). The mirror above is in sync: strict 0, soft 12 sites in 6 modules under 9 keys.

**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main`:** strict 0 → 0, soft
9 → 12 (the three lcft-35 `change` sites, annotated removable with reviewer-verified terms).
**Frontier:** 42 → 39 (−3, all lcft-35). Follow-ups (a)–(d) of the first lcft-35 review remain open
and non-blocking.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, merge of `main` through lcft-23 (worker)

**Scope.** Worker merge of local `main` = `37d5b65` (after `lcft-23-unramified-of-degree`) into the
approved lcft-52 branch `bfd26e2`. Lean files, `content.tex` and `annotations.json` auto-merged:
lcft-23 touches only `Unramified/MaximalUnramified.lean`, its node and one annotation key; lcft-52
only `InvariantMap/Order.lean`, its node and its four keys. `InvariantMap/Order.lean` is unchanged
from the approved revision. Conflicts resolved: `TechDebt.md` (all Part III log sides kept, mirror
re-synced, open-debt lists merged, Part IV keeps both lcft-52's `subquotient_apply_mk` follow-up and
lcft-23's entry, renumbered **M7** since lcft-21's Teichmüller entry already holds M6), `dashboard/SUMMARY.md` (regenerated on the merged tree) and
`scripts/.sorry-baseline` (true conflict 47 vs 44; re-derived with `sorry_census.py --set-baseline`
→ 43).

**Debt.** Added: 0. Removed: 0. Census 43 = 44 on `main` − 1 (`InvariantMap.Order` 5 → 4);
soft 13 = 8 on `main` + 5 (lcft-52). Strict 0 → 0.

**Gate.** Run by the worker on the merged tree: `LOCAL-CFT GATE PASS`. 518 decls swept, 52 reach
`sorryAx`. Census 43 ≤ baseline 43. Anchoring and naming OK; 41 standard-linter notices, all
`declaration uses 'sorry'`. `generate.py` reproduces `SUMMARY.md` with no diff.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-23; verdict approve)

**Scope.** Branch head `270dbc8` is the worker merge of `main` `37d5b65` (lcft-23) into the approved
branch `bfd26e2`. `origin/main` now equals local `main` (`37d5b65`), so `origin/main...HEAD` is
exactly the seven lcft-52 files: `InvariantMap/Order.lean`, `content.tex`, `SUMMARY.md`,
`annotations.json`, the baseline, the task file and this ledger. Merge-only checks:
`git diff 1ec9460 HEAD -- LocalClassFieldTheory/InvariantMap/Order.lean` is empty, so the Lean is
still the approved revision. lcft-23 touched only `Unramified/MaximalUnramified.lean`, which
`InvariantMap/Order.lean` does not depend on for this proof.

**Gate.** Re-run by the reviewer on `270dbc8`: `LOCAL-CFT GATE PASS`. 518 decls swept, 52 reach
`sorryAx`, none of them lcft-52's. Census 43 ≤ baseline 43. Anchoring and naming OK; 41
standard-linter notices, all `declaration uses 'sorry'`. A scratch `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for `LocalField.exists_tateTrivial_unitsSubgroup`,
`groupCohomology.tateTrivial_of_isComplete_filtration` and
`LocalField.NormalBasisLatticeBound.exists_normalBasisUnits_limit`. `generate.py` leaves the tree
clean.

**Checks (Lean unchanged, re-confirmed).** The statement is still the scaffold's, and it matches
`thm:exists-tateTrivial-units-subgroup`: an open, finite-index, Galois-stable
`Subrepresentation (integerUnitsRep K L).ρ` with CFT_clean's `groupCohomology.TateTrivial`
(`Ĥ^q(H, V) = 0` for all `H ≤ G`, `q ∈ ℤ`). The stack is CFT_clean's
(`tateTrivial_of_groupCohomology_vanishing`, `tateTrivial_of_isInduced`) plus lcft-34's
`isZero_of_isComplete_filtration`. There is no copying and no Lubin–Tate. No helper is sorried, so
the `\leanok` on the node and its proof is earned.

**Debt.** Added: 0. Removed: 0. `annotations.json` is unchanged by this review.
**Net delta of this re-review: strict 0 → 0, soft 13 → 13.** For the whole task against
`main@37d5b65`: strict 0 → 0, soft 8 → 13 (+5, all in `InvariantMap.Order` and annotated: four
`removable:false` idiomatic `convert` closers, plus the removable `change` in
`exists_tateTrivial_unitsSubgroup`). The `hsq` + `simp only` retirement of
`InvariantMap.Order::change::exists_tateTrivial_unitsSubgroup` is still an open, non-blocking
worker follow-up, best done via the repo-internal `Subrepresentation.subquotient_apply_mk` (Part IV).
**Frontier:** 44 → 43 (−1, `InvariantMap.Order` 5 → 4).

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup, merge of `main` through lcft-24 (worker)

**Scope.** Worker merge of local `main` = `be690a1` (after `lcft-24-unramified-compositum`) into the
approved lcft-52 branch `7d79877`. Lean files, `content.tex` and `annotations.json` auto-merged:
lcft-24 touches only `Unramified/Basic.lean`, its node and one annotation key; lcft-52 only
`InvariantMap/Order.lean`, its node and its four keys. `InvariantMap/Order.lean` is unchanged from
the approved revision. Conflicts resolved: `TechDebt.md` (all Part III log sides kept, mirror
re-synced, open-debt lists merged, standard-linter notice history merged),
`dashboard/SUMMARY.md` (regenerated on the merged tree) and `scripts/.sorry-baseline` (true
conflict 43 vs 42; re-derived from `sorry_census.py` → 41).

**Debt.** Added: 0. Removed: 0. Census 41 = 42 on `main` − 1 (`InvariantMap.Order` 5 → 4);
soft 14 = 9 on `main` + 5 (lcft-52). Strict 0 → 0.

**Gate.** Run by the worker on the merged tree: `LOCAL-CFT GATE PASS`. 527 decls swept, 50 reach
`sorryAx`. Census 41 ≤ baseline 41. Anchoring and naming OK; 39 standard-linter notices, all
`declaration uses 'sorry'`. `generate.py` reproduces `SUMMARY.md` with no diff.

### 2026-10-30 — task lcft-52-tate-trivial-units-subgroup (re-review after merge of lcft-24; verdict approve)

**Scope.** Branch head `5dface5` = worker merge `281f4be` of local `main` `be690a1` (lcft-24) into
the approved branch `7d79877`, plus a ledger-only gate note. `origin/main` (`37d5b65`) lags local
`main`, so `origin/main...HEAD` also shows lcft-24's already-approved `Unramified/Basic.lean` and
task file; the review base is local `main` `be690a1` (an ancestor of HEAD), against which the diff is
exactly the seven lcft-52 files. Merge-only checks: `git diff 1ec9460 HEAD --
LocalClassFieldTheory/InvariantMap/Order.lean` is empty, so the Lean is still the approved revision;
the `content.tex` delta against `1ec9460` is only `main`'s own nodes. lcft-24 touched only
`Unramified/Basic.lean`, which this proof does not use.

**Gate.** Re-run by the reviewer on `5dface5`: `LOCAL-CFT GATE PASS`. 527 decls swept, 50 reach
`sorryAx`, none of them lcft-52's. Census 41 ≤ baseline 41. Dashboard fresh, census agrees.
Anchoring and naming OK; 39 standard-linter notices, all `declaration uses 'sorry'`. A scratch
`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for
`LocalField.exists_tateTrivial_unitsSubgroup`, `groupCohomology.tateTrivial_of_isComplete_filtration`
and `LocalField.NormalBasisLatticeBound.exists_normalBasisUnits_limit`. `generate.py` leaves the tree
clean.

**Checks (Lean unchanged, re-confirmed).** The statement is the scaffold's and matches
`thm:exists-tateTrivial-units-subgroup`: an open, finite-index, Galois-stable
`Subrepresentation (integerUnitsRep K L).ρ` that is `groupCohomology.TateTrivial`. The anchored
helper `tateTrivial_of_isComplete_filtration` faithfully encodes the proof's conclusion step
(separated + complete filtration with Tate-trivial graded pieces). The stack is CFT_clean's
(`tateTrivial_of_groupCohomology_vanishing`, `tateTrivial_of_isInduced`,
`TateCohomology.tateCohomologyIsoGroupCohomology`) plus lcft-34's `isZero_of_isComplete_filtration`.
There is no copying and no Lubin–Tate. No helper is sorried, so the `\leanok` is earned.

**Debt.** Added: 0. Removed: 0. `annotations.json` is unchanged by this review.
**Net delta of this re-review: strict 0 → 0, soft 14 → 14.** For the whole task against
`main@be690a1`: strict 0 → 0, soft 9 → 14 (+5, all in `InvariantMap.Order` and annotated: four
`removable:false` idiomatic `convert` closers, plus the removable `change` in
`exists_tateTrivial_unitsSubgroup`). Retiring that `change` with `hsq` + `simp only`, or better with
the repo-internal `Subrepresentation.subquotient_apply_mk` (Part IV), is still an open, non-blocking
worker follow-up.
**Frontier:** 42 → 41 (−1, `InvariantMap.Order` 5 → 4).

### 2026-10-30 — task lcft-25-max-unramified (review; verdict request_changes)

**Scope.** Worker commit `b7ba12e` on top of the lcft-24 merge `be690a1`. It touches
`Unramified/MaximalUnramified.lean` (four of the five node bodies filled, plus 22 sorry-free
anchored helpers), `content.tex` (`def:max-unramified` gets `\leanok`, the helper `\lean{}` list
of `thm:gal-max-unramified`, and a new proof environment), the baseline 42 → 38, the dashboard and
the task file. The branch has **not** merged the current local `main` (lcft-52, baseline 41).

**Gate.** `LOCAL-CFT GATE PASS` on the branch: 495 decls swept, 47 reach `sorryAx`, census 38 ≤
baseline 38, every sorry anchored, naming lint OK, 36 standard-linter notices (all `declaration
uses 'sorry'`; a direct `lake env lean` with the lakefile's options shows exactly one warning on
the module, the `_frobenius` sorry). Scratch `#print axioms` gives `[propext, Classical.choice,
Quot.sound]` for `maximalUnramified`, `isGalois_maximalUnramified`,
`frobeniusMaximalUnramified_apply`, `galMaximalUnramifiedEquivZHat` and
`galMaximalUnramifiedEquivZHat_apply_frobenius`.

**Statement finding (decisive).** The worker's claim is correct. The pinned
`galMaximalUnramifiedEquivZHat_frobenius` elaborates `Multiplicative.ofAdd 1` with `1 = ofAdd 0`,
so it states `e Frob = 1`. That is false: the reviewer re-ran the worker's scratch disproof (via
`frobeniusMaximalUnramified_ne_one`) and it compiles. The worker followed protocol: signature
untouched, obstruction in `notes:`, the correct statement proved as
`galMaximalUnramifiedEquivZHat_apply_frobenius`. The reviewer authorises the re-pin
`Multiplicative.ofAdd (1 : ℤ)`, which matches the blueprint text "Frob ↦ 1" in multiplicative
`Ẑ`. It is verified in a scratch copy: body `galMaximalUnramifiedEquivZHat_apply_frobenius K Ω`,
axiom-clean, census −1. See the new Part II note "A numeral in a pinned statement…".

**Checks.** The other new statements are faithful to `thm:gal-max-unramified`/`def:max-unramified`.
Values are the blueprint's explicit constructions, not `Classical.choice` isos. Stack: n/a (no
cohomology in node 1). No copying, and no Lubin–Tate. The proofs are genuine: density + compactness
for surjectivity, and `ord Frob_{Kₙ/K} = n` for injectivity.

**Debt added:** soft +2, `Unramified.MaximalUnramified::change::zpow_frobeniusMaximalUnramified_apply`
(the `mul_mem'`/`inv_mem'` fields of the ad-hoc subgroup). Annotated `removable:true` with a
reviewer-verified `rw [Prod.fst_mul, Prod.snd_mul, …]`/`rw [Prod.fst_inv, Prod.snd_inv, …]`
replacement (dashboard mirror, open items). The worker had not annotated them. Also a fragile
non-terminal `by simp; rfl` in `inv_mem'` (not scanned), retired by the same replacement. Strict
+0. **Debt removed:** none. **Net delta:** strict 0 → 0, soft 9 → 11. **Frontier:** 42 → 38 (−4),
and → 37 once the re-pin lands (36 after merging `main`'s lcft-52).

**Where the difficulty lay.** It was the statement, not the mathematics. Every listed goal was in
reach. The one left sorried is false as elaborated, and per protocol only review may change a
pinned signature.

**Lessons (field notes).**
- *Glueing over a directed union of intermediate fields.* `Subalgebra.iSupLift` on the
  `toSubalgebra`s, with `IntermediateField.toSubalgebra_iSup_of_directed` for the `≤ ⊤` side. The
  result is bijective by `Algebra.IsAlgebraic.algHom_bijective`, which gives the `AlgEquiv`.
- *Independence of the local-field structure on `Kₙ`.* Prove `Frob_{Kₙ/K} x = x ^ q` on the
  generating roots of `X ^ (q ^ m) - X` (`frobenius_apply_of_pow_eq_self`), then apply
  `IntermediateField.adjoin_algHom_ext`. Reuse this rather than fixing one instance globally.
- *`Ẑ ≃ Gal` from the universal property.* `ProfiniteCompletion.lift` + `lift_eta` gives the
  map. `isCompact_range … |>.isClosed` + density gives surjectivity, and `denseRange` of `ℤ` plus
  an open fibre gives injectivity. `Continuous.homeoOfEquivCompactToT2` gives the topological
  inverse.

### 2026-10-30 — task lcft-25-max-unramified (worker revision + merge of `main` through lcft-52)

**Scope.** Applies the lcft-25 review. (1) Authorised re-pin of
`LocalField.galMaximalUnramifiedEquivZHat_frobenius` to `Multiplicative.ofAdd (1 : ℤ)`, proved by
the former `galMaximalUnramifiedEquivZHat_apply_frobenius` proof; the duplicate is deleted and
`frobeniusMaximalUnramified_ne_one` kept. (2) `content.tex`: duplicate dropped from `\lean{}`, the
proof text cites `_frobenius`, `\leanok` on statement and proof of `thm:gal-max-unramified`.
(3) The two soft `change`s and the non-terminal `by simp; rfl` in
`zpow_frobeniusMaximalUnramified_apply` replaced by the reviewer-verified `rw [Prod.fst_mul, …]` /
`rw [Prod.fst_inv, …]`; annotation key deleted. Optional items taken: (a) single `exact congrArg …`
in `zHatToGalMaximalUnramified_etaFn`; (b) `exists_algEquiv_restrict` renamed
`exists_algEquiv_unramifiedOfDegree_restrict` (blueprint `\lean{}` updated). (c) not taken.
(4) Merged local `main` `07406e9` (lcft-52). Conflicts: `TechDebt.md` (mirror re-synced, open-debt
list from `main` with the retired lcft-25 key dropped, notices list extended, both Part III sides
kept), `dashboard/SUMMARY.md` (regenerated) and `scripts/.sorry-baseline` (38 vs 41; re-derived
with `sorry_census.py --set-baseline` → 36).

**Debt.** Added: 0. Removed: soft 2 (`Unramified.MaximalUnramified::change::zpow_frobeniusMaximalUnramified_apply`).
Strict 0 → 0; soft 14 (= `main`). **Frontier:** 38 → 37 on the branch (re-pin), 36 after the merge
(lcft-52's −1). `Unramified.MaximalUnramified` is now sorry-free.

**Gate.** `LOCAL-CFT GATE PASS` on the merged tree; census 36 ≤ baseline 36; 34 standard-linter
notices, all `declaration uses 'sorry'`.

### 2026-10-30 — task lcft-25-max-unramified (re-review of `d19f1f3`; verdict approve)

**Gate.** The reviewer re-ran `LOCAL-CFT GATE PASS` on `d19f1f3`: 569 decls swept, 45 reach
`sorryAx`, census 36 ≤ baseline 36, every sorry anchored, naming lint OK, 34 standard-linter
notices (all `declaration uses 'sorry'`). Scratch `#print axioms` gives `[propext,
Classical.choice, Quot.sound]` for `galMaximalUnramifiedEquivZHat_frobenius`,
`frobeniusMaximalUnramified_apply`, `isGalois_maximalUnramified` and `maximalUnramified`. The
dashboard was regenerated and matches the mirror.

**Checks.** The re-pin is exactly the authorised one-token fix and the proof is genuine:
`symm_apply_eq`, then `zHatToGalMaximalUnramified_etaFn` and `zpow_one`. The duplicate
`_apply_frobenius` is gone. `\leanok` on the statement and proof of `thm:gal-max-unramified` is
justified, since every anchored decl is axiom-clean. The two soft `change`s and the non-terminal
`simp; rfl` are retired by `rw [Prod.fst_mul, …]`/`rw [Prod.fst_inv, …]`, and the annotation key
is deleted. Statement nuance: the ascription is still elaborated with the carrier as `?α` (see the
Part II addendum). It is correct, and a cleaner spelling is an optional follow-up.

**Debt added:** 0. **Debt removed:** soft 2 (lcft-25's own, before merge). **Net delta vs `main`:**
strict 0 → 0, soft 14 → 14. **Frontier:** 41 → 36 (−5, `Unramified.MaximalUnramified` 5 → 0).

**Lesson (debt removed).** To get an ad-hoc `Subgroup` on a product of Galois groups, rewrite with
`Prod.fst_mul`/`Prod.snd_mul`/`Prod.fst_inv`/`Prod.snd_inv` and then `AlgEquiv.mul_apply`/
`AlgEquiv.aut_inv`. This replaces a `change` to the unfolded composite. Use it for any
"`σ` restricts to `τ`" closure argument (`zpow_mem`).

### 2026-10-30 — task lcft-35-units-filtration-graded, merge of `main` through lcft-52 (worker)

**Scope.** Worker merge of local `main` = `07406e9` (after `lcft-52-tate-trivial-units-subgroup`)
into the lcft-35 branch `feb8c1a`. Lean files, `content.tex` and `annotations.json` auto-merged:
lcft-52 touches only `InvariantMap/Order.lean`, its node and its annotation keys; lcft-35 only
`UnitsCohomology/Basic.lean`, its nodes and its annotation key. Conflicts resolved: `TechDebt.md`
(both Part III log sides kept, mirror re-synced, open-debt lists merged, linter-notice history
merged), `dashboard/SUMMARY.md` (regenerated), `scripts/.sorry-baseline` (38, the merged census).
**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main@07406e9`:** strict 0 → 0,
soft 14 → 17 (the three lcft-35 `change` sites, annotated removable). **Frontier:** 41 → 38 (−3,
all lcft-35, UnitsCohomology.Basic 6 → 3).

### 2026-10-30 — task lcft-35-units-filtration-graded, re-review after the merge of `main` = `07406e9` (verdict approve)

**Scope.** Branch head `a3dda6e` = worker merge of local `main` `07406e9` (lcft-52) into the
approved lcft-35 branch `feb8c1a`. `origin/main` (`37d5b65`) is stale, so `git diff
origin/main...HEAD` also shows lcft-24's `Unramified/Basic.lean` and lcft-52's
`InvariantMap/Order.lean`, both already approved; the review base is local `main` `07406e9` (an
ancestor of HEAD). Against it the diff is exactly the lcft-35 contribution plus its ledger:
`UnitsCohomology/Basic.lean` (`git diff 2ce2add HEAD` on that file is empty, so the Lean is the
approved revision), `content.tex` (the two lcft-35 nodes only), baseline 41 → 38, `SUMMARY.md`, one
annotation key, the task file and this ledger. No Lean conflict; lcft-52 does not touch the lcft-35
decls.

**Gate.** Re-run by the reviewer on `a3dda6e`: `LOCAL-CFT GATE PASS`. Axiom sweep 563 decls, 47
reach `sorryAx` (none of lcft-35's helpers or pinned bodies). Census 38 ≤ baseline 38
(`sorry_census.py` agrees). Anchoring and naming OK; 36 standard-linter notices, all
`declaration uses 'sorry'`. `generate.py` leaves the tree clean; `annotations.json` parses (two
top-level keys).

**Checks.** Pinned types unchanged (only the `h` → `_h` binder rename on
`unitsFiltrationGradedZeroIso`). Re-read against `def:units-filtration` and
`thm:units-filtration-graded`: `U⁰/U¹ ≅ Rep.res galResidueHom ℓˣ` by reduction and, for `i ≥ 1`,
`Uⁱ/Uⁱ⁺¹ ≅ Rep.res galResidueHom ℓ` by `1 + πⁱa ↦ ā` with `π ∈ K`, both explicit `Rep.mkIso`s.
Statement faithfulness, stack (no cohomology in these nodes), copying and genuineness as in the
first review. All PASS.

**Debt.** Added by the merge: none. Removed: none. The three soft `change` sites in
`unitsFiltrationGradedSuccIso` stay annotated `removable:true` with the reviewer-verified
replacement terms (mirror open items). **Net delta of this re-review:** strict 0 → 0, soft 17 → 17.
**Net delta vs `main@07406e9`:** strict 0 → 0, soft 14 → 17 (+3, lcft-35). **Frontier:** 41 → 38
(−3, all lcft-35). Follow-ups (a)–(d) of the first lcft-35 review remain open and non-blocking;
(d) — an anchored `unitsFiltration_antitone` plus the complete/separated clauses — should land
with lcft-36, which consumes them.

### 2026-10-30 — task lcft-53-herbrand-units (review; verdict request_changes)

**Scope.** Worker commit `95b4ad2` on top of `main` `07406e9`. Files: `InvariantMap/Order.lean`
(bodies of the pinned `herbrandG_integerUnits` and `herbrandG_units`, plus four new sorry-free
helpers placed directly above them: `LocalField.herbrandGDefined_integerUnits`,
`groupCohomology.herbrandGDefined_of_finite`,
`groupCohomology.herbrandGDefined_and_herbrandG_eq_one_of_tateTrivial`,
`groupCohomology.herbrandGDefined_trivial_int_and_herbrandG_eq_card`). `content.tex`:
`thm:herbrand-units` lists all six decls in `\lean{}` and gains `\leanok` on statement and proof.
Also the baseline 41 → 39, `SUMMARY.md` and the task file. The two pinned signatures are unchanged.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 532 decls swept, 48 reach `sorryAx`.
Census 39 ≤ baseline 39; anchoring and naming OK; 37 standard-linter notices, all
`declaration uses 'sorry'`. A scratch `#print axioms` gives `[propext, Classical.choice, Quot.sound]`
for both pinned theorems and the helpers. `generate.py` leaves `SUMMARY.md` byte-identical.

**Checks.**
- *Statement faithfulness.* PASS. The pinned `herbrandG (integerUnitsRep K L) = 1` and
  `herbrandG (Rep.ofAlgebraAutOnUnits K L) = finrank K L` are the node's `h(𝒪_L^×) = 1` and
  `h(L^×) = n`. CFT_clean's `herbrandG` is a ratio of `Nat.card`s in `ℚ`, so a value `≠ 0` already
  forces both Tate groups finite; the statements are not vacuous. The helpers are true, general
  facts: a finite module has `HerbrandGDefined`; a Tate-trivial module has `h = 1`; `h(ℤ) = |G|`.
- *Stack.* PASS. CFT_clean's `herbrandG_mul` (with `chi0`/`span_chi0`), `herbrandG_eq_one_of_finite`,
  `natCard_tateCohomology_{zero,negOne}_eq`, `tateCohomologyResTopIso`,
  `cokernelTateH0NormTrivialIsoZMod`; lcft-30's `unitsShortComplex_shortExact`; lcft-52's
  `exists_tateTrivial_unitsSubgroup`. No Mathlib finite-`G` detour.
- *Copying.* PASS. No kbuzzard text, no Lubin–Tate. The route is the node's proof sketch.
- *Genuineness.* PASS. Every dependency is sorry-free; the SES `0 → V → 𝒪[L]ˣ → 𝒪[L]ˣ/V → 0` is
  built and proved short exact in place. `\leanok` is earned.
- *Quality.* FAIL (cheap fixes): (a) three new soft `change`s, all removable with measured
  replacements, while the task notes claim "No new debt"; (b) `herbrandGDefined_integerUnits` is
  misnamed: it proves `HerbrandGDefined ∧ herbrandG = 1`, but its sibling helper in the same diff
  uses the `…_and_…` convention. Non-blocking nits: `herbrandGDefined_of_finite` takes
  `[Finite A]`, but CFT_clean's `herbrandG_eq_one_of_finite` takes `[Finite A.V]`; and
  `herbrandGDefined_trivial_int_and_herbrandG_eq_card` takes a generator `σ`, although
  `Ĥ⁰(G,ℤ) = ℤ/|G|` and `Ĥ⁻¹(G,ℤ) = 0` hold for every finite `G`. The proof needs `σ` only
  through `natCard_tateCohomology_negOne_eq`.

**Debt added:** soft +3: `InvariantMap.Order::change::herbrandGDefined_integerUnits` (1) and
`InvariantMap.Order::change::herbrandG_units` (2). Both are annotated `removable:true` with
reviewer-verified replacements (scratch `lake env lean`, no errors, axioms whitelist-only), and
their retirement is requested. Strict +0. **Debt removed:** none. **Net delta:** strict 0 → 0,
soft 14 → 17 (→ 14 once the requested fixes land). **Frontier:** 41 → 39 (−2,
`InvariantMap.Order` 4 → 2).

**Lessons (field notes).**
- *`change` to re-spell a `ShortComplex` vertex.* When `h : f S.X₂ = f S.X₁ * f S.X₃` comes from
  a lemma about a short complex `S`, and the goal is `f A = …` with `A ≡ S.X₂`, don't use
  `change … S.X₂ …` before `rw [h]`. Use `refine h.trans ?_`: unification sees through the
  projection at default transparency. For a structure `def` such as `unitsShortComplex`,
  `rw [unitsShortComplex]` then makes the `.X₁`/`.X₃` projections reduce, so later `rw`s fire.


### 2026-10-30 — task lcft-53-herbrand-units (re-review of `f877859`; verdict approve)

**Scope.** Worker revision `f877859` on top of `95b4ad2` + reviewer ledger `a8d2ae9`. Files:
`InvariantMap/Order.lean` (the three `change`s removed; helper renamed
`LocalField.herbrandGDefined_integerUnits` →
`LocalField.herbrandGDefined_and_herbrandG_eq_one_integerUnits`, its call sites updated;
`groupCohomology.herbrandGDefined_of_finite` now takes `[Finite A.V]`, matching CFT_clean's
`herbrandG_eq_one_of_finite`). `content.tex`: the `thm:herbrand-units` `\lean{}` list is updated
for the rename. Also `SUMMARY.md` and the task file, whose notes now correct the earlier
"No new debt" claim. The pinned signatures are unchanged.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. 533 decls swept, 48 reach `sorryAx`;
anchoring and naming OK; 37 standard-linter notices, all `declaration uses 'sorry'`.
`generate.py` leaves `SUMMARY.md` byte-identical. A source grep of `InvariantMap/Order.lean` finds
exactly the five inherited lcft-52 soft markers (four `convert … using 1` and one `change`).

**Checks.** Statement faithfulness, stack, copying and genuineness all PASS, as in the first
review; the rename does not change any type. Quality: PASS. Both blocking items, (a) the
removable `change`s and (b) the misnamed helper, are fixed, and so is the optional `[Finite A.V]`
nit. The non-blocking generator `σ` in `herbrandGDefined_trivial_int_and_herbrandG_eq_card` is
kept: it is harmless, because the only `Ĥ⁻¹` cardinality API (`natCard_tateCohomology_negOne_eq`)
is stated for a cyclic generator.

**Ledger housekeeping.** The two now-orphaned keys
`InvariantMap.Order::change::herbrandGDefined_integerUnits` and `…::herbrandG_units` were deleted
from `dashboard/annotations.json`, which is now identical to `main`'s.

**Debt added:** none. **Debt removed:** soft −3, the lcft-53 `change`s from `95b4ad2`.
**Net delta (task vs. `main`):** strict 0 → 0, soft 14 → 14. **Frontier:** 41 → 39 (−2,
`InvariantMap.Order` 4 → 2).

**Lessons learnt (debt removed).** The `refine h.trans ?_` lesson recorded in the first lcft-53
entry worked as predicted. When a multiplicativity lemma is stated on a short complex `S`,
`Eq.trans` unifies `S.X₂` with the concrete module at default transparency. For a named complex
`def`, `rw [unitsShortComplex]` reduces the `.X₁`/`.X₃` projections so that the downstream `rw`s
fire. This pattern can be reused in lcft-54 (`h2-card-cyclic`), which composes the same
`herbrandG_mul` output.

### 2026-10-30 — task lcft-53-herbrand-units, merge of `main` through lcft-35 (worker)

**Scope.** Worker merge of local `main` (after `lcft-35-units-filtration-graded`, census 38) into
the approved lcft-53 branch `ccef7e8`. Lean files, `content.tex` and `annotations.json`
auto-merged: lcft-35 touches only `UnitsCohomology/Basic.lean` and its nodes; lcft-53 only
`InvariantMap/Order.lean` and `thm:herbrand-units`. Conflicts resolved: `TechDebt.md` (both log
sides kept, mirror re-synced), `dashboard/SUMMARY.md` (regenerated), `scripts/.sorry-baseline`
(36, the merged census). **Debt.** Added by the merge: none. Removed: none. **Net delta vs
`main`:** strict 0 → 0, soft 17 → 17. **Frontier:** 38 → 36 (−2, lcft-53, InvariantMap.Order
4 → 2).

### 2026-10-30 — task lcft-53-herbrand-units (post-merge re-review of `fd03243`; verdict approve)

**Scope.** Re-review after the worker merged local `main` (through lcft-35, `8bd117f`) into the
approved lcft-53 branch. The GitHub `origin/main` is stale (`07406e9`), so the reviewer diffed
against local `main`. `git diff main...HEAD` touches only `InvariantMap/Order.lean` (the two pinned
bodies and the four anchored helpers, identical to the approved `f877859`), `thm:herbrand-units`
in `content.tex`, the baseline 38 → 36, `SUMMARY.md`, the task file and this ledger.
`dashboard/annotations.json` is identical to `main`'s.

**Gate.** Re-run by the reviewer on the merged tree: `LOCAL-CFT GATE PASS`. 569 decls swept, 45
reach `sorryAx`. Census 36 ≤ baseline 36. Anchoring and naming are OK. There are 34
standard-linter notices. `generate.py` leaves `SUMMARY.md` byte-identical.

**Checks.** Statement faithfulness, stack, copying, genuineness and quality all PASS, unchanged from
the `f877859` approval. No pinned type changed, and the merge did not touch any lcft-53 decl. A
source grep of the new region finds no `change`, `erw`, `convert` or `set_option`. Its only
`simp`s are terminal.

**Debt added:** none. **Debt removed:** none. **Net delta (task vs. local `main`):** strict 0 → 0,
soft 17 → 17. **Frontier:** 38 → 36 (−2, `InvariantMap.Order` 4 → 2).

### 2026-10-30 — task lcft-36-units-cohomologically-trivial (review; verdict approve)

**Scope.** Worker commit `205563b` on top of the approved lcft-35 branch head `8bd117f` (`origin/main`
= `07406e9` is its merge base, so `git diff origin/main...HEAD` also shows the already-approved
lcft-35 work; the lcft-36 contribution is `git show 205563b`). Files: `UnitsCohomology/Basic.lean`
(+140), `InvariantMap/Order.lean` (−30: `groupCohomology.tateTrivial_of_isComplete_filtration`
moved verbatim into `UnitsCohomology/Basic.lean`, `_root_`-qualified, because `Order` imports
`Basic` and lcft-36 needs it upstream), `content.tex` (`thm:units-cohomologically-trivial` and
`thm:units-unramified-iso` `\leanok`, helper anchors, a proof env for the latter), baseline
38 → 36, `SUMMARY.md`, the task file.

**Gate.** Re-run by the reviewer on `205563b`: `LOCAL-CFT GATE PASS` (build 5163 jobs; census
36 ≤ 36; dashboard fresh; axiom sweep 570 decls, 45 reach `sorryAx`; anchoring and naming OK;
34 standard-linter notices, all `declaration uses 'sorry'`). `#print axioms` by the reviewer:
`IsUnramified.tateTrivial_integerUnits`, `IsUnramified.groupCohomologyUnitsIso`,
`IsUnramified.isIso_map_unitsShortComplex_g`, `tateTrivial_of_isComplete_filtration`,
`exists_forall_sub_mem_unitsFiltration`, `TateTrivial.of_iso_res` — all
`[propext, Classical.choice, Quot.sound]`.

**Checks.** Both headline types are the scaffold's, unchanged. New helpers checked against their
nodes: `unitsFiltration_zero` (`U⁰ = ⊤`), `unitsFiltration_antitone`,
`eq_zero_of_forall_mem_unitsFiltration` (Krull, `Ideal.iInf_pow_eq_bot_of_isLocalRing`) and
`exists_forall_sub_mem_unitsFiltration` (via `IsPrecomplete.prec` on `𝒪[L]`) are exactly the
"decreasing, separated, complete" clauses of `def:units-filtration`, in the form
`tateTrivial_of_isComplete_filtration` consumes. `TateTrivial.isZero_groupCohomology_res`
(Tate-trivial ⇒ `Hⁿ(H, f^*A) = 0`, `n ≥ 1`, `f` injective) and `TateTrivial.of_iso_res`
(transport along an injective hom + `A ≅ f^*B`) are the "transported along the group isomorphism"
step of the node's proof. `isIso_map_unitsShortComplex_g` is mono/epi from the long exact sequence
with `Hⁿ(𝒪ˣ) = Hⁿ⁺¹(𝒪ˣ) = 0`, as in the new proof env. CFT_clean `TateTrivial`/`TateCohomology`
stack throughout; no copying; no Lubin–Tate. Statement faithfulness, stack, copying, genuineness,
quality: PASS.

**Reviewer measurements (scratch copies, `lake env lean` with the lakefile options).**
- Deleting `let := IsTopologicalAddGroup.rightUniformSpace L` / `isUniformAddGroup_of_addCommGroup`
  in `exists_forall_sub_mem_unitsFiltration` fails: `IsPrecomplete 𝓂[L] ↥𝒪[L]` is not
  synthesised. Load-bearing. This is now the **fourth** copy of the idiom (Foundations.Basic,
  InvariantMap.Order, Unramified.Basic, UnitsCohomology.Basic). See the new repo-internal
  follow-up in Part IV.
- Deleting the two `let : Field (𝒪 ⧸ 𝓂) := Ideal.Quotient.field _` in `tateTrivial_integerUnits`
  makes elaboration time out at `whnf` (200000 heartbeats). Load-bearing, the repo's existing
  residue-field idiom (Unramified.Basic, MaximalUnramified).

**Non-blocking follow-ups.**
(a) `tateTrivial_of_isComplete_filtration` is still anchored (`-- blueprint:` comment and `\lean{}`)
in `thm:exists-tateTrivial-units-subgroup`. That node is downstream of the lemma's new home and its
new consumer `thm:units-cohomologically-trivial`. Re-anchor it to `thm:complete-filtration` (it is
that node's Tate-trivial corollary), whose `\uses` both consumers already list.
(b) The four filtration-property lemmas would sit more naturally in `def:units-filtration`'s
`\lean{}` list (they are its stated clauses) than in `thm:units-cohomologically-trivial`'s.
(c) Factor the uniform-space idiom into one lemma (Part IV entry below).

**Debt.** Added: none (no scanner marker in the lcft-36 hunks; soft count unchanged). Removed: none.
The three lcft-35 soft `change` sites stay open, annotated `removable:true`. `annotations.json`
needs no new key. **Net delta of this contribution:** strict 0 → 0, soft 17 → 17.
**Net delta vs `main@07406e9`:** strict 0 → 0, soft 14 → 17 (+3, all lcft-35).
**Frontier:** 38 → 36 (−2, lcft-36); 41 → 36 vs `main`. lcft-35 follow-up (d) (anchored
antitone/complete/separated clauses) is discharged by this task.

### 2026-10-30 — task lcft-53-herbrand-units, merge of `main` through lcft-36 (worker)

**Scope.** Worker merge of local `main` (after `lcft-36-units-cohomologically-trivial`, `47e25eb`,
census 36) into the approved lcft-53 branch `590001b`. Lean files, `content.tex` and
`annotations.json` auto-merged. lcft-36 moved `groupCohomology.tateTrivial_of_isComplete_filtration`
verbatim from `InvariantMap/Order.lean` into `UnitsCohomology/Basic.lean` (`_root_`-qualified, same
name), which `Order` imports, so lcft-52's `exists_tateTrivial_unitsSubgroup` — the dependency of
lcft-53's `herbrandGDefined_and_herbrandG_eq_one_integerUnits` — resolves unchanged. lcft-53 touches
only the two pinned bodies and four helpers in `Order.lean` and `thm:herbrand-units`. Conflicts
resolved: `TechDebt.md` (both log sides kept, mirror re-synced) and `dashboard/SUMMARY.md`
(regenerated). `scripts/.sorry-baseline` tightened 36 → 34, the merged census. **Debt.** Added by
the merge: none. Removed: none. **Net delta vs `main`:** strict 0 → 0, soft 17 → 17.
**Frontier:** 36 → 34 (−2, lcft-53, InvariantMap.Order 4 → 2).

### 2026-10-30 — task lcft-53-herbrand-units (post-merge re-review of `43ede3e`; verdict approve)

**Scope.** Re-review after the worker merged `origin/main` (now `47e25eb`, through lcft-36) into the
approved lcft-53 branch. `git diff origin/main...HEAD` touches only `InvariantMap/Order.lean` (the two
pinned bodies and the four anchored helpers), `thm:herbrand-units` in `content.tex` (`\lean{}` list +
`\leanok` ×2), the baseline 36 → 34, `SUMMARY.md`, the task file and this ledger.
`git diff f877859 HEAD -- InvariantMap/Order.lean` is exactly lcft-36's verbatim removal of
`groupCohomology.tateTrivial_of_isComplete_filtration` (moved to `UnitsCohomology/Basic.lean`, same
name, imported by `Order`), so the lcft-53 code is byte-identical to the approved revision.
`dashboard/annotations.json` is identical to `main`'s.

**Gate.** Re-run by the reviewer on the merged tree: `LOCAL-CFT GATE PASS`. 576 decls swept, 43
reach `sorryAx`. Census 34 ≤ baseline 34; anchoring and naming OK; 32 standard-linter notices.
`generate.py` leaves `SUMMARY.md` byte-identical. Source grep of `Order.lean` shows only the five
inherited lcft-52 soft markers (four `convert … using 1`, one `change`); none in the lcft-53 region.

**Checks.** Statement faithfulness, stack, copying, genuineness and quality all PASS, unchanged from
the `f877859` approval (pinned types unchanged; helpers are true general facts; CFT_clean
`herbrandG_mul`/`chi0` route; SES built and proved exact in place).

**Debt added:** none. **Debt removed:** none. **Net delta (task vs. `origin/main`):** strict 0 → 0,
soft 17 → 17. **Frontier:** 36 → 34 (−2, `InvariantMap.Order` 4 → 2).

### 2026-10-30 — task lcft-25-max-unramified, merge of `main` through lcft-35 (worker)

**Scope.** Worker merge of local `main` = `8bd117f` (after `lcft-35-units-filtration-graded`) into
the approved lcft-25 branch `c2090ce`. Lean files, `content.tex` and `annotations.json`
auto-merged: lcft-35 touches only `UnitsCohomology/Basic.lean`, its nodes and its annotation key;
lcft-25 only `Unramified/MaximalUnramified.lean` and `thm:gal-max-unramified`/`def:max-unramified`.
Conflicts resolved: `TechDebt.md` (mirror re-synced, linter-notice history merged, both Part III
log sides kept), `dashboard/SUMMARY.md` (regenerated) and `scripts/.sorry-baseline` (38 vs 36;
re-derived with `sorry_census.py --set-baseline` → 33).
**Gate.** `LOCAL-CFT GATE PASS` on the merged tree; census 33 ≤ baseline 33; 31 standard-linter
notices, all `declaration uses 'sorry'`.
**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main@8bd117f`:** strict 0 → 0,
soft 17 → 17. **Frontier:** 38 → 33 (−5, all lcft-25, `Unramified.MaximalUnramified` 5 → 0).

### 2026-10-30 — task lcft-25-max-unramified, re-review after the merge of `main` = `8bd117f` (verdict approve)

**Scope.** The branch head is `1e03eb8`, the worker's merge of local `main` `8bd117f` (lcft-35)
into the approved lcft-25 branch `c2090ce`. `origin/main` (`07406e9`) is stale, so
`git diff origin/main...HEAD` also shows lcft-35's `UnitsCohomology/Basic.lean`, which was already
approved. The review base is local `main` `8bd117f`, an ancestor of HEAD. Against that base the diff
is exactly the lcft-25 contribution plus its ledger. Checks: `git diff d19f1f3 1e03eb8` on
`Unramified/` is empty, so the Lean is the approved revision. The content diff `c2090ce..1e03eb8` is
byte-for-byte lcft-35's `07406e9..8bd117f` content diff (287 lines each). There was no Lean
conflict: the two tasks touch disjoint modules, nodes and annotation keys.

**Gate.** The reviewer re-ran the gate on `1e03eb8` and got `LOCAL-CFT GATE PASS`. The axiom sweep
covered 605 decls, of which 42 reach `sorryAx`. Census 33 ≤ baseline 33. Anchoring and naming are
OK. There are 31 standard-linter notices, all `declaration uses 'sorry'`. Scratch
`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for
`galMaximalUnramifiedEquivZHat_frobenius`, `galMaximalUnramifiedEquivZHat`,
`frobeniusMaximalUnramified_apply`, `isGalois_maximalUnramified` and `maximalUnramified`. So the
`\leanok` on `def:max-unramified` and `thm:gal-max-unramified` still holds. `generate.py` leaves
`SUMMARY.md` byte-identical, the mirror matches it, and `annotations.json` parses.

**Checks.** Statement faithfulness: PASS. `#check` shows the authorised pin
`… = etaFn ↧(Multiplicative ℤ) (Multiplicative.ofAdd 1)`, with `1 : ℤ` ascribed in source, which
is the generator (see the Part II numeral note). Stack: n/a, since node 1 has no cohomology.
Copying: PASS. Genuineness: PASS. Quality: PASS, with one optional follow-up below.

**Ledger housekeeping.** The worker had appended its merge entry after Part IV, at the end of the
file. The reviewer moved it into Part III, just above this entry. Part III stays append-only and
newest last.

**Optional follow-up (quality, not blocking).** `Unramified/MaximalUnramified.lean` repeats the same
four-line block 16 times across the lcft-23/-24/-25 decls: `let := valuativeRelOfFinite K (Kₙ)`,
`ValuativeRel.topologicalSpace`, `isNonarchimedeanLocalField_of_finite` and
`valuativeExtension_valuativeRelOfFinite`. A scoped helper would remove the repetition, for example
an `abbrev`/`def` bundling the canonical local-field structure on `Kₙ`, or a small `local macro`
`with_local_field_structure Kₙ`. It is not tracked debt, because the scanner does not count it. Pick
it up when the next task touches this file.

**Debt.** Added: 0. Removed: 0. **Net delta of this re-review:** strict 0 → 0, soft 17 → 17.
**Net delta vs `main@8bd117f`:** strict 0 → 0, soft 17 → 17 (lcft-25 retired its own two soft
`change`s before the first merge). **Frontier:** 38 → 33 (−5, all lcft-25,
`Unramified.MaximalUnramified` 5 → 0).

### 2026-10-30 — task lcft-25-max-unramified, merge of `main` through lcft-36 (worker)

**Scope.** Second worker merge of local `main` (after `lcft-36-units-cohomologically-trivial`) into
the approved lcft-25 branch `4e6a3de`. Lean files, `content.tex` and `annotations.json`
auto-merged: lcft-36 touches `UnitsCohomology/Basic.lean`, `InvariantMap/Order.lean` and their
nodes; lcft-25 only `Unramified/MaximalUnramified.lean` and its two nodes. Conflicts resolved:
`TechDebt.md` (mirror re-synced, linter-notice history merged, both Part III log sides kept, main's
lcft-36 entry first), `dashboard/SUMMARY.md` (regenerated) and `scripts/.sorry-baseline` (33 vs 36;
re-derived with `sorry_census.py --set-baseline` → 31).
**Gate.** `LOCAL-CFT GATE PASS` on the merged tree; census 31 ≤ baseline 31; axiom sweep 612 decls, 40 reach `sorryAx`; 29 standard-linter notices, all `declaration uses 'sorry'`.
**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main` (lcft-36):** strict 0 → 0,
soft 17 → 17. **Frontier:** 36 → 31 (−5, all lcft-25, `Unramified.MaximalUnramified` 5 → 0).

### 2026-10-30 — task lcft-25-max-unramified, re-review after the merge of `main` = `47e25eb` (verdict approve)

**Scope.** Branch head `84b05f2`, the worker's second merge of `main` (`47e25eb`, lcft-36) into the
approved lcft-25 branch `4e6a3de`. `origin/main` is now `47e25eb` and is the merge base, so
`git diff origin/main...HEAD` is exactly the lcft-25 contribution plus its ledger. Checks:
`git diff d19f1f3 HEAD -- LocalClassFieldTheory/Unramified/` is empty, so the Lean is the approved
revision. The merge content diff `4e6a3de..84b05f2` on `InvariantMap/Order.lean`,
`UnitsCohomology/Basic.lean`, `content.tex` and the lcft-36 task file is identical, hunk for hunk,
to lcft-36's own `8bd117f..47e25eb`. `annotations.json` is unchanged against `main`.

**Gate.** The reviewer re-ran the gate on `84b05f2` and got `LOCAL-CFT GATE PASS`. The axiom sweep
covered 612 decls, of which 40 reach `sorryAx`. Census 31 ≤ baseline 31. Anchoring and naming are
OK. There are 29 standard-linter notices, all `declaration uses 'sorry'`. Scratch `#print axioms`
gives `[propext, Classical.choice, Quot.sound]` for `galMaximalUnramifiedEquivZHat_frobenius`,
`frobeniusMaximalUnramified_apply`, `isGalois_maximalUnramified`, `maximalUnramified` and
`frobeniusMaximalUnramified_ne_one`. So the `\leanok` on `def:max-unramified` and
`thm:gal-max-unramified` still holds. `generate.py` leaves `SUMMARY.md` byte-identical, the mirror
matches it, and `annotations.json` parses.

**Checks.** Statement faithfulness: PASS (unchanged, authorised pin). Stack: n/a (node 1 has no
cohomology). Copying: PASS. Genuineness: PASS. Quality: PASS. The optional follow-up from the
previous re-review still stands: the repeated four-line local-field-structure block in
`Unramified/MaximalUnramified.lean`.

**Debt.** Added: 0. Removed: 0. **Net delta vs `main@47e25eb`:** strict 0 → 0, soft 17 → 17.
**Frontier:** 36 → 31 (−5, all lcft-25, `Unramified.MaximalUnramified` 5 → 0).

### 2026-10-30 — task lcft-25-max-unramified, merge of `main` through lcft-53 (worker)

**Scope.** Third worker merge of local `main` (`f41b018`, after `lcft-53-herbrand-units`, census 34)
into the approved lcft-25 branch `d172d19`. Lean files, `content.tex` and `annotations.json`
auto-merged: lcft-53 touches only `InvariantMap/Order.lean` and `thm:herbrand-units`; lcft-25 only
`Unramified/MaximalUnramified.lean` and its two nodes. Conflicts resolved: `TechDebt.md` (mirror
re-synced, both Part III log sides kept, main's lcft-53 entries first), `dashboard/SUMMARY.md`
(regenerated) and `scripts/.sorry-baseline` (31 vs 34; re-derived with
`sorry_census.py --set-baseline` → 29).
**Gate.** `LOCAL-CFT GATE PASS` on the merged tree; census 29 ≤ baseline 29; axiom sweep 618 decls, 38 reach `sorryAx`; 27 standard-linter notices, all `declaration uses 'sorry'`.
**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main@f41b018`:** strict 0 → 0,
soft 17 → 17. **Frontier:** 34 → 29 (−5, all lcft-25, `Unramified.MaximalUnramified` 5 → 0).


### 2026-10-30 — task lcft-25-max-unramified, re-review after the merge of `main` = `f41b018` (verdict approve)

**Scope.** Branch head `588a104`, the worker's third merge of local `main` (`f41b018`, lcft-53) into
the approved lcft-25 branch `d172d19`. `origin/main` (`47e25eb`) is stale: it does not yet contain
lcft-53. So `git diff origin/main...HEAD` also shows lcft-53's `InvariantMap/Order.lean` and its
task file. The reviewed diff is `git diff main HEAD`, which contains exactly the lcft-25
contribution plus its ledger. Checks:
- `git diff 21695da HEAD -- LocalClassFieldTheory/Unramified/` is empty. The Lean is the approved
  revision 2, untouched by every merge since.
- `git diff f41b018 30a698b` touches only lcft-25's files: `MaximalUnramified.lean`, its two
  blueprint nodes, the task file, the baseline, `SUMMARY.md` and `TechDebt.md`.
- `annotations.json` is unchanged against `main` and parses.

**Gate.** The reviewer re-ran the gate on `588a104` and got `LOCAL-CFT GATE PASS`. The axiom
sweep covered 618 decls, of which 38 reach `sorryAx`. Census 29 ≤ baseline 29. Anchoring and naming
are OK. There are 27 standard-linter notices, all `declaration uses 'sorry'`. Scratch
`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for
`galMaximalUnramifiedEquivZHat_frobenius`, `frobeniusMaximalUnramified_apply`,
`frobeniusMaximalUnramified_ne_one`, `isGalois_maximalUnramified` and `maximalUnramified`, so the
`\leanok` on `def:max-unramified` and `thm:gal-max-unramified` still holds. `generate.py` leaves
`SUMMARY.md` byte-identical, and the mirror above is re-synced to it.

**Checks.** Statement faithfulness: PASS (unchanged; the `ofAdd (1 : ℤ)` pin was authorised at
the lcft-25 review). Stack: n/a (node 1 has no cohomology). Copying: PASS. Genuineness: PASS.
Quality: PASS. The optional follow-up still stands: factor the four-line local-field-structure
block (`valuativeRelOfFinite` / `ValuativeRel.topologicalSpace` /
`isNonarchimedeanLocalField_of_finite` / `valuativeExtension_valuativeRelOfFinite`). lcft-25's code
in `Unramified/MaximalUnramified.lean` repeats it seven times, for `n` and for `m`. It could be
replaced by a single helper that bundles the canonical structure on `Kₙ`, with no new
`local instance` seam.

**Debt.** Added: 0. Removed: 0. **Net delta vs `main@f41b018`:** strict 0 → 0, soft 17 → 17.
**Frontier:** 34 → 29 (−5, all lcft-25, `Unramified.MaximalUnramified` 5 → 0).

### 2026-10-30 — task lcft-37-norm-units-surjective (review; verdict approve)

**Scope.** Worker commit `0737f65` on top of the approved lcft-36 branch head `47e25eb`
(`git diff origin/main...HEAD` = this commit alone). Files: `UnitsCohomology/Basic.lean` (+39/−2,
the proof of `IsUnramified.norm_units_surjective` only), `content.tex` (`thm:norm-units-surjective`
gets `\leanok` and a new `\leanok` proof env), baseline 36 → 35, `SUMMARY.md`, the task file.

**Gate.** Re-run by the reviewer on `0737f65`: `LOCAL-CFT GATE PASS` (census 35 ≤ 35; dashboard
fresh; axiom sweep 570 decls, 44 reach `sorryAx`; anchoring and naming OK; 33 standard-linter
notices, all `declaration uses 'sorry'`). `#print axioms IsUnramified.norm_units_surjective` by the
reviewer: `[propext, Classical.choice, Quot.sound]`.

**Checks.** The signature is the scaffold's, unchanged: `∀ u : 𝒪[K]ˣ, ∃ w : 𝒪[L]ˣ,
N_{L/K} w = u`. This is the substantive (⊇) half of the node's `Nm(𝒪_Lˣ) = 𝒪_Kˣ`; the ⊆ half
(norms of units are units) is not stated, which is fine for the sole consumer
(`thm:universal-norms-trivial`). The route matches the new proof env. `Ĥ⁰(⊤, 𝒪[L]ˣ) = 0` comes from
`tateTrivial_integerUnits` (lcft-36, axiom-clean). CFT_clean's
`ContinuousCohomology.tateCohomologyZeroIso` presents it as `(𝒪[L]ˣ)^G / N_G`. The image of `u` is
invariant, hence `N_G w`, and `N_G w = ∏_σ σ w = Nm w` by `Algebra.norm_eq_prod_automorphisms`
(Galois by `IsUnramified.isGalois`). Every step is proved; nothing rests on an unstated
assumption. The proof stays on the CFT_clean `TateTrivial`/`tateCohomology` stack, with no copying
and no Lubin–Tate. Statement faithfulness, stack, copying, genuineness: PASS. Quality: PASS with two
soft follow-ups. The docstring is present and there are no `set_option`/`erw`/flags. The
`let : Fintype ↥⊤ := Fintype.ofFinite _` and the `let : MulDistribMulAction …` are load-bearing
instance plumbing (`tateCohomology` needs `Fintype`; the second fixes the action used by `•`).

**Debt.** Added: 2 soft `change` sites, key
`UnitsCohomology.Basic::change::IsUnramified.norm_units_surjective`, annotated `removable:true`
with the reviewer-verified replacements above (scratch copy, no warnings). Removed: none.
**Lesson (Part II "Soft debt").** When `rw [toMul_sum]` (or any `Additive`/`Multiplicative`
API lemma) fails on a `Rep` carrier `↑A`, do not `change` the hypothesis. Instantiate the lemma on
the `Additive` carrier with an explicit `f`, push the coercions there, and `trans` it into the
`Rep`-carrier hypothesis: default-transparency unification crosses the carrier seam. **Net delta of
this contribution:** strict 0 → 0, soft 17 → 19 (+2). **Frontier:** 36 → 35 (−1).
`UnitsCohomology.Basic` is now sorry-free.


### 2026-10-30 — task lcft-37-norm-units-surjective, merge of `main` through lcft-53 (worker)

**Scope.** Worker merge of local `main` (after `lcft-53-herbrand-units`, `f41b018`, census 34) into
the approved lcft-37 branch `c4207d6`. `InvariantMap/Order.lean`, `content.tex` and the lcft-53 task
file auto-merged (lcft-53 touches only `Order.lean`; lcft-37 only `UnitsCohomology/Basic.lean`).
Conflicts resolved: `TechDebt.md` (both log sides kept, mirror re-synced), `dashboard/SUMMARY.md`
(regenerated) and `scripts/.sorry-baseline` (tightened to the merged census 33). **Debt.** Added by
the merge: none. Removed: none. **Net delta vs `main`:** strict 0 → 0, soft 17 → 19 (+2, lcft-37's
approved `change` sites). **Frontier:** 34 → 33 (−1, lcft-37, UnitsCohomology.Basic 1 → 0).

### 2026-10-30 — task lcft-37-norm-units-surjective (post-merge re-review of `8584d58`; verdict approve)

**Scope.** Re-review after the worker merged local `main` (`f41b018`, lcft-53, census 34) into the
approved lcft-37 branch `c4207d6`. Note: `origin/main` (`47e25eb`) lags local `main`; the correct
base is local `main`, and `git diff main...HEAD` touches only `UnitsCohomology/Basic.lean` (the
proof of `IsUnramified.norm_units_surjective`), `thm:norm-units-surjective` in `content.tex`
(`\leanok` + new proof env), the baseline 34 → 33, `SUMMARY.md`, `annotations.json` (the lcft-37
soft key), the task file and this ledger. `git diff c4207d6 HEAD -- UnitsCohomology/Basic.lean` is
empty: the lcft-37 code is byte-identical to the approved commit. The lcft-53 side of the merge is
byte-identical to `main`.

**Gate.** Re-run by the reviewer on `8584d58`: `LOCAL-CFT GATE PASS`. 576 decls swept, 42 reach
`sorryAx`; census 33 ≤ baseline 33; anchoring and naming OK; 31 standard-linter notices.
`generate.py` leaves `SUMMARY.md` byte-identical; the mirror above matches it.

**Checks.** Statement faithfulness, stack, copying, genuineness: PASS, unchanged from the `0737f65`
approval (pinned signature unchanged; `⊇` half of `Nm(𝒪_Lˣ) = 𝒪_Kˣ`, the half the sole consumer
`thm:universal-norms-trivial` needs; CFT_clean `tateCohomologyZeroIso`/`normSubmodule` route;
axioms whitelist-only). Quality: PASS with the two soft follow-ups still open. The reviewer
re-verified both replacements on the merged tree (see the mirror's open items). The task-file note
"No new debt" is accurate for strict debt only; the contribution added 2 soft `change` sites.

**Debt added by the merge:** none. **Removed:** none. **Net delta (task vs. local `main`):** strict
0 → 0, soft 17 → 19 (+2, the approved `norm_units_surjective` sites, removable). **Frontier:**
34 → 33 (−1, `UnitsCohomology.Basic` 1 → 0).

### 2026-10-30 — task lcft-37-norm-units-surjective, merge of `main` through lcft-25 (worker)

**Scope.** Second worker merge of local `main` (after `lcft-25-max-unramified`, census 29) into the
approved lcft-37 branch `691f984`. Lean files, `content.tex` and `annotations.json` auto-merged:
lcft-25 touches only `Unramified/MaximalUnramified.lean` and its two nodes; lcft-37 only
`UnitsCohomology/Basic.lean` and `thm:norm-units-surjective`. Conflicts resolved: `TechDebt.md`
(mirror re-synced; Part III log auto-merged with main's lcft-25 entries before lcft-37's),
`dashboard/SUMMARY.md` (regenerated) and `scripts/.sorry-baseline` (33 vs 29; re-derived with
`sorry_census.py --set-baseline` → 28).
**Gate.** `LOCAL-CFT GATE PASS` on the merged tree; census 28 ≤ baseline 28; 26 standard-linter notices.
**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main`:** strict 0 → 0,
soft 17 → 19 (+2, lcft-37's approved `change` sites). **Frontier:** 29 → 28 (−1, lcft-37,
`UnitsCohomology.Basic` 1 → 0).

### 2026-10-30 — task lcft-37-norm-units-surjective (post-merge re-review of `043dbc4`; verdict approve)

**Scope.** Re-review after the worker's second merge of `main` (`65aa64e`, lcft-25, census 29) into
the approved lcft-37 branch `691f984`. `origin/main` = local `main` = `65aa64e` this time, so
`git diff origin/main...HEAD` is exactly the lcft-37 contribution: the proof of
`IsUnramified.norm_units_surjective` in `UnitsCohomology/Basic.lean`, `thm:norm-units-surjective`
in `content.tex` (`\leanok` plus a new `\leanok` proof env), baseline 29 → 28, `SUMMARY.md`,
`annotations.json` (the lcft-37 soft key), the task file and this ledger.
`git diff 691f984 HEAD -- LocalClassFieldTheory/UnitsCohomology/Basic.lean` is empty, so the Lean
code is byte-identical to the twice-approved commit.

**Gate.** Re-run by the reviewer on `043dbc4`: `LOCAL-CFT GATE PASS`. The axiom sweep scanned 618
decls, of which 37 reach `sorryAx`. Census 28 ≤ baseline 28. Anchoring and naming are OK, with 26
standard-linter notices. `generate.py` leaves `SUMMARY.md` byte-identical, and the mirror above
matches it. `annotations.json` parses.

**Checks.** Statement faithfulness, stack, copying, genuineness and quality are unchanged from the
`0737f65` and `8584d58` approvals. Statement faithfulness, stack, copying and genuineness pass.
Quality passes, with the two soft `change` follow-ups still open.

**Debt added by the merge:** none. **Removed:** none. **Net delta (task vs. `main`):** strict 0 → 0;
soft 17 → 19 (+2, the approved removable `norm_units_surjective` sites). **Frontier:** 29 → 28
(−1, `UnitsCohomology.Basic` 1 → 0).

### 2026-10-31 — task lcft-54-h2-card-cyclic (review; verdict request_changes)

**Scope.** Worker commit `9e394be` on top of the approved, not-yet-merged lcft-53 branch head
`f41b018` (`origin/main` = `47e25eb` is the merge base, so `git diff origin/main...HEAD` also shows
the already-approved lcft-53 work; the lcft-54 contribution is `git show 9e394be`). Files:
`InvariantMap/Order.lean` (body of `LocalField.natCard_H2_units_of_isCyclic`, +27), `content.tex`
(`thm:h2-card-cyclic` `\leanok` ×2), baseline 34 → 33, `SUMMARY.md`, the task file.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (576 decls swept, 42 reach `sorryAx`;
census 33 ≤ 33; anchoring and naming OK; 31 standard-linter notices, all
`declaration uses 'sorry'`). `#print axioms` by the reviewer: `natCard_H2_units_of_isCyclic` and
`herbrandG_units` both `[propext, Classical.choice, Quot.sound]`. `generate.py` leaves
`SUMMARY.md` byte-identical.

**Checks.** Statement: the pinned scaffold type `Nat.card (groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) = finrank K L`
is unchanged and is exactly `thm:h2-card-cyclic` (`[IsGalois K L] [IsCyclic Gal(L/K)]`, `Group`
structure only, `IsCyclic.commGroup` used inside the proof per `rem:lean-conventions`). Route is the
node's proof verbatim: periodicity (CFT_clean `tateCohomology_periodic_iso`, `χ = chi0`),
`tateCohomologyIsoGroupCohomology` in degrees 1, 2, Hilbert 90 (Mathlib's
`H1ofAutOnUnitsUnique` instance), `herbrandG_units`. Genuinely proved; no smuggled hypotheses.
Stack, copying: PASS. Faithfulness, genuineness: PASS.

**Quality: FAIL (one soft marker, misreported).** The task notes say "No new debt", but the
dashboard soft count went 17 → 18: `change Nat.card (tateCohomology A ((1 : ℕ) : ℤ)) = 1` in
`hH1`. Same pattern as lcft-53's first submission. Reviewer-verified replacement (scratch copy,
lakefile options, only the pre-existing `thm:h2-card-dvd` sorry warning) for both `hH2` and
`hH1`:
```lean
  have hH2 : Nat.card (groupCohomology A 2) = Nat.card (tateCohomology A 0) :=
    Nat.card_congr (e2.symm ≪≫
      TateCohomology.tateCohomologyIsoGroupCohomology A 2).toLinearEquiv.toEquiv |>.symm
  -- Hilbert 90: `Ĥ⁻¹ ≅ Ĥ¹ = H¹ = 0`.
  have hH1 : Nat.card (tateCohomology A (-1)) = 1 :=
    (Nat.card_congr (e1.symm ≪≫
      TateCohomology.tateCohomologyIsoGroupCohomology A 1).toLinearEquiv.toEquiv).trans
      (Nat.card_unique (α := groupCohomology.H1 A))
```
This also retires the `rw …; rfl` defeq closer in `hH2` (not scanner-tracked). Lesson filed in
Part II "Soft debt: `change` before a lemma application".

**Debt added:** `InvariantMap.Order::change::natCard_H2_units_of_isCyclic` (soft, 1 site, annotated
`removable:true` with the replacement). **Debt removed:** none. **Net delta (task):** strict 0 → 0,
soft 17 → 18 (+1). **Frontier:** 34 → 33 (−1, `InvariantMap.Order` 2 → 1); 36 → 33 vs `main`.

### 2026-10-31 — task lcft-54-h2-card-cyclic (re-review of revision `61e03a2`; verdict approve)

**Scope.** Worker revision `61e03a2` on top of `9e394be` + the reviewer ledger commit `0779483`.
`git show 61e03a2 -- LocalClassFieldTheory` replaces exactly the two `have`s `hH2`/`hH1` of
`LocalField.natCard_H2_units_of_isCyclic` with the reviewer-verified `≪≫` compositions (verbatim);
nothing else in Lean moved. The worker also deleted the now-stale annotation key and updated the
mirror (reviewer-owned files; edits checked and accepted as correct).

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (576 decls swept, 42 reach `sorryAx`;
census 33 ≤ baseline 33; anchoring and naming OK; 31 standard-linter notices, all
`declaration uses 'sorry'`). `generate.py` leaves `SUMMARY.md` byte-identical: soft 17,
`InvariantMap.Order` 5 (the five inherited lcft-52 sites), strict 0.

**Checks.** Statement (pinned, unchanged, = `thm:h2-card-cyclic`), stack (CFT_clean
`tateCohomology_periodic_iso` + `TateCohomology.tateCohomologyIsoGroupCohomology` + Mathlib Hilbert 90
+ `herbrandG_units`), copying, genuineness: PASS, as in the first review. Quality: PASS — no
`change`, no `rfl` defeq closer, no `set_option`, terminal `exact_mod_cast`.

**Ledger housekeeping.** The first lcft-54 review entry had been spliced *inside* the sentence
"insert new log entries directly above the `# Part IV` heading" (around the lcft-52 re-review
entry), which also left a stray level-1 heading line reading “# Part IV heading.”. The reviewer restored that
sentence and moved the lcft-54 entry here, to the end of Part III. **Next time:** anchor on the
full line `# Part IV — Mathlib TODOs`, not on the substring `# Part IV`.

**Debt added:** none. **Debt removed:** `InvariantMap.Order::change::natCard_H2_units_of_isCyclic`
(soft, 1 site; lesson in Part II "Degree mismatch after periodicity: compose the isos").
**Net delta (task vs. branch base `f41b018`):** strict 0 → 0, soft 17 → 17 (0).
**Frontier:** 34 → 33 (−1, `InvariantMap.Order` 2 → 1); 36 → 33 vs `origin/main`.

### 2026-10-31 — task lcft-54-h2-card-cyclic, merge of `main` through lcft-25 (worker)

**Scope.** Worker merge of local `main` (after `lcft-25-max-unramified`, census 29) into the
approved lcft-54 branch `adb48ae`. Lean files, `content.tex` and `annotations.json` auto-merged:
lcft-25 touches only `Unramified/MaximalUnramified.lean` and its two nodes; lcft-54 only
`InvariantMap/Order.lean` and `thm:h2-card-cyclic`. Conflicts resolved: `TechDebt.md` (mirror
re-synced, both Part III log sides kept, main's lcft-25 entries first), `dashboard/SUMMARY.md`
(regenerated) and `scripts/.sorry-baseline` (33 vs 29; re-derived with
`sorry_census.py --set-baseline` → 28).
**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main`:** strict 0 → 0,
soft 17 → 17. **Frontier:** 29 → 28 (−1, lcft-54, `InvariantMap.Order` 2 → 1).

### 2026-10-31 — task lcft-54-h2-card-cyclic, re-review after the merge of `main` through lcft-25 (verdict approve)

**Scope.** Branch head `16962e2` (worker merge of `main` = `65aa64e` into the approved `adb48ae`).
`git diff origin/main...HEAD -- LocalClassFieldTheory` is exactly the approved body of
`LocalField.natCard_H2_units_of_isCyclic` (the `≪≫` revision, no `change`, no `rfl` closer);
`content.tex` adds `\leanok` ×2 to `thm:h2-card-cyclic`; baseline 29 → 28; `annotations.json`
unchanged vs `main` (the transient lcft-54 key was added and deleted on the branch, net 0).

**Gate.** Re-run by the reviewer on the merged tree: `LOCAL-CFT GATE PASS` (618 decls swept, 37
reach `sorryAx`; census 28 ≤ baseline 28; anchoring and naming OK; 26 standard-linter notices).
`#print axioms`: `natCard_H2_units_of_isCyclic` and `herbrandG_units` both
`[propext, Classical.choice, Quot.sound]`. `generate.py` leaves `SUMMARY.md` byte-identical.

**Checks.** Statement faithfulness, stack, copying, genuineness, quality: PASS (unchanged from the
`61e03a2` approval). Worker's mirror re-sync and merge log entry checked against the regenerated
dashboard: correct.

**Debt added:** none. **Debt removed:** none. **Net delta vs `main@65aa64e`:** strict 0 → 0,
soft 17 → 17. **Frontier:** 29 → 28 (−1, `InvariantMap.Order` 2 → 1).

### 2026-10-31 — task lcft-54-h2-card-cyclic, merge of `main` through lcft-37 (worker)

**Scope.** Worker merge of local `main` (after `lcft-37-norm-units-surjective`, census 28) into the
approved lcft-54 branch `d83de0e`. Lean files, `content.tex` and `annotations.json` auto-merged:
lcft-37 touches only `UnitsCohomology/Basic.lean` and `thm:norm-units-surjective`; lcft-54 only
`InvariantMap/Order.lean` and `thm:h2-card-cyclic`. Conflicts resolved: `TechDebt.md` (mirror
re-synced; open-debt list takes `main`'s lcft-37 item; Part III log: main's lcft-37 entries placed
before the lcft-54 entries, the stray `---` between them dropped) and `dashboard/SUMMARY.md`
(regenerated). `scripts/.sorry-baseline` auto-merged to 28 on both sides; re-derived with
`sorry_census.py --set-baseline` → 27.
**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main`:** strict 0 → 0,
soft 19 → 19. **Frontier:** 28 → 27 (−1, lcft-54, `InvariantMap.Order` 2 → 1).

### 2026-10-31 — task lcft-54-h2-card-cyclic, re-review after the merge of `main` through lcft-37 (verdict approve)

**Scope.** Branch head `5ed5da9` (worker merge of local `main` = `ff186e6` into the approved
`d83de0e`). `git diff main...HEAD -- LocalClassFieldTheory` is exactly the approved body of
`LocalField.natCard_H2_units_of_isCyclic` (the `≪≫` revision: no `change`, no `rfl` closer);
`content.tex` adds `\leanok` ×2 to `thm:h2-card-cyclic`; baseline 28 → 27; `annotations.json`
identical to `main` (lcft-37's `norm_units_surjective` key carried over unchanged).

**Gate.** Re-run by the reviewer on the merged tree: `LOCAL-CFT GATE PASS` (618 decls swept, 36
reach `sorryAx`; census 27 ≤ baseline 27; dashboard fresh; anchoring and naming OK; 25
standard-linter notices). `#print axioms`: `natCard_H2_units_of_isCyclic` and `herbrandG_units`
both `[propext, Classical.choice, Quot.sound]`. `generate.py` leaves `SUMMARY.md` byte-identical.

**Checks.** Statement faithfulness (signature untouched; `Nat.card H²(Gal(L/K), Lˣ) = [L:K]` under
`[IsGalois K L] [IsCyclic Gal(L/K)]`, matching the node), stack, copying, genuineness (Hilbert 90 via
the `Unique (H1 A)` instance, periodicity, `herbrandG_units` — all axiom-clean), quality: PASS
(unchanged from the `61e03a2` approval). Worker's mirror re-sync and merge log entry checked against
the regenerated dashboard: correct.

**Debt added:** none. **Debt removed:** none. **Net delta vs `main@ff186e6`:** strict 0 → 0,
soft 19 → 19. **Frontier:** 28 → 27 (−1, `InvariantMap.Order` 2 → 1).

### 2026-10-31 — task lcft-40-inv-unramified (review; verdict approve)

**Scope.** Worker commit `1a60a3d` on `origin/main` = `47e25eb`. Files: `InvariantMap/Unramified.lean`
(+92: the two `invUnramified` sorries filled; one public lemma
`IsUnramified.apply_frobenius_mem_cyclicTarget` plus four private helpers), `content.tex`
(`def:inv-unramified` gets `\leanok` and a second `\lean{}` anchor; `thm:h2-int-hom` gets
`\leanok` on the statement and proof), baseline 36 → 34, `SUMMARY.md`, the task file.

**Gate.** Re-run by the reviewer on `1a60a3d`: `LOCAL-CFT GATE PASS` (census 34 ≤ 34; dashboard
fresh; axiom sweep 587 decls, 44 reach `sorryAx`; anchoring and naming OK; 33 standard-linter
notices). `#print axioms` by the reviewer: `LocalField.invUnramified`,
`LocalField.IsUnramified.apply_frobenius_mem_cyclicTarget`, `groupCohomology.H2TrivialIntAddEquiv`:
all `[propext, Classical.choice, Quot.sound]`, so both `\leanok` certifications are justified.

**Checks.** The `invUnramified` signature and data are the scaffold's, unchanged: `AddEquiv.ofBijective`
of `codRestrict (eval_{Frob} ∘ H2TrivialIntAddEquiv ∘ groupCohomologyUnitsIso.hom)`. This is the
node's composite `H²(G,Lˣ) → H²(G,ℤ) ≅ Hom(G,ℚ/ℤ) → (1/n)ℤ/ℤ`, not a `Classical.choice` iso. Range
proof: `χ(Frob)` is killed by `n = orderOf Frob = [L:K]` (`h.orderOf_frobenius`). Injectivity: a
character is determined on the generator `Frob` (`h.zpowers_frobenius`). Surjectivity: `ZMod.lift`
∘ `zmodAddEquivOfGenerator`. This is the node's parenthetical "bijective because Frob generates the
cyclic group G of order n". The new public lemma states exactly the "lands in (1/n)ℤ/ℤ" clause. CFT_clean
`cyclicTarget`/`QModZ` stack throughout; no copying; no Lubin–Tate. Statement faithfulness, stack,
copying, genuineness, quality: PASS.

**Reviewer measurements (scratch copies of `Unramified.lean`, `lake env lean`).**
- `mem_cyclicTarget_of_nsmul_eq_zero` / `nsmul_eq_zero_of_mem_cyclicTarget`: both `change`s are
  retired by `rw [cyclicTarget, AddSubgroup.mem_zmultiples_iff]` followed by
  `rw [cyclicGen, qmod, qmodHom, QuotientAddGroup.mk'_apply, …]`, which compiles with no new
  warnings. **Lesson:** CFT_clean's wrappers are `implicit_reducible` defs, so plain
  `rw [cyclicGen, qmod, qmodHom]` unfolds them. Rewrite `mem_zmultiples_iff` *before* `refine ⟨k, ?_⟩`,
  otherwise the goal is a beta-redex `(fun x => x • cyclicGen n) k = q` and `rw` misses.
- `invUnramified` surjectivity `change`: **not** retired. Tried `simp [hχ]`,
  `simp [Iso.toLinearEquiv, hχ]`, an `iso.inv.hom` preimage + `simp`,
  `rw [AddMonoidHom.codRestrict_apply, …]` (pattern not found), and a `congrArg … |>.trans hχ`
  term (fails to elaborate). **Where the difficulty lies:** the coerced
  `AddMonoidHom.codRestrict … x` is not in the syntactic form simp/rw lemmas expect, and nothing
  reduces it short of `change`. The fix is a `rfl` `@[simp]` lemma for
  `(invUnramified K L h x : QModZ)`. thm:inv-unramified-map (the remaining sorry of this file)
  will need it anyway.

**Non-blocking follow-ups.**
(a) Apply the two verified `rw` replacements (annotations.json has the exact text).
(b) Add a `coe_invUnramified_apply` `rfl` simp lemma and use it to retire the third `change`.
(c) `mem_cyclicTarget_of_nsmul_eq_zero` + `nsmul_eq_zero_of_mem_cyclicTarget` together are
`x ∈ cyclicTarget n ↔ n • x = 0` (`n ≠ 0`), a natural CFT_clean `AxiomsSubstrate` lemma
(`mem_cyclicTarget_iff_nsmul_eq_zero`). `eq_of_apply_generator` / `exists_apply_generator_eq` are
generic cyclic-group facts that belong in Mathlib's `GroupTheory/SpecificGroups/Cyclic`. All four
are private for now, so nothing leaks.

**Debt.** Added: 3 soft `change` (InvariantMap.Unramified: `mem_cyclicTarget_of_nsmul_eq_zero`,
`nsmul_eq_zero_of_mem_cyclicTarget`, `invUnramified`), all annotated `removable:true`. Strict:
none. Removed: none. **Net delta:** strict 0 → 0, soft 17 → 20 (+3).
**Frontier:** 36 → 34 (−2).

*(Entry restored by the `81a9796` re-review: the worker's merge of `main` dropped this log
section and left an orphaned copy of its mirror-sync paragraph in the log.)*

### 2026-10-31 — task lcft-40-inv-unramified, merge of `main` through lcft-53 (worker)

**Scope.** Worker merge of local `main` (after `lcft-53-herbrand-units`, `f41b018`, census 34) into
the approved lcft-40 branch `f71057c`. Lean files, `content.tex` and `annotations.json`
auto-merged; lcft-53 touches only `InvariantMap/Order.lean` and `thm:herbrand-units`, lcft-40 only
`InvariantMap/Unramified.lean` and `def:inv-unramified`/`thm:h2-int-hom`, so the code is disjoint.
Conflicts resolved: `TechDebt.md` (both log sides kept, mirror re-synced) and `dashboard/SUMMARY.md`
(regenerated). `scripts/.sorry-baseline` tightened 34 → 32, the merged census. **Debt.** Added by the
merge: none. Removed: none. **Net delta vs `main`:** strict 0 → 0, soft 17 → 20 (+3, lcft-40).
**Frontier:** 34 → 32 (−2, lcft-40, InvariantMap.Unramified 3 → 1).

### 2026-10-31 — task lcft-40-inv-unramified (post-merge re-review of `81a9796`; verdict request_changes)

**Scope.** Re-review after the worker merged local `main` (`f41b018`, through lcft-53) into the
approved lcft-40 branch. Note `origin/main` is stale (`47e25eb`); the honest task diff is
`main...HEAD` = `InvariantMap/Unramified.lean` (+92), `def:inv-unramified`/`thm:h2-int-hom`
(`\leanok`, anchor), baseline 34 → 32, `SUMMARY.md`, task file, ledger, `annotations.json`.
`git diff 1a60a3d HEAD -- InvariantMap/Unramified.lean` is empty, so the lcft-40 Lean code is the
code approved at `f71057c`; `Order.lean` equals `main`'s.

**Gate.** Re-run by the reviewer on `81a9796`: `LOCAL-CFT GATE PASS` (593 decls swept, 42 reach
`sorryAx`; census 32 ≤ 32; anchoring and naming OK; 31 standard-linter notices).
`generate.py` leaves `SUMMARY.md` byte-identical.

**Checks.** Statement faithfulness, stack, copying, genuineness: PASS (unchanged from the `1a60a3d`
review; the composite is `eval_{Frob} ∘ H2TrivialIntAddEquiv ∘ groupCohomologyUnitsIso.hom`,
exactly the node's, and bijectivity uses `zpowers_frobenius` and `orderOf_frobenius`). Quality:
FAIL (cheap). The branch adds three soft `change`s, and all three are now measured removable. This
matches the lcft-53 precedent (`95b4ad2`, request_changes for three removable soft `change`s). The
task notes also say "No new tracked debt" but do not mention the three soft additions.

**Reviewer measurement (scratch copy of `Unramified.lean`, `lake env lean`).** With all three
replacements applied together, the file compiles, the only warning is the pre-existing `sorry` in
`invUnramified_galoisUnitsMap`, and `#print axioms LocalField.invUnramified` gives
`[propext, Classical.choice, Quot.sound]`.

**Lesson (field note).** *Seeing through a `codRestrict`/`ofBijective` coercion without
`change`.* `simp` and `rw` cannot rewrite inside the coerced `AddMonoidHom.codRestrict … x`. But a
`congrArg (fun z => F z) (e.apply_symm_apply _)` term whose *type* is stated about the bare
composite unifies with the `Subtype.val` goal at default transparency. Close the remaining
equation with `.trans (by rw […])`. The idea is the same as lcft-53's `h.trans ?_` lesson: make
unification do the unfolding, not `change`.

**Debt added (branch vs `main`):** soft +3 (InvariantMap.Unramified:
`mem_cyclicTarget_of_nsmul_eq_zero`, `nsmul_eq_zero_of_mem_cyclicTarget`, `invUnramified`).
Strict +0. **Removed:** none yet. **Net delta:** strict 0 → 0, soft 17 → 20 (→ 17 once the
requested fixes land). **Frontier:** 34 → 32 (−2, InvariantMap.Unramified 3 → 1).
**Ledger repair:** restored the lost `1a60a3d` review entry and removed the orphaned stale sync
block (it listed InvariantMap.Order 4, which was already wrong).

### 2026-10-31 — task lcft-40-inv-unramified (re-review of `e0140c8`; verdict approve)

**Scope.** The worker's revision commit `e0140c8` on top of `81a9796` (merge-base with `main` =
`f41b018`). Lean delta vs `81a9796`: only the three soft `change` sites in
`InvariantMap/Unramified.lean` changed. No signature or data changed, and no other decl moved.
`annotations.json` drops the three orphaned `InvariantMap.Unramified::change::*` keys, so it is
identical to `main`'s. `SUMMARY.md` was regenerated, and the task notes record the retirement.

**Gate.** Re-run by the reviewer on `e0140c8`: `LOCAL-CFT GATE PASS` (593 decls swept, 42 reach
`sorryAx`; census 32 ≤ 32; anchoring and naming OK; 31 standard-linter notices). `generate.py`
leaves `SUMMARY.md` byte-identical. The reviewer ran `#print axioms` (scratch) on
`LocalField.invUnramified`, `LocalField.IsUnramified.apply_frobenius_mem_cyclicTarget` and
`groupCohomology.H2TrivialIntAddEquiv`. All three give `[propext, Classical.choice, Quot.sound]`,
so the `\leanok` on def:inv-unramified and thm:h2-int-hom (statement + proof) is justified.

**Checks.** Statement faithfulness: PASS. The `invUnramified` type is the scaffold's. Its data is
the node's composite `eval_{Frob} ∘ H2TrivialIntAddEquiv ∘ groupCohomologyUnitsIso.hom`,
codomain-restricted to `cyclicTarget (finrank K L)`. The new public anchor
`apply_frobenius_mem_cyclicTarget` is exactly the node's clause "lands in (1/n)ℤ/ℤ". Stack (CFT_clean
`cyclicTarget`/`QModZ`): PASS. Copying / Lubin–Tate: PASS (none). Genuineness: PASS. Bijectivity is
proved from `zpowers_frobenius`, `orderOf_frobenius` and `card_aut_eq_finrank`, with no hidden
assumption. Quality: PASS. All three requested soft retirements were applied verbatim, every
helper has a docstring, and terminal `simp` is used only as a closer.

**Lesson (confirmed in tree).** The two techniques from the `81a9796` re-review both hold in
committed code:
(1) Unfold CFT_clean's `implicit_reducible` wrappers with plain `rw [cyclicTarget, …]`, and do it
*before* `refine ⟨k, ?_⟩` so the goal is not a beta-redex.
(2) To see through a `codRestrict`/`ofBijective` coercion, state a `congrArg` term about the bare
composite and let unification do the unfolding; `change` is not needed.

**Non-blocking follow-ups (carried).** Add a `coe_invUnramified_apply` `rfl` simp lemma; it is
useful for thm:inv-unramified-map. Upstream candidates: `mem_cyclicTarget_iff_nsmul_eq_zero` for
CFT_clean, and the two cyclic-group helpers for Mathlib (`GroupTheory/SpecificGroups/Cyclic`).

**Debt added:** none. **Removed:** soft 3 (InvariantMap.Unramified:
`mem_cyclicTarget_of_nsmul_eq_zero`, `nsmul_eq_zero_of_mem_cyclicTarget`, `invUnramified`).
**Net delta (branch vs merge-base `f41b018`):** strict 0 → 0, soft 17 → 17 (0). Relative to the
previous review, soft 20 → 17 (−3). **Frontier:** 34 → 32 (−2, InvariantMap.Unramified 3 → 1).

### 2026-10-31 — task lcft-40-inv-unramified, merge of `main` through lcft-25 (worker)

**Scope.** Worker merge of local `main` = `65aa64e` (after `lcft-25-max-unramified`) into the
approved lcft-40 branch `0972e43`. Lean files and `content.tex` auto-merged: lcft-25 touches only
`Unramified/MaximalUnramified.lean` and its nodes, lcft-40 only `InvariantMap/Unramified.lean` and
`def:inv-unramified`/`thm:h2-int-hom`. Conflicts were confined to `scripts/.sorry-baseline`,
`dashboard/SUMMARY.md` and this file. They were resolved by setting the baseline to 27
(= 29 − 2), regenerating the dashboard, re-syncing the mirror, and keeping both task logs.

**Debt.** Added: 0. Removed: 0 (relative to the approved branch). **Net delta vs `main@65aa64e`:**
strict 0 → 0, soft 17 → 17. **Frontier:** 29 → 27 (−2, InvariantMap.Unramified 3 → 1).

### 2026-10-31 — task lcft-40-inv-unramified (post-merge re-review of `60898e0`; verdict approve)

**Scope.** The worker's merge commit `60898e0` (local `main` = `65aa64e`, through lcft-25, into the
approved branch `0972e43`). Lean delta vs `origin/main`: only `InvariantMap/Unramified.lean`, and
the Lean text is identical to the approved `e0140c8`. The other files in the diff are
`content.tex` (the `\leanok`s on def:inv-unramified and thm:h2-int-hom, plus the new `\lean{}` anchor
`apply_frobenius_mem_cyclicTarget`), `SUMMARY.md`, `.sorry-baseline` (29 → 27), the task file and
this ledger. `annotations.json` is identical to `main`'s.

**Gate.** Re-run by the reviewer on `60898e0`: `LOCAL-CFT GATE PASS`. 635 decls were swept and 37
reach `sorryAx`. Census 27 ≤ 27, anchoring OK, naming OK, 26 standard-linter notices (all
`declaration uses 'sorry'`). `generate.py` leaves `SUMMARY.md` byte-identical. The reviewer ran
`#print axioms` (scratch) on the merged tree for `LocalField.invUnramified`,
`LocalField.IsUnramified.apply_frobenius_mem_cyclicTarget` and
`groupCohomology.H2TrivialIntAddEquiv`. All three give `[propext, Classical.choice, Quot.sound]`,
so the `\leanok`s still hold after lcft-25 landed.

**Checks.** Statement faithfulness: PASS (the scaffold signature is unchanged, and the data is the
node's composite `eval_{Frob} ∘ H2TrivialIntAddEquiv ∘ v_L`). Stack: PASS. Copying / Lubin–Tate:
PASS. Genuineness: PASS. Quality: PASS (no change since the `e0140c8` approval). Merge hygiene:
PASS. Only the expected ledger, baseline and dashboard files conflicted, and both task logs were
kept.

**Debt added:** none. **Removed:** none (relative to the approved branch). **Net delta vs
`main@65aa64e`:** strict 0 → 0, soft 17 → 17 (0). **Frontier:** 29 → 27 (−2,
InvariantMap.Unramified 3 → 1; only `invUnramified_galoisUnitsMap`, thm:inv-unramified-map,
remains).

### 2026-10-31 — task lcft-40-inv-unramified, merge of `main` through lcft-37 (worker)

**Scope.** Worker merge of local `main` (after `lcft-37-norm-units-surjective`, census 28) into the
approved lcft-40 branch `367ec78`. Lean files and `content.tex` auto-merged: lcft-37 touches only
`UnitsCohomology/Basic.lean` and `thm:norm-units-surjective`, lcft-40 only
`InvariantMap/Unramified.lean` and `def:inv-unramified`/`thm:h2-int-hom`. Conflicts were confined
to `scripts/.sorry-baseline`, `dashboard/SUMMARY.md` and this file. Resolved by re-deriving the
baseline with `sorry_census.py --set-baseline` (→ 26 = 28 − 2), regenerating the dashboard,
re-syncing the mirror (lcft-37's open `norm_units_surjective` soft items kept, lcft-40's retired
note kept), and keeping both task logs (lcft-37's entries moved before lcft-40's, chronologically).

**Debt.** Added by the merge: none. Removed: none. **Net delta vs `main`:** strict 0 → 0,
soft 19 → 19. **Frontier:** 28 → 26 (−2, lcft-40, InvariantMap.Unramified 3 → 1).

### 2026-10-31 — task lcft-40-inv-unramified (post-merge re-review of `7a1024c`; verdict approve)

**Scope.** The worker's merge commit `7a1024c` (local `main` = `ff186e6`, through lcft-37, into the
approved branch `367ec78`). `origin/main` is stale (`65aa64e`, before lcft-37), so
`git diff origin/main...HEAD` also shows lcft-37's already-reviewed `norm_units_surjective` work.
The honest task diff is `git diff main HEAD`. It touches only `InvariantMap/Unramified.lean`
(Lean text identical to the approved `e0140c8`), `content.tex` (the `\leanok`s on
def:inv-unramified and thm:h2-int-hom, plus the `apply_frobenius_mem_cyclicTarget` anchor),
`SUMMARY.md`, `.sorry-baseline` (28 → 26), the lcft-40 task file and this ledger.
`annotations.json` is identical to `main`'s. No lcft-37 text in this file was lost in the conflict
resolution: the only `-` lines vs `main` are the superseded mirror header, the frontier row and one
re-wrapped line.

**Gate.** Re-run by the reviewer on `7a1024c`: `LOCAL-CFT GATE PASS`. 635 decls were swept and 36
reach `sorryAx`. Census 26 ≤ 26, the dashboard is fresh and agrees, anchoring OK, naming OK, and
there are 25 standard-linter notices (all `declaration uses 'sorry'`). The only own-module warning in
`InvariantMap/Unramified.lean` is the out-of-scope `invUnramified_galoisUnitsMap` sorry (line 144).
The reviewer ran `#print axioms` (scratch) on the merged tree. Both `LocalField.invUnramified` and
`LocalField.IsUnramified.apply_frobenius_mem_cyclicTarget` give `[propext, Classical.choice,
Quot.sound]`, so the `\leanok`s still hold after lcft-37 landed.

**Checks.** Statement faithfulness: PASS (scaffold signature unchanged; the data is the node's
composite `eval_{Frob} ∘ H2TrivialIntAddEquiv ∘ v_L` restricted to `cyclicTarget (finrank K L)`).
Stack: PASS. Copying / Lubin–Tate: PASS. Genuineness: PASS. Quality: PASS (no change since the
`e0140c8` approval). Non-blocking polish is carried forward: bind
`groupCohomologyUnitsIso K L h 2 two_pos` once (it is repeated five times in the bijectivity term),
and add the `coe_invUnramified_apply` simp lemma. Merge hygiene: PASS.

**Debt added:** none. **Removed:** none (relative to the approved branch). **Net delta vs
`main@ff186e6`:** strict 0 → 0, soft 19 → 19 (0). **Frontier:** 28 → 26 (−2,
InvariantMap.Unramified 3 → 1).

### 2026-10-31 — task lcft-40-inv-unramified (worker merge of `main@94a749e`)

**Scope.** Merge of local `main` = `94a749e` (through lcft-54, census 27) into the approved lcft-40
branch `dd2a07c` (census 26) after the orchestrator's merge into `main` failed on a race. Conflicts
only in bookkeeping: `scripts/.sorry-baseline`, `dashboard/SUMMARY.md`, `TechDebt.md`. No Lean or
blueprint conflict (`content.tex` auto-merged: lcft-54 touches `thm:h2-card-cyclic`, lcft-40
touches `def:inv-unramified`/`thm:h2-int-hom`; `InvariantMap/Order.lean` and
`InvariantMap/Unramified.lean` are disjoint).

**Resolution.** Baseline 25 (= 27 − 2 = 26 − 1); dashboard regenerated on the merged tree; mirror
re-synced; both log sections kept (lcft-54's entries, then lcft-40's).

**Debt added by the merge:** none. **Removed:** none. **Net delta vs `main@94a749e`:** strict 0 → 0,
soft 19 → 19. **Frontier:** 27 → 25 (−2, InvariantMap.Unramified 3 → 1).

### 2026-10-31 — task lcft-40-inv-unramified (post-merge re-review of `dbea40f`; verdict approve)

**Scope.** The worker's merge commit `dbea40f` (local `main` = `94a749e`, through lcft-54, into the
approved branch `dd2a07c`). `origin/main` is stale (`ff186e6`, before lcft-54), so
`git diff origin/main...HEAD` also shows lcft-54's already-reviewed `natCard_H2_units_of_isCyclic`
proof. The honest task diff is `git diff main HEAD`: `InvariantMap/Unramified.lean` (Lean text
identical to the approved `e0140c8`/`dd2a07c`; `git diff dd2a07c HEAD` touches only lcft-54's
files plus bookkeeping), `content.tex` (the `\leanok`s on def:inv-unramified and thm:h2-int-hom
and the `apply_frobenius_mem_cyclicTarget` anchor), `SUMMARY.md`, `.sorry-baseline` (27 → 25),
the lcft-40 task file and this ledger. `InvariantMap/Order.lean` and `annotations.json` are
identical to `main`'s. No lcft-54 ledger text was lost: all six lcft-54 log headings survive, and
the only `-` lines vs `main` are the superseded mirror header, the frontier row and one re-wrapped
line.

**Gate.** Re-run by the reviewer on `dbea40f`: `LOCAL-CFT GATE PASS` (635 decls swept, 35 reach
`sorryAx`; census 25 ≤ 25; dashboard fresh and agreeing; anchoring OK; naming OK; 24
standard-linter notices, all `declaration uses 'sorry'`). Scratch `#print axioms` on the merged
tree: `LocalField.invUnramified`, `LocalField.IsUnramified.apply_frobenius_mem_cyclicTarget` and
`groupCohomology.H2TrivialIntAddEquiv` all `[propext, Classical.choice, Quot.sound]`, so the three
`\leanok`s still hold after lcft-54 landed. Worktree clean after the gate.

**Checks.** Statement faithfulness: PASS (signature unchanged; data is the node's composite
`eval_{Frob} ∘ H2TrivialIntAddEquiv ∘ v_L` co-restricted to `cyclicTarget (finrank K L)`; the new
public lemma is exactly "χ(Frob) ∈ (1/n)ℤ/ℤ" from the node). Stack: PASS (`cyclicTarget`/`QModZ`
from CFT_clean). Copying / Lubin–Tate: PASS. Genuineness: PASS. Quality: PASS (unchanged since the
`e0140c8` approval; carried-forward non-blocking polish: bind
`groupCohomologyUnitsIso K L h 2 two_pos` once, add `coe_invUnramified_apply`). Merge hygiene: PASS.

**Debt added:** none. **Removed:** none (relative to the approved branch). **Net delta vs
`main@94a749e`:** strict 0 → 0, soft 19 → 19 (0). **Frontier:** 27 → 25 (−2,
InvariantMap.Unramified 3 → 1).

### 2026-10-31 — task lcft-55-h2-card-dvd (review; verdict approve)

**Scope.** Worker commit `7223c7a` on top of the approved lcft-54 head `94a749e`. Reviewed diff
(`94a749e..7223c7a`): `InvariantMap/Order.lean` proves `LocalField.natCard_H2_units_dvd` and adds
the proved helper `LocalField.natCard_H2_quotientToInvariants_units_of_isCyclic`, which is
anchored in `thm:h2-card-dvd`'s `\lean{}`. It also adds two imports (`GroupCohomology.Galois`,
`GroupCohomology.OrderBound`). `content.tex` adds `\leanok` ×2 to `thm:h2-card-dvd`; baseline
27 → 26; the task file is updated. `annotations.json` is unchanged.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (621 decls swept, 35 reach `sorryAx`;
census 26 ≤ baseline 26; dashboard fresh; anchoring and naming OK; 24 standard-linter notices, one
fewer than before). `#print axioms`: `natCard_H2_units_dvd` and
`natCard_H2_quotientToInvariants_units_of_isCyclic` both give `[propext, Classical.choice,
Quot.sound]`. Running `generate.py` leaves `SUMMARY.md` byte-identical.

**Checks.**
- *Statement faithfulness:* PASS. The pinned conclusion `Nat.card H²(Gal(L/K), Lˣ) ∣ finrank K L`
  under `[IsGalois K L]` is unchanged. The new `omit [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L] in` only drops unused instance
  hypotheses, so the theorem gets more general and is still the node. There are no explicit-argument
  changes and no downstream callers. The helper says
  `|H²(Gal(M/F) ⧸ N, (Mˣ)ᴺ)| = [Gal(M/F) : N]` for cyclic `Gal(M/F) ⧸ N` over a local `F`. This is
  exactly the proof sketch's "has order `[H:N]` by Theorem `thm:h2-card-cyclic` over the base `Lᴴ`".
- *Stack:* PASS. It uses the repo's abstract bound `groupCohomology.natCard_H2_dvd_of_cyclic_layers`
  (lcft-51), Mathlib's `groupCohomology`, and the lcft-50 `IsGalois.unitsRepInvariantsIso`. No
  finite-`G` Tate drift beyond what lcft-54 already uses.
- *Copying:* PASS. No Lubin–Tate, and the route is the blueprint's own.
- *Genuineness:* PASS. Hilbert 90 comes from the `Unique (H1 _)` instance along
  `subgroupEquivAlgEquiv`. The cyclic layers come from lcft-54 over `Lᴴ`. Every dependency is
  axiom-clean.
- *Quality:* PASS. Docstrings are present, the `omit … in` idiom matches the rest of the file, and
  there is no `erw`, `set_option` or `change`. The single `ext x; rfl` closes the `mapIso`
  compatibility goal, where the two actions are definitionally the same `σ • x`.

**Debt added:** none. **Debt removed:** none. **Net delta vs `main@ff186e6`:** strict 0 → 0,
soft 19 → 19. **Frontier:** 27 → 26 for this task (−1; `InvariantMap.Order` 1 → 0, now sorry-free).
That is 28 → 26 against `main` together with lcft-54. Lesson recorded in Part II ("Rebasing a
cohomology layer onto an intermediate field").

### 2026-10-31 — task lcft-55-h2-card-dvd, merge of `main` through lcft-40 (worker)

**Scope.** Worker merge of local `main` = `0bdfa1e` (through lcft-40, census 25) into the approved
lcft-55 branch `998d523` (census 26), after the orchestrator's merge into `main` failed on a race.
Lean files and `content.tex` auto-merged: lcft-40 touches only `InvariantMap/Unramified.lean` and
`def:inv-unramified`/`thm:h2-int-hom`, lcft-55 only `InvariantMap/Order.lean` and
`thm:h2-card-dvd`. Conflicts were confined to `scripts/.sorry-baseline`, `dashboard/SUMMARY.md` and
this file. Resolved by re-deriving the baseline with `sorry_census.py --set-baseline` (→ 24 =
25 − 1), regenerating the dashboard, re-syncing the mirror, and keeping both task logs (lcft-40's
entries, then lcft-55's).

**Debt added by the merge:** none. **Removed:** none. **Net delta vs `main@0bdfa1e`:** strict 0 → 0,
soft 19 → 19. **Frontier:** 25 → 24 (−1, lcft-55, `InvariantMap.Order` 1 → 0).

### 2026-10-31 — task lcft-55-h2-card-dvd, post-merge re-review (reviewer; verdict approve)

**Scope.** Branch head `1202d29` = worker merge of `main@0bdfa1e` into the approved `998d523`.
`origin/main` is an ancestor of the head. The Lean diff against `main` is unchanged from the approved
`7223c7a`: `InvariantMap/Order.lean` only (proof of `natCard_H2_units_dvd`, the proved helper
`natCard_H2_quotientToInvariants_units_of_isCyclic`, two imports, the `omit … in`). Merge conflicts
were confined to `scripts/.sorry-baseline`, `dashboard/SUMMARY.md`, and this file; all three were
re-derived, not hand-edited.

**Gate.** Re-run on the merged tree: `LOCAL-CFT GATE PASS` (638 decls swept, 34 reach `sorryAx`;
census 24 ≤ baseline 24; anchoring and naming OK; 23 standard-linter notices). `#print axioms` on
the merged tree gives `[propext, Classical.choice, Quot.sound]` for both lcft-55 decls.
`generate.py` leaves `SUMMARY.md` byte-identical. `sorry_census.py` total 24 matches the baseline.

**Checks (all PASS, same as the pre-merge review).** The statement is the pinned node. The `omit`
only drops `L`'s unused valuative instances, and `K` keeps its local-field hypotheses, which the
cyclic case needs. There are still no callers outside `Order.lean`. The stack is unchanged. There is
no copying. The proof is genuine. Quality is unchanged.

**Debt added:** none. **Removed:** none. **Net delta vs `main@0bdfa1e`:** strict 0 → 0, soft 19 → 19.
**Frontier:** 25 → 24 (−1). `annotations.json` is unchanged: lcft-55 adds no marker.

### 2026-10-31 — task lcft-41-inv-unramified-map (review; verdict request_changes)

**Scope.** Worker commit `e0f989f` on `origin/main` = `0bdfa1e`. Files: `InvariantMap/Unramified.lean`
(+197: body of `LocalField.invUnramified_galoisUnitsMap` plus five new sorry-free helpers:
`groupCohomology.cochainsMapShortComplexHom`, `groupCohomology.map_comp_δ`,
`groupCohomology.H2TrivialIntAddEquiv_map`, `groupCohomology.map_id_zsmul_apply`,
`LocalField.addVal_units_map_algebraMap_of_isUnramified`), `content.tex` (thm:inv-unramified-map
`\leanok` ×2, helpers in its `\lean{}`, proof sketch expanded), baseline 25 → 24, `SUMMARY.md`,
task file.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (650 decls swept, 34 reach `sorryAx`;
census 24 ≤ 24; anchoring and naming OK; 23 standard-linter notices). `generate.py` leaves
`SUMMARY.md` byte-identical. Scratch `#print axioms`: the main theorem,
`H2TrivialIntAddEquiv_map`, `addVal_units_map_algebraMap_of_isUnramified` all
`[propext, Classical.choice, Quot.sound]`, so the `\leanok`s are justified.

**Checks.** Statement faithfulness: PASS. The pinned signature is unchanged and is the node
(`inv_{N/L}(map x) = [L:K]·inv_{M/K}(x)` in `ℚ/ℤ`, `M/K`, `N/L` unramified). The helpers state
exactly the sketch's facts: `v_N|_{Mˣ} = e(L/K)·v_M`, change-of-group naturality of `δ` and of
`H²(·,ℤ) ≅ Hom(·,ℚ/ℤ)` (= precomposition), `[n]_* = n·`. Stack: PASS (CFT_clean `QModZ`,
`TateCohomology.hTwoZIsoHOneQModZ`/`qSES_shortExact`, the repo's `invUnramified`). Copying /
Lubin–Tate: PASS. Genuineness: PASS. `Frob_{N/L}|_M = Frob_{M/K}^f` comes from the already-proved
`frobenius_restrict`, and `e·f = [L:K]` from `ramificationIdx_mul_inertiaDeg`; nothing is assumed.
**Quality: FAIL (cheap).** (i) Five new soft `change`s, while the task notes say "No new debt". This
is the lcft-53/54/40 pattern again. Four are measured removable with shorter code (see the open
items above). (ii) `have h0 : galoisUnitsMap … = map r φ 2 := rfl` in the main proof is dead (never
used). (iii) In `H2TrivialIntAddEquiv_map`'s `key`, `simp [groupCohomology.H2TrivialIntAddEquiv]`
is a non-terminal flexible `simp` followed by `rfl`. `simp?` gives a `simp only` list, which the
reviewer verified keeps the proof green.

**Reviewer measurement (scratch copy of `Unramified.lean`, lakefile options).** With
`coe_invUnramified_apply` added, `Φ` dropped, the three `addVal` and the main `change`s removed and
`h0` deleted, the file compiles with no warnings and stays axiom-clean. One `change` is left
(`map_id_zsmul_apply`, not requested). Applying the `simp only` list too also compiles clean.

**Non-blocking (info).** CFT_clean already has the `qSES` special case of the new
`map_comp_δ`/`H2TrivialIntAddEquiv_map` chain: `TateCohomology.hTwoZIsoHOneQModZ_naturality` and
`map_apply_H1IsoOfIsTrivial` (`HMinusTwoNaturality.lean`, via `trivialResHom`). The worker's version
is for a general SES and makes a better Mathlib candidate (Mathlib's `groupCohomology.δ_naturality`
only covers a fixed group), so keeping it is fine. Record it as an upstream candidate and don't
duplicate it again.

**Debt added:** soft +5 (`InvariantMap.Unramified`: 3 × `addVal_units_map_algebraMap_of_isUnramified`,
1 × `invUnramified_galoisUnitsMap`, 1 × `_root_.groupCohomology.map_id_zsmul_apply`), all annotated.
Strict +0. **Removed:** none. **Net delta:** strict 0 → 0, soft 19 → 24 (+5; → 20 once the requested
fixes land). **Frontier:** 25 → 24 (−1, InvariantMap.Unramified 1 → 0).

### 2026-10-31 — task lcft-41-inv-unramified-map, revision + merge of `main` through lcft-55 (worker)

**Scope.** Response to the lcft-41 `request_changes`, plus a merge of local `main` = `c5b6665`
(through lcft-55, census 24) into the branch. Lean: `InvariantMap/Unramified.lean` only. Fixes 1–4
were applied as the review gave them: (1) new `rfl` lemma `LocalField.coe_invUnramified_apply`
right after `invUnramified`, and the five-line `change` in `invUnramified_galoisUnitsMap` replaced
by `rw [coe_invUnramified_apply, coe_invUnramified_apply]`; (2) `set Φ` and the three `change`s in
`addVal_units_map_algebraMap_of_isUnramified` removed, with `hu`/`hπ` stated directly; (3) the dead
`have h0` deleted; (4) the mid-proof `simp` in `H2TrivialIntAddEquiv_map`'s `key` is now the
`simp?` `simp only` list. The `change` in `map_id_zsmul_apply` is kept on purpose (optional, not
requested). The two orphaned annotation keys are deleted. Merge: Lean and `content.tex`
auto-merged; lcft-55 touches only `InvariantMap/Order.lean`. Conflicts were confined to
`dashboard/SUMMARY.md` and this file. Both were re-derived: the baseline was set with
`sorry_census.py --set-baseline` (→ 23), the dashboard regenerated and the mirror re-synced. Both
task logs are kept (lcft-55's entries, then lcft-41's).

**Checks.** `#print axioms`: `invUnramified_galoisUnitsMap`,
`addVal_units_map_algebraMap_of_isUnramified`, `H2TrivialIntAddEquiv_map` and
`coe_invUnramified_apply` all give `[propext, Classical.choice, Quot.sound]`. The module builds
without warnings, and the gate passes on the merged tree.

**Debt added:** none (relative to the first submission). **Removed:** soft −4 (lcft-41's
`addVal_units_map_algebraMap_of_isUnramified` ×3 and `invUnramified_galoisUnitsMap` ×1).
**Net delta vs `main@c5b6665`:** strict 0 → 0, soft 19 → 20 (+1, `map_id_zsmul_apply`, annotated).
**Frontier:** 24 → 23 (−1, InvariantMap.Unramified 1 → 0).

### 2026-10-31 — task lcft-41-inv-unramified-map (re-review of `c97da07`; verdict approve)

**Scope.** Diff `main@c5b6665...c97da07`. Lean: `InvariantMap/Unramified.lean` only (+202: the
proof of `invUnramified_galoisUnitsMap`, the five helpers from the first submission, and the new
`rfl` lemma `LocalField.coe_invUnramified_apply`). Also `content.tex` (`thm:inv-unramified-map`
`\leanok` ×2, helpers in its `\lean{}`), baseline 24 → 23, `SUMMARY.md`, `annotations.json`
(+1 key, the two orphaned lcft-41 keys gone), and the task file.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (654 decls swept, 33 reach `sorryAx`;
anchoring and naming OK; 22 standard-linter notices, down from 23). `generate.py` leaves
`SUMMARY.md` byte-identical. `lake env lean InvariantMap/Unramified.lean` gives no warnings. Scratch
`#print axioms` on `invUnramified_galoisUnitsMap`, `coe_invUnramified_apply`,
`addVal_units_map_algebraMap_of_isUnramified` and `H2TrivialIntAddEquiv_map` all gives
`[propext, Classical.choice, Quot.sound]`.

**Fix list from the previous review.** (1) `coe_invUnramified_apply` was added, and the five-line
`change` became `rw [coe_invUnramified_apply, coe_invUnramified_apply]`: done. (2) `set Φ` and its
three `change`s are gone, with `hu`/`hπ` stated directly: done. (3) The dead `h0` is deleted: done.
(4) `key`'s mid-proof `simp` is now a `simp only` list: done. The `map_id_zsmul_apply` `change`
was optional and stays, annotated `removable:true`.

**Checks.** Statement faithfulness: PASS. The pinned signature is unchanged, and the new lemma is a
definitional unfolding of `def:inv-unramified`. Stack: PASS. Copying / Lubin–Tate: PASS.
Genuineness: PASS. Quality: PASS. Debt ledger: updated (this entry and the mirror sync note).

**Debt added:** none beyond the first submission's annotated `map_id_zsmul_apply`. **Removed vs
first submission:** soft −4. **Net delta vs `main@c5b6665`:** strict 0 → 0, soft 19 → 20 (+1).
**Frontier:** 24 → 23 (−1).

### 2026-10-31 — task lcft-56-unramified-res-zero (review of `076cf73`; verdict approve)

**Scope.** Diff `main@91ddc1e...076cf73` (the stale `origin/main` predates lcft-41; local `main`
contains it, so the real diff is one commit). Lean: `InvariantMap/Basic.lean` only (+12/−2: body of
`LocalField.galoisUnitsMap_unramifiedOfDegree_eq_zero` and `omit [IsGalois K L] in`). Also
`content.tex` (`thm:unramified-res-zero` `\leanok` ×2), baseline 23 → 22, `SUMMARY.md`, task file.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (654 decls swept, 32 reach `sorryAx`;
anchoring and naming OK; 21 standard-linter notices, down from 22, all `declaration uses 'sorry'`).
`generate.py` leaves `SUMMARY.md` byte-identical. Scratch `#print axioms` on the theorem gives
`[propext, Classical.choice, Quot.sound]`, so the `\leanok`s are justified.

**Checks.** Statement faithfulness: PASS. The pinned signature is unchanged: `M/K` unramified with
`[M:K] = [L:K]`, and `N = LM` (scalar towers plus `fieldRange ⊔ fieldRange = ⊤`) is the node's
`N = LKₙ`. The conclusion `map_{M/K→N/L}(y) = 0` holds for every `y ∈ H²(Gal(M/K), Mˣ)`. The
`omit [IsGalois K L]` drops an unused section instance, so the theorem gets more general (the
argument never uses that `L/K` is Galois). There are no callers yet. Stack: PASS (the repo's
`invUnramified`/`galoisUnitsMap`, CFT_clean `cyclicTarget`/`cyclicGen`/`QModZ`). Copying /
Lubin–Tate: PASS. Genuineness: PASS. The proof is the blueprint sketch line by line:
`IsUnramified.sup` (thm:unramified-compositum, sorry-free), injectivity of `invUnramified L N`,
`invUnramified_galoisUnitsMap` (thm:inv-unramified-map, sorry-free), and `n • (k • 1/n) = 0`.
Quality: PASS. It uses `rw` only, with no `erw`, `set_option` or `change`, and the docstring and
blueprint comment are kept.

**Non-blocking (info).** The closing `rw` chain unfolds CFT_clean's `cyclicGen`, `qmod` and
`qmodHom` to reach the raw quotient. The API route is shorter and survives upstream refactors of
those wrappers. **Reviewer-verified** (scratch copy of `Basic.lean`, lakefile options, no new
warnings, axiom-clean):
`have h := addOrderOf_nsmul_eq_zero (cyclicGen (finrank K M))`,
`rw [addOrderOf_cyclicGen finrank_pos.ne'] at h`, `rw [← hk, smul_comm, h, smul_zero]`.
Lesson: rewriting `← addOrderOf_cyclicGen` directly in the goal **fails**, because it rewrites every
`finrank K M`, including the one inside `cyclicGen`. Rewrite the `have` instead. A lemma
`nsmul_eq_zero_of_mem_cyclicTarget` (n • x = 0 for x ∈ (1/n)ℤ/ℤ) already exists, but it is
`private` in `InvariantMap/Unramified.lean`. Making it public, or moving it upstream next to
`cyclicTarget` in CFT_clean, would turn this closer into a one-liner. Not a
scanner category, so not counted.

**Debt added:** none. **Removed:** none. **Net delta vs `main@91ddc1e`:** strict 0 → 0, soft 20 → 20.
**Frontier:** 23 → 22 (−1, InvariantMap.Basic 10 → 9). `annotations.json` is unchanged: lcft-56
adds no marker.

### 2026-10-31 — task lcft-57-unramified-split (review of `b490152`; verdict request_changes)

**Scope.** Diff `main@35360b1...b490152` (one commit). Lean: `InvariantMap/Basic.lean` only
(+202/−2). It proves `LocalField.range_inf_unramifiedOfDegree_eq` and adds four proven helpers
immediately above it: `groupCohomology.map_bijective_of_bijective`,
`groupCohomology.galoisRestrictHom_self_apply`, `groupCohomology.galoisRestrictHom_eq_one_iff`, and
`groupCohomology.injective_galoisUnitsMap_two_and_range_eq_ker` (degree-2 inflation–restriction
for units over an abstract tower `k ⊆ F ⊆ E`). All four are anchored in `thm:unramified-split`'s
`\lean{}`. The diff also touches `content.tex` (`\leanok` ×2), the baseline (22 → 21),
`SUMMARY.md` and the task file.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (663 decls swept, 31 reach `sorryAx`;
anchoring and naming OK; 20 own-module notices, all `declaration uses 'sorry'`; no linter warning
on the new code). `generate.py` leaves `SUMMARY.md` byte-identical. A scratch `#print axioms` on the
theorem, the inf–res helper and `map_bijective_of_bijective` gives `[propext, Classical.choice,
Quot.sound]` for all three, so the `\leanok`s are justified.

**Checks.** Statement faithfulness: PASS. The pinned signature is unchanged. Each helper says what
its name and docstring claim. `galoisUnitsMap k k F E 2` is inflation `H²(F/k) → H²(E/k)`, and
`galoisUnitsMap k F E E 2` is restriction `H²(E/k) → H²(E/F)`. The hypotheses (`Normal k F`, `E/k`
finite Galois) are the minimal ones. Stack: PASS. The proof uses CFT_clean's
`TateCohomology.infResComplexHigher_{mono,exact}`/`inf`/`res`, Mathlib Hilbert 90
(`H1ofAutOnUnitsUnique` through `subgroupEquivAlgEquiv`), and the repo's `invUnramified` and
`natCard_H2_units_dvd`. Copying / Lubin–Tate: PASS. Genuineness: PASS. This is the crux node, and
the proof follows the blueprint sketch: inf ⊆ ker res = inf, then equality by orders. Nothing in it
is assumed.

**Quality: FAIL (small, both fixes reviewer-verified).**
(a) A new soft `change` in `range_inf_unramifiedOfDegree_eq` (item above), with a verified
term replacement.
(b) The leading `classical` in `injective_galoisUnitsMap_two_and_range_eq_ker` is unused. Deleting
it still compiles, with no new warnings and an axiom-clean result.
(c) Recommended, not required: split the `∧`-conjunction lemma into `injective_…` and
`range_…_eq_ker`, the split form `thm:inf-res-two` already uses
(`TateCohomology.injective_tateInflation_two` / `range_tateInflation_two_eq_ker_res`).

**Lessons (Part II candidates).**
- `simpa only […] using hc` does **not** replace `simp only […] at hc; exact hc` in
  `map_bijective_of_bijective`. simp also rewrites the `e'.toLinearMap ∘ₗ …` goal into a shape that
  no longer matches `hc`.
- `hex.moduleCat_range_eq_ker` does **not** close `range inf = ker res` directly, because
  `infResComplexHigher`'s `f`/`g` are not syntactically `inf`/`res`. The worker's membership-level
  `Subtype.ext_iff` bridge is needed.
- To compare `Nat.card` of `toAddSubgroup` against `Nat.card` of a submodule, use
  `trans_le`/`trans_eq` terms instead of `change` + `rw`. Same pattern as `FiniteField.tateTrivial_units`.

**Debt added:** soft +1 (`InvariantMap.Basic::change::range_inf_unramifiedOfDegree_eq`,
annotated `removable:true`). **Removed:** none. **Net delta vs `main@35360b1`:** strict 0 → 0,
soft 20 → 21. **Frontier:** 22 → 21 (−1, InvariantMap.Basic 9 → 8).

### 2026-10-31 — task lcft-57-unramified-split (worker revision `b748467`, worker-drafted note)

Applied all three review fixes in `InvariantMap/Basic.lean`. (a) The soft `change` in
`range_inf_unramifiedOfDegree_eq` is replaced by the reviewer-verified term
`((hcardL.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)).trans_eq hcardM.symm)`, and the
annotation key `InvariantMap.Basic::change::range_inf_unramifiedOfDegree_eq` is deleted. (b) The
unused `classical` is gone. (c) The `∧`-lemma is split into
`groupCohomology.injective_galoisUnitsMap_two` / `groupCohomology.range_galoisUnitsMap_two_eq_ker`
over a private core; `thm:unramified-split`'s `\lean{}` list is updated. `#print axioms` on the
theorem and both new lemmas: `[propext, Classical.choice, Quot.sound]`.

**Debt added:** none. **Removed:** soft −1. **Net delta vs `main@35360b1`:** strict 0 → 0,
soft 20 → 20. **Frontier:** 22 → 21.

### 2026-10-31 — task lcft-57-unramified-split (re-review of `b748467`; verdict approve)

**Scope.** Diff `main@35360b1...b748467` (worker `b490152`, reviewer ledger `868f511`, worker
revision `b748467`). Lean: `InvariantMap/Basic.lean` only. The revision applies all three requested
fixes: (a) soft `change` in `range_inf_unramifiedOfDegree_eq` replaced by the verified
`trans_le`/`trans_eq` term, annotation key deleted (net `annotations.json` diff vs `main`: none);
(b) unused `classical` dropped; (c) the ∧-lemma split into `groupCohomology.injective_galoisUnitsMap_two`
and `groupCohomology.range_galoisUnitsMap_two_eq_ker` over a `private` core
`LocalField.injective_galoisUnitsMap_two_and_range_eq_ker`; `thm:unramified-split`'s `\lean{}`
list updated accordingly.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (665 decls swept — +2 for the split
halves — 31 reach `sorryAx`; anchoring and naming OK; own-module notices all `declaration uses
'sorry'`). `generate.py` leaves `SUMMARY.md` byte-identical; tree clean.

**Checks.** Statement faithfulness PASS (pinned signature unchanged; the two split halves say
exactly injectivity of `infl : H²(F/k) → H²(E/k)` and `range infl = ker res_{E/F}`, the content of
`thm:inf-res-two` specialised to units with Hilbert 90). Stack PASS. Copying/Lubin–Tate PASS.
Genuineness PASS (unchanged proof body; axiom sweep clean). Quality PASS.

**Process note.** The worker appended its own log entry and the retired-item bullet to this file
(worker.md: the reviewer maintains `TechDebt.md`). The content was checked and is accurate, so it
is kept (retitled above); workers should leave ledger edits to the reviewer and record changes in
the task file's `notes:` instead.

**Field notes added:** Part II "Inflation–restriction for Galois units" (lessons from this task).

**Debt added:** none. **Removed:** soft −1 (`InvariantMap.Basic::change::range_inf_unramifiedOfDegree_eq`,
introduced in `b490152`). **Net delta vs `main@35360b1`:** strict 0 → 0, soft 20 → 20.
**Frontier:** 22 → 21 (−1, InvariantMap.Basic 9 → 8).

### 2026-10-31 — task lcft-58-inv (review of `3c4bcce`; verdict request_changes)

**Scope.** Diff `main@190114f...3c4bcce` (one commit). Lean: `InvariantMap/Basic.lean` only
(+364/−4). It fills the three node-4 `inv` sorries:
- `LocalField.inv` is now data built from the blueprint composite
  `inv_{Kₙ/K} ∘ infl_{Kₙ→N}⁻¹ ∘ infl_{L→N}`. The composite is `invOfRangeEq`, built from
  `LinearEquiv.ofInjective` of the two injective inflations plus `LinearEquiv.ofEq` of the range
  equality. It is evaluated at `Kₙ ⊆ N = LKₙ ⊆ AlgebraicClosure L` (`unramifiedCompositum`).
- `inv_eq_invUnramified_of_inf_eq` and `inv_eq_invUnramified` are proved.
- New anchored helpers: `ValuativeExtension.trans`/`refl`, three `IntermediateField.*_sup_fieldRange`
  lemmas, the four `*_unramifiedOfDegree_of_isAlgClosed` lemmas, `coe_invOfRangeEq_apply`,
  `range_galoisUnitsMap_unramifiedCompositum` and `invUnramified_eq_of_galoisUnitsMap_eq`.
- Blueprint: `def:inv` and `thm:inv-characterization` get `\leanok` and extended `\lean{}`/`\uses{}`
  (every added label exists).

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. The sweep covers 713 decls, 25 of which
reach `sorryAx`. Anchoring and naming are OK. The 17 own-module notices are all `declaration uses
'sorry'`, with no linter warning on the new code. `generate.py` leaves `SUMMARY.md` byte-identical.
A scratch `#print axioms` on `inv`, both characterisation theorems, `invUnramified_eq_of_galoisUnitsMap_eq`,
`coe_invOfRangeEq_apply` and `range_galoisUnitsMap_unramifiedCompositum` gives
`[propext, Classical.choice, Quot.sound]` for each.

**Checks.**
- Statement faithfulness: PASS. All three pinned signatures are byte-unchanged.
- Data honesty: PASS. `inv` is the blueprint composite, not an arbitrary iso: the only choices are
  the algebraic closure and the `valuativeRelOfFinite` structure on `Kₙ`. The proved
  `inv_eq_invUnramified_of_inf_eq` pins it against every unramified splitting datum.
- Stack: PASS (`galoisUnitsMap`, `cyclicTarget`, `invUnramified`, `range_inf_unramifiedOfDegree_eq`).
- Copying / Lubin–Tate: PASS.
- Genuineness: PASS. The independence proof follows the blueprint. It inflates to a common finite
  Galois `E ⊇ N, LKₙ`, then compares the two unramified classes in their compositum `M₁M₂`
  (unramified by `IsUnramified.sup` and the tower formula for `e`), using injectivity of
  inflation and `invUnramified_galoisUnitsMap` with `L = K`. Nothing is assumed.

**Quality: FAIL** (small fixes; every one compiled by the reviewer on a scratch copy with no new
warnings).
(a) `ValuativeExtension.trans` asks for `[Field A] [Field B] [Field C]`, but it holds for
    `[CommSemiring A] [CommSemiring B] [Semiring C]`. `ValuativeExtension.refl` should be an
    `instance` over `[CommSemiring A]`, which makes the `have : ValuativeExtension K K := …` line in
    `invUnramified_eq_of_galoisUnitsMap_eq` unnecessary. These are `_root_` lemmas in a Mathlib
    namespace, so they must carry Mathlib generality.
(b) `coe_invOfRangeEq_apply`: the intermediate `have this … ; rw [this]; rfl` collapses to
    `rw [← hy]; rfl`.
(c) `inv_eq_invUnramified_of_inf_eq`: the `((coe_invOfRangeEq_apply … :) : (inv K L x : QModZ) = _).trans ?_`
    ascription is unnecessary; `refine (coe_invOfRangeEq_apply …).trans ?_` elaborates.
(d) `IntermediateField.isGalois_sup_fieldRange` and `unramifiedCompositum.isGalois` close with
    `exact {}`. `infer_instance` (verified on the former) says what is happening.
- Not requested: the `let := valuativeRelOfFinite …` right after `obtain rfl := …` in
  `isUnramified_unramifiedOfDegree_of_isAlgClosed` **is load-bearing**. After `subst`, the term is no
  longer a local instance, and deleting the line fails with `synthInstanceFailed` (measured). The
  same pattern is in `MaximalUnramified`.

**Lessons (Part II candidates).**
- To build `inv` from a range equality, use `LinearEquiv.ofInjective`, then `LinearEquiv.ofEq`, then
  `(ofInjective …).symm`. That gives the honest "infl⁻¹" without choice, and its spec lemma follows
  from `LinearEquiv.symm_apply_eq` plus `Subtype.ext`.
- `AlgebraicClosure L` is not an `IsSepClosure K` in characteristic `p`. Lemmas about `Kₙ ⊆ Ω`
  should assume only `[IsSepClosed Ω]`, so that an algebraic closure can be used directly (see the
  unscanned-duplication item above).
- A common finite Galois overfield of two finite Galois `N, N'` is built as
  `f.fieldRange ⊔ g.fieldRange` inside `AlgebraicClosure N`, with `g` from
  `IsAlgClosed.lift` over `L`. The scalar towers are then all `IsScalarTower.of_algebraMap_eq`.

**Debt added:** strict 0, soft 0 (scanned). Unscanned: the four duplicated `_of_isAlgClosed`
lemmas, recorded above with their retirement path. **Removed:** none. **Net delta vs
`main@190114f`:** strict 0 → 0, soft 20 → 20. **Frontier:** 21 → 18 (−3, InvariantMap.Basic 8 → 5).
`annotations.json`: unchanged (no new scanned marker).

### 2026-10-31 — task lcft-58-inv (re-review of `02dbb72`; verdict approve)

**Scope.** Revision commit `02dbb72` (`InvariantMap/Basic.lean`, +9/−14) on top of `3c4bcce`
and the reviewer's ledger commit `550626d`. It applies all four quality fixes from the first review:
(a) `ValuativeExtension.trans` is now stated over `[CommSemiring A] [CommSemiring B] [Semiring C]`,
and `ValuativeExtension.refl` is an `instance` over `[CommSemiring A]`. The local
`have : ValuativeExtension K K := …` in `invUnramified_eq_of_galoisUnitsMap_eq` is gone, and
instance search now finds it. (b) `coe_invOfRangeEq_apply` closes with `rw [← hy]; rfl`. (c) The
type ascription on `coe_invOfRangeEq_apply … |>.trans` in `inv_eq_invUnramified_of_inf_eq` is
dropped. (d) `exact {}` is replaced by `infer_instance` in `IntermediateField.isGalois_sup_fieldRange`
and `unramifiedCompositum.isGalois`. Nothing else changed. The three pinned signatures and the
blueprint text are the same as at the first review.

**Gate.** Re-run by the reviewer on `02dbb72`: `LOCAL-CFT GATE PASS`. The sweep covers 713 decls,
25 of which reach `sorryAx`. Anchoring and naming are OK, and the 17 own-module notices are all
`declaration uses 'sorry'`. `generate.py` leaves `SUMMARY.md` byte-identical, and the worktree is
clean after regeneration. Mathlib has no `ValuativeExtension A A` instance or `trans` lemma (the
only `ValuativeExtension` instance there is `Completion.valuativeExtension`), so the new global
instance does not duplicate one. It is a `Prop` class, so it cannot cause a data diamond.

**Checks.** Statement faithfulness, data honesty, stack, copying and genuineness: PASS, as in the
first review (no statement changed). Quality: PASS (all of (a)–(d) applied).

**Lesson (Part II candidate).** A reflexivity fact about a `Prop`-valued class (here
`ValuativeExtension A A`) should be a global `instance`, not a theorem. Otherwise every caller
needs a local `have`.

**Debt added:** none. **Removed:** none (scanned). The unscanned duplicated-content item (the four
`*_unramifiedOfDegree_of_isAlgClosed` lemmas) stays open with its retirement path (relax the
`MaximalUnramified` originals to `[IsSepClosed Ω]`). **Net delta vs `main@190114f`:** strict 0 → 0,
soft 20 → 20. **Frontier:** 21 → 18 (−3, InvariantMap.Basic 8 → 5). `annotations.json`: unchanged.

### 2026-10-31 — task lcft-59-class-module (review of `7470aea`; verdict approve)

**Scope.** One worker commit `7470aea` on `main@364c35a`: `InvariantMap/Basic.lean` (+41/−6),
`\leanok` on `thm:h2-cyclic-order`, `thm:units-isClassModule` (statement + proof) and
`def:fundamental-class`, `SUMMARY.md`, baseline 18 → 14, and the task file. It fills the four node-4
class-module sorries. No pinned signature changed; `fundamentalClass` was already defined in lcft-58.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. The sweep covers 715 decls, 20 of which
reach `sorryAx`. Anchoring and naming are OK. A separate `#print axioms` on the four decls and
`fundamentalClass` gives `[propext, Classical.choice, Quot.sound]` for each.

**Checks.**
- Faithfulness: PASS. `TateCohomology.IsClassModule` unfolds to "for all `H`, `IsZero Ĥ¹(res H)`
  and `Ĥ²(res H) ≃+ ZMod |H|`", and `IsFundamentalClass γ` is `zmultiples γ = ⊤`. These match
  `def:class-module` and `thm:units-isClassModule`. The card and cyclicity statements match
  `thm:h2-cyclic-order`.
- Stack: PASS. Both statements go through `inv K L : H² ≃+ cyclicTarget [L:K]` (CFT_clean's
  `cyclicTarget`/`cyclicGen`) and `TateCohomology.tateCohomologyIsoGroupCohomology`.
- Copying: PASS. Nothing is lifted from elsewhere and nothing uses Lubin–Tate.
- Genuineness: PASS. Card and cyclicity come by transport through `inv`.
  - `isClassModule_units` follows the blueprint route. It builds the fixed field `F = L^H` with
    the extended local-field structure (`valuativeRelOfFinite`, `isNonarchimedeanLocalField_of_finite`).
    `groupCohomology.mapIso` along `IntermediateField.subgroupEquivAlgEquiv H` (identity on
    coefficients; compatibility by `rfl`) gives `H•(H, Lˣ) ≅ H•(Gal(L/F), Lˣ)`. Then come Mathlib
    Hilbert 90 (`Subsingleton H1`) and the corollary over `F`, with `finrank_fixedField_eq_card`.
  - `isFundamentalClass_fundamentalClass` reads `i y = k • u` off `inv(i y) ∈ zmultiples (cyclicGen n)`.
- Quality: PASS. The proofs are short and use `rw` and terms. There is no `change`, `erw`, `set_option`
  or mid-proof `simp`, and the docstrings are already present.

**Lesson (Part II candidate).** To identify `H•(H, M)` for `H ≤ Gal(L/K)` with
`H•(Gal(L/L^H), M)`, use `groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv H)
(LinearEquiv.refl ℤ _) (fun _ => rfl)`. It needs no new lemma and puts no debt marker on the
`Rep.res` / `Rep.ofAlgebraAutOnUnits` carrier.

**Debt added:** none. **Removed:** none (scanned). **Net delta vs `main@364c35a`:** strict 0 → 0,
soft 20 → 20. **Frontier:** 18 → 14 (−4, InvariantMap.Basic 5 → 1). `annotations.json`: unchanged.

### 2026-10-31 — task lcft-71-inv-res (review of `9573a7a`; verdict approve)

**Scope.** Diff `main@364c35a...9573a7a` (one commit). Lean: `Compatibility.lean` only (+85/−2).
- `LocalField.inv_res` (pinned; signature byte-unchanged) is proved. It splits `x` by `Kₙ` inside
  `N = LKₙ` (`range_galoisUnitsMap_unramifiedCompositum`) and applies the new helper.
- New helper `LocalField.inv_res_of_inf_eq`, anchored in `thm:inv-res`'s `\lean{}`. Given a
  splitting datum `infl_{L→N} x = infl_{M→N} y` with `M / K` unramified, it builds the compositum
  `C = K'M ⊆ N`. `C / K'` is unramified by `IsUnramified.sup`. Two passes of `galoisUnitsMap_comp`
  give `infl_{L→N}(res x) = infl_{C→N}(map y)` over `K'`. The proof concludes with
  `inv_eq_invUnramified_of_inf_eq` (over `K'`, then over `K`) and `invUnramified_galoisUnitsMap`.
  This is exactly the blueprint sketch, with `N`, `M` general instead of `LKₙ`, `Kₙ`.
- Blueprint: `thm:inv-res` gets `\leanok` (statement and proof), and its `\lean{}` list gains the
  helper. `\uses{}` is unchanged and already covers every node used.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. Census 17 ≤ baseline 17. Anchoring and
naming are OK. The own-module notices are all `declaration uses 'sorry'`, and there is no linter
warning on the new code. `generate.py` leaves `SUMMARY.md` byte-identical. A scratch
`#print axioms` on `inv_res`, `inv_res_of_inf_eq`, `inv_eq_invUnramified_of_inf_eq` and
`invUnramified_galoisUnitsMap` gives `[propext, Classical.choice, Quot.sound]` for each.

**Checks.** Statement faithfulness: PASS (`inv_res` is unchanged; `galoisUnitsMap K K' L L` is
`res`; the helper's hypotheses are exactly the characterisation's splitting datum). Stack: PASS.
Copying / Lubin–Tate: PASS. Genuineness: PASS (no sorried or over-strong dependency, and the
unramified input `invUnramified_galoisUnitsMap` is the proved node-5 lemma). Quality: PASS. The
proof has no `erw`, no `set_option` and no mid-proof `simp`, and every scalar tower is
`IsScalarTower.of_algebraMap_eq`. The duplicated boilerplate is recorded as an unscanned item in the
dashboard-mirror section, with a reviewer-verified one-liner for the `Kₙ`-splitting `obtain`.

**Lesson (Part II candidate).** To pull an element out of a range equality
`range f = range g` at `g x`, use `(h.ge ⟨x, rfl⟩ : ∃ y, f y = g x)`, i.e.
`obtain ⟨y, hy⟩ := h.ge ⟨x, rfl⟩`. Don't restate the membership with a type ascription and
`rw [h]`.

**Debt added:** strict 0, soft 0 (scanned). Unscanned: the duplicated `Kₙ`-splitting and
compositum blocks (see above). **Removed:** none. **Net delta vs `main@364c35a`:** strict 0 → 0,
soft 20 → 20. **Frontier:** 18 → 17 (−1, Compatibility 4 → 3). `annotations.json`: unchanged (no
new scanned marker).

### 2026-10-31 — task lcft-71-inv-res (re-review after merging `main`; head `ed1bd6e`; verdict approve)

**Scope.** The branch merged `main@475bf7a` (lcft-59) in `ed1bd6e`. The diff `main@475bf7a...ed1bd6e`
is exactly the lcft-71 contribution reviewed above: `Compatibility.lean` (+85/−2), `\leanok` on
`thm:inv-res`, `SUMMARY.md`, baseline 14 → 13, the task file and this ledger. The merge resolved
only the generated/ratchet files (`SUMMARY.md`, `.sorry-baseline`, the mirror table). No Lean or
blueprint hunk of lcft-59 was touched.

**Gate.** Re-run by the reviewer on `ed1bd6e`: `LOCAL-CFT GATE PASS`. Census 13 ≤ baseline 13. The
sweep covers 716 decls, 19 of which reach `sorryAx`. Anchoring and naming are OK. `generate.py`
leaves `SUMMARY.md` byte-identical. A scratch `#print axioms` on the merged tree gives
`[propext, Classical.choice, Quot.sound]` for `inv_res`, `inv_res_of_inf_eq` and (from lcft-59)
`isClassModule_units`.

**Checks.** Every check is unchanged from the review above and passes: faithfulness, stack, copying,
genuineness and quality. `inv_res`'s pinned signature is byte-identical to the scaffold. The
mirror table was already synced to the merged state, and the re-check confirms it.

**Debt added:** none. **Removed:** none. **Net delta vs `main@475bf7a`:** strict 0 → 0, soft
20 → 20. **Frontier:** 14 → 13 (−1, Compatibility 4 → 3). The unscanned duplicated-boilerplate item
(the `Kₙ`-splitting `obtain` and the compositum block) is still open and is carried to lcft-70
(`inv_inf`). `annotations.json`: unchanged.

### 2026-10-31 — task lcft-70-inv-inf (review of `970d813`; verdict approve)

**Scope.** Diff `main@364c35a...970d813` (one commit). Lean: `Compatibility.lean` only (+63/−2):
the body of `LocalField.inv_inf` (thm:inv-inf). Signature byte-unchanged. Blueprint: `\leanok` on
the statement and the proof of `thm:inv-inf`, proof prose rewritten to the route actually used.
Also `dashboard/SUMMARY.md`, `scripts/.sorry-baseline` (18 → 17) and the task file.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (713 decls swept, 24 reach `sorryAx`;
anchoring and naming OK). Rebuilding `Compatibility` shows only the three remaining
`declaration uses 'sorry'` notices: no linter warning on the new proof. Scratch
`#print axioms LocalField.inv_inf` = `[propext, Classical.choice, Quot.sound]`. `generate.py` leaves
`SUMMARY.md` byte-identical.

**Checks.**
- Statement faithfulness: PASS. Unchanged from the scaffold, and it matches the node: `K ⊆ L ⊆ L'`,
  both Galois over `K`, `inv_{L'/K}(infl x) = inv_{L/K}(x)` in `ℚ/ℤ` (the `incl` of the node is the
  `QModZ` coercion).
- Stack: PASS (`galoisUnitsMap`, `inv`, `invUnramified`, `unramifiedCompositum`).
- Copying / Lubin–Tate: PASS.
- Genuineness: PASS. Take `y₀` with `infl_{Kₙ→LKₙ} y₀ = infl_{L→LKₙ} x`
  (`range_galoisUnitsMap_unramifiedCompositum`), so `inv_{L/K} x = inv_{Kₙ/K} y₀` by the
  characterisation. Embed `LKₙ` over `L` into `AlgebraicClosure L'`, form `E = L' ⊔ LKₙ`, and get
  `infl_{L'→E}(infl x) = infl_{Kₙ→E} y₀` by `galoisUnitsMap_comp` three times. Then apply the
  characterisation over `L'` with `N := E`. Every used lemma is proved and axiom-clean.
- Quality: PASS with one recorded item. The proof uses only `rw`/`exact`/`refine`: no `simp`, `erw`,
  `change`, or `set_option`. It has step comments and lines are within 100 columns. The ~40-line
  overfield-wiring block is a near-verbatim copy of the one in
  `inv_eq_invUnramified_of_inf_eq`. Removing it means editing lcft-58's proved decl in another module,
  so it is recorded as unscanned debt (see the dashboard mirror) with a concrete extraction plan and
  not sent back. Info only: `thm:inv-inf`'s `\uses{}` could also list `def:inv`, because the proof
  calls `range_galoisUnitsMap_unramifiedCompositum` directly. It is already reachable transitively
  through `thm:inv-characterization`.

**Lesson (Part II candidate).** To prove a compatibility of `inv` under a change of top field, do
not compare two `invOfRangeEq` composites directly. Instead, reduce `inv_{L/K}` to one unramified
class `y₀` (step 1 of the characterisation), then push both sides into one common overfield and
apply `inv_eq_invUnramified_of_inf_eq` with `N := E`. Only the two-sided inflation identity has to
be proved there.

**Debt added:** strict 0, soft 0 (scanned). Unscanned: one duplicated proof block (recorded above,
with a retirement path). **Removed:** none. **Net delta vs `main@364c35a`:** strict 0 → 0, soft
20 → 20. **Frontier:** 18 → 17 (−1, Compatibility 4 → 3). `annotations.json`: unchanged (no new
scanned marker).

### 2026-10-31 — task lcft-70-inv-inf (re-review of merge head `5cd1219`; verdict approve)

**Scope.** The branch was re-reviewed after `5cd1219` merged `main@475bf7a` (lcft-59) into the
approved `970d813`. Diff `origin/main...5cd1219`: the same `inv_inf` body in `Compatibility.lean`, `\leanok` on
`thm:inv-inf` (statement and proof), the regenerated `SUMMARY.md`, baseline 14 → 13, the task file
and this ledger. The merge resolved only the `TechDebt.md` mirror, the baseline and `SUMMARY.md`.
`InvariantMap/Basic.lean` is byte-identical to `main` and no Lean conflict arose.

**Gate.** Re-run on the merged tree: `LOCAL-CFT GATE PASS`. The sweep covers 715 decls, 19 of
which reach `sorryAx`. Census 13 ≤ baseline 13, anchoring and naming are OK, and there are 12 own-module
linter notices, all `declaration uses 'sorry'`. Scratch `#print axioms LocalField.inv_inf` on the merged tree =
`[propext, Classical.choice, Quot.sound]`. The two lemmas it uses, `range_galoisUnitsMap_unramifiedCompositum` and
`inv_eq_invUnramified_of_inf_eq`, are lcft-58's proved decls and are unchanged by lcft-59.

**Checks.** These are unchanged from the `970d813` review. Faithfulness, stack, copying and
genuineness PASS. Quality PASS, with the unscanned duplicated-overfield block still open (see the
dashboard-mirror section). One info-level nit: `unramifiedOfDegree K (AlgebraicClosure L) (finrank K L)` is spelled out
about a dozen times in `inv_inf`, as it is in `inv_eq_invUnramified_of_inf_eq`. The helper
extraction recorded above should bind it once, as the helper's `Kₙ` parameter.

**Debt added:** none (scanned or unscanned) beyond the `970d813` entry. **Removed:** none.
**Net delta vs `main@475bf7a`:** strict 0 → 0, soft 20 → 20. **Frontier:** 14 → 13 (−1,
Compatibility 4 → 3). `annotations.json`: unchanged.

### 2026-10-31 — task lcft-70-inv-inf (worker merge of `main` through lcft-71)

**Scope.** Merged `main` (lcft-71 `inv_res`, census 13) into the approved lcft-70 branch. The only
textual conflict was `TechDebt.md` (mirror header, the two unscanned-duplication items, and the
ledger), resolved by keeping both sides. `Compatibility.lean` auto-merged. In `inv_inf`, the 6-line
`Kₙ`-splitting `obtain` is replaced by the reviewer-verified one-liner
`obtain ⟨y₀, hy₀⟩ := (range_galoisUnitsMap_unramifiedCompositum K L).ge ⟨x, rfl⟩`, as the lcft-71
boilerplate item asks. Baseline 13 → 12, dashboard regenerated (Compatibility 3 → 2).

**Debt added:** none. **Net delta vs `main`:** strict 0 → 0, soft 20 → 20. **Frontier:** 13 → 12.

### 2026-10-31 — task lcft-70-inv-inf (re-review of merge head `dc5a489`; verdict approve)

**Scope.** `origin/main` in this worktree is stale (`475bf7a`), so the review diff is
`main@367de62...dc5a489` (local `main` already carries lcft-71). Lean: `Compatibility.lean` only:
the approved `inv_inf` body, plus one change since the `5cd1219` approval. The 6-line `Kₙ`-splitting
`obtain` became the reviewer-verified one-liner
`obtain ⟨y₀, hy₀⟩ := (range_galoisUnitsMap_unramifiedCompositum K L).ge ⟨x, rfl⟩`. The `inv_inf`
signature is byte-unchanged. The lcft-71 decls (`inv_res_of_inf_eq`, `inv_res`) auto-merged and are
byte-identical to `main`. Blueprint: only `thm:inv-inf` (`\leanok` on statement and proof, plus the
proof prose). Baseline 13 → 12, `SUMMARY.md` regenerated, task file `complete`. During the merge the
worker edited this ledger and put its entry after Part IV. The reviewer moved it into Part III,
just above this entry.

**Gate.** Steps (1)–(2c), (4) and (5) were re-run by the reviewer: build green, census 12 ≤
baseline 12, dashboard fresh and in agreement, aggregator OK, anchoring OK, naming OK. Own-module
notices: 11 `declaration uses 'sorry'` (InvariantMap.Basic 1, Compatibility 2, Reciprocity 8), and
nothing else. The host was loaded, so the one-shot gate ran past the reviewer's 600 s tool window
at step (3). The axiom sweep was then run on its own (`lake env lean --run scripts/axiom_sweep.lean`):
`AXIOM SWEEP PASS — 716 project decls scanned, 18 use sorryAx`. Every gate step passes. A scratch
`#print axioms LocalField.inv_inf` on the merged tree gives `[propext, Classical.choice, Quot.sound]`.

**Checks.** Faithfulness, stack, copying and genuineness PASS, unchanged from the `970d813` review.
Quality PASS. The one-liner retires one site of the `Kₙ`-splitting duplication. The duplicated
overfield-wiring block is still open, with its extraction plan recorded in the dashboard-mirror
section.

**Debt added:** none. **Removed:** one unscanned duplication site (the `inv_inf` copy of the
`Kₙ`-splitting `obtain`). **Net delta vs `main@367de62`:** strict 0 → 0, soft 20 → 20.
**Frontier:** 13 → 12 (−1, Compatibility 3 → 2). `annotations.json`: unchanged.

### 2026-10-31 — task lcft-91-finite-local-reciprocity (review of `3f5934d`; verdict request_changes)

**Scope.** One worker commit `3f5934d` on `main@475bf7a`: `Reciprocity.lean` (+103/−2), plus
`content.tex` (`thm:finite-local-reciprocity` `\leanok` ×2, a new proof environment, two helpers in
its `\lean{}`), `SUMMARY.md`, baseline 14 → 12, and the task file. It fills both sorries of
`LocalField.normResidueMulEquiv` (norms lie in the kernel; bijectivity). It adds two sorry-free
helpers just above it: `LocalField.ofAlgebraAutOnUnits_norm_apply` (the `Gal(L/K)`-module norm on
`Lˣ` is `N_{L/K}` for any `Fintype` instance; a wrapper of Mathlib's
`groupCohomology.norm_ofAlgebraAutOnUnits_eq`) and `LocalField.finiteRec_H0Iso_inv_eq_zero_iff`
(`x ∈ Kˣ` is in `ker finiteRec` iff `x ∈ N_{L/K}(Lˣ)`).

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. The sweep covers 722 decls, 19 of which
reach `sorryAx`. Anchoring and naming are OK, and there are 12 own-module notices, all
`declaration uses 'sorry'`. `generate.py` leaves `SUMMARY.md` byte-identical. A scratch
`#print axioms` on all three decls gives `[propext, Classical.choice, Quot.sound]`.

**Checks.**
- Faithfulness: PASS. The pinned signature `Kˣ ⧸ N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ` is byte-unchanged.
  The map is still the explicit `finiteRec ∘ H0Iso.inv ∘ ι` lift, with no choice beyond the
  existing cocycle representative `hc.choose`. The helpers state what their docstrings say.
- Stack: PASS. The proof uses CFT_clean's `finiteRec`, `finiteRec_ker`, `finiteRec_surjective`,
  `normSubmodule` and `TateCohomology.{tateH0Norm_eq_H0Iso_comp, normCoinvariantsToInvariants_coinvariantsMk}`,
  plus Mathlib's `norm_ofAlgebraAutOnUnits_eq` and `IsGalois.mem_range_algebraMap_iff_fixed`.
- Copying / Lubin–Tate: PASS.
- Genuineness: PASS. The kernel is `finiteRec_ker` read through the coinvariants surjection, and
  surjectivity is `finiteRec_surjective` plus `(Lˣ)^G = Kˣ`. Nothing is assumed.
- Quality: FAIL (small).
  (a) There is a new soft `change` (open item in the mirror above). It is reviewer-verified
  removable.
  (b) Namespacing. Both helpers `omit` every local-field instance: they are facts about any finite
  Galois `L/K` (and CFT_clean's `finiteRec`), so the `LocalField.` prefix is wrong. Move them to a
  Mathlib-appropriate namespace (for example `groupCohomology.ofAlgebraAutOnUnits_norm_apply`,
  next to Mathlib's `norm_ofAlgebraAutOnUnits_eq`, and `ClassFieldTheory.…` for the `finiteRec`
  one), as lcft-57/58 did with their `groupCohomology.*`/`IntermediateField.*` helpers, and update
  the `\lean{}` list.
  (c) Optional: replace `obtain ⟨w, hw⟩ : ∃ w, w = … := ⟨_, rfl⟩` with `set`/`generalize`.

**Lessons (Part II candidates).**
- A `let`-bound homomorphism (here `rec_L`) blocks `rw` on its applications. Do not `change`, and
  do not `rw [AddMonoidHom.comp_apply]`: the latter times out at whnf (measured). State the `have`
  directly in the unfolded form and let the closing `exact` absorb the `let`. A `_` for an argument
  that `rec_L`'s body fixed (`hC`) does not elaborate in a `have` type, so name it.
- To read `ker finiteRec` on `Kˣ`, use `finiteRec_ker` + `normSubmodule`, then lift `z : H₀` to a
  coinvariant class through `(Rep.coinvariantsMk ℤ _).app` (an epi), and use
  `tateH0Norm_eq_H0Iso_comp` to turn the Tate norm into `normCoinvariantsToInvariants`.
- Mathlib's `norm_ofAlgebraAutOnUnits_eq` is stated for `AlgEquiv.fintype`. To use it under an
  arbitrary `Fintype Gal(L/K)` instance, do `cases Subsingleton.elim ‹Fintype _› (AlgEquiv.fintype K L)`.

**Debt added:** soft +1 (`Reciprocity::change::normResidueMulEquiv`, annotated `removable:true`).
**Removed:** none. **Net delta vs `main@475bf7a`:** strict 0 → 0, soft 20 → 21.
**Frontier:** 14 → 12 (−2, Reciprocity 9 → 7). `annotations.json`: +1 key.

### 2026-10-31 — task lcft-91-finite-local-reciprocity (re-review of `c8c57f9`; verdict approve)

**Scope.** Revision commit `c8c57f9` (`Reciprocity.lean` +29/−12, `content.tex` `\lean{}` list,
`SUMMARY.md`, `annotations.json` −1 key, task notes) on top of `3f5934d` and the reviewer's ledger
commit `22fec8b`. It applies all three quality fixes from the first review:
(a) the soft `change` in the surjectivity half of `normResidueMulEquiv` is gone (`hrec` is stated
in the unfolded form, and the rewrite is now `rw [hι, ← hw, ModuleCat.inv_hom_apply]` because
`generalize` orients `hw` the other way);
(b) the helpers left `LocalField` and no longer need `omit`. They are now
`groupCohomology.ofAlgebraAutOnUnits_norm_apply` (next to Mathlib's `norm_ofAlgebraAutOnUnits_eq`)
and `ClassFieldTheory.finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff`. The `namespace
LocalField` block is closed and reopened around them, and the `\lean{}` list and call sites are
updated;
(c) `obtain ⟨w, hw⟩ : ∃ w, w = … := ⟨_, rfl⟩` is replaced by `generalize hw : … = w`.
The pinned signature of `normResidueMulEquiv` is byte-unchanged, and so is its explicit
`finiteRec ∘ H0Iso.inv ∘ ι` map.

**Gate.** Re-run by the reviewer on `c8c57f9`: `LOCAL-CFT GATE PASS`. The sweep covers 722 decls, 19 of which reach `sorryAx`, anchoring and naming are OK, and there are 12 own-module notices. `generate.py` leaves
`SUMMARY.md` byte-identical, and the worktree is clean after regeneration.

**Checks.** Faithfulness, stack, copying and genuineness: PASS, as in the first review. No statement
changed beyond the two helper renames, and the helper types are unchanged. Quality: PASS. Two
info-level nits do not block:
- the blueprint proof text still cites the helper by its old short name
  `finiteRec\_H0Iso\_inv\_eq\_zero\_iff`. The `\lean{}` list is correct; this is prose only;
- the `ClassFieldTheory` helper takes `K` explicit (from the section `variable`) although it is
  determined by `c`.
Either can be folded into a later touch of the file.

**Lesson (Part II candidate).** `generalize hw : e = w` replaces the
`obtain ⟨w, hw⟩ : ∃ w, w = e := ⟨_, rfl⟩` idiom. It gives `hw : e = w`, so the later rewrite is
`rw [← hw]` (it was `rw [hw]`).

**Debt added:** none. **Removed:** soft −1 (`Reciprocity::change::normResidueMulEquiv`, added in
`3f5934d` and retired in `c8c57f9`). **Net delta vs `main@475bf7a`:** strict 0 → 0, soft 20 → 20.
**Frontier:** 14 → 12 (−2, Reciprocity 9 → 7). `annotations.json`: net 0 keys vs `main`.

### 2026-10-31 — task lcft-91-finite-local-reciprocity (worker merge of `main` through lcft-70)

**Scope.** Merged `main` (lcft-71 `inv_res`, lcft-70 `inv_inf`; census 12) into the approved lcft-91
branch. Textual conflicts only in `TechDebt.md` (mirror header and ledger; both ledger sides kept,
`main`'s entries first) and the generated `dashboard/SUMMARY.md`. No Lean or blueprint conflict:
`Reciprocity.lean` and `Compatibility.lean` are touched by disjoint branches. Baseline 12 → 10,
dashboard regenerated (Reciprocity 7 · Compatibility 2 · InvariantMap.Basic 1).

**Debt added:** none. **Net delta vs `main`:** strict 0 → 0, soft 20 → 20. **Frontier:** 12 → 10.

### 2026-10-31 — task lcft-91-finite-local-reciprocity (post-merge re-review of `574d8a8`; verdict approve)

**Scope.** `origin/main` in this worktree is stale (`475bf7a`), so the review diff is
`main@8dc89ff...574d8a8`. The merge brings in no Lean change of its own: `Reciprocity.lean` is
byte-identical to the approved `c8c57f9`/`9b95ebd` (`git diff 9b95ebd 574d8a8 -- Reciprocity.lean`
is empty), and `Compatibility.lean` equals `main`. Against `main`, the branch changes
`Reciprocity.lean`, `thm:finite-local-reciprocity` in `content.tex`, `SUMMARY.md`, baseline
12 → 10, the task file and this ledger. The `normResidueMulEquiv` signature is byte-unchanged.

**Gate.** Re-run in full by the reviewer: `LOCAL-CFT GATE PASS`. Census 10 ≤ baseline 10, the
dashboard is fresh and agrees, the sweep covers 723 decls (17 reach `sorryAx`), anchoring and naming
are OK, and there are 10 own-module notices. `generate.py` leaves `SUMMARY.md` byte-identical, and the
worktree is clean. A scratch `#print axioms` on `LocalField.normResidueMulEquiv`,
`ClassFieldTheory.finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff` and
`groupCohomology.ofAlgebraAutOnUnits_norm_apply` on the merged tree gives
`[propext, Classical.choice, Quot.sound]` for each, so the merged-in upstream (`isClassModule_units`,
`fundamentalClass`) is clean too.

**Checks.** Faithfulness, stack, copying, genuineness and quality: PASS, unchanged from the
`c8c57f9` approval. The two info-level nits from that approval are still open and carried forward:
(i) the blueprint proof prose cites the old short helper name `finiteRec\_H0Iso\_inv\_eq\_zero\_iff`;
(ii) the `ClassFieldTheory` helper takes `K` explicit although `c` determines it.

**Debt added:** none. **Removed:** none. **Net delta vs `main@8dc89ff`:** strict 0 → 0, soft
20 → 20. **Frontier:** 12 → 10 (−2, Reciprocity 9 → 7). `annotations.json`: unchanged (net 0 keys
vs `main`).

### 2026-10-31 — task lcft-93-brauer (review of `8a64d3c`; verdict request_changes)

**Scope.** One worker commit `8a64d3c` on `main@8dc89ff`. Lean: `InvariantMap/Basic.lean` (+175/−2,
section `BrauerSplit`: the body of `brauer_split_unramified` plus six sorry-free helpers, all
anchored in `thm:brauer-split`'s `\lean{}`) and `Reciprocity.lean` (+161/−2: `brauerLayerInv`,
`brauerLayerInv_apply`, `brauerLayerInv_inflationMap`, `brauerInvCocone`, `brauerInv`,
`brauerInv_apply_layer`, `brauerInv_injective`, `brauerInv_surjective`, anchored in
`thm:brauer-iso`, and the bodies of the pinned `brauerAddEquiv` / `brauerAddEquiv_apply_layer`).
Blueprint: `\leanok` and new `proof` environments on `thm:brauer-split` and `thm:brauer-iso`.
Baseline 12 → 9.

**Gate.** Re-run by the reviewer (detached, the one-shot exceeds the 600 s tool window):
`LOCAL-CFT GATE PASS`. Build green, census 9 ≤ 9, dashboard fresh and in agreement, aggregator OK,
`AXIOM SWEEP PASS — 743 project decls scanned, 15 use sorryAx`, anchoring OK, naming OK, 8
own-module notices (all `declaration uses 'sorry'`). A scratch `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for `brauer_split_unramified`, `brauerAddEquiv` and
`brauerAddEquiv_apply_layer`.

**Checks.**
- Faithfulness: PASS. All three pinned signatures are byte-unchanged. `brauerAddEquiv` is
  `AddEquiv.ofBijective` of `brauerInv = eqToHom ≫ colimit.desc (brauerInvCocone K)`, the cocone of
  the layer maps `x ↦ inv_{F_U/K}(quotientCohH2UnitsIso x)`. That is the blueprint's colimit of
  invariant maps, not an arbitrary iso. `brauerAddEquiv_apply_layer` then holds by `colimit.ι_desc`.
  The helpers' statements are the steps of the node's proof sketch.
- Stack: PASS (`finiteLayerSystem`/`tateProfinite`/`inflationMap`, `cyclicTarget`/`cyclicGen`,
  `quotientCohH2UnitsIso`).
- Copying / Lubin–Tate: PASS.
- Genuineness: PASS. The splitting input is lcft-57's proved `range_inf_unramifiedOfDegree_eq`. The
  cocone naturality is lcft-70's proved `inv_inf`. Injectivity uses `Concrete.colimit_exists_rep`
  and the layer `inv` being an equivalence. Surjectivity hits `r mod ℤ` on the `K_{den r}` layer.
- Quality: FAIL (minor). There are two new soft `change`s, both removable by a shorter
  reviewer-verified term (above), and a stray double blank line before
  `exists_galoisUnitsMap_fixedField_inf_eq`. Precedent: lcft-41 and lcft-57 were sent back for
  removable `change`s.

**Lessons (Part II candidates).**
- A `rfl` unfolding lemma for a bundled hom (`brauerLayerInv_apply`) retires a goal-restating
  `change` when it is chained by `.trans` (`(foo_apply_layer …).trans ((bar_apply …).trans ?_)`).
  `.trans` unifies at default transparency, so it also absorbs the `ModuleCat` vertex vs. carrier
  mismatch that blocks `rw`.
- For a `ℤ`-linear map out of `groupCohomology … n`, `AddMonoidHom.toIntLinearMap` picks
  `AddCommGroup.toIntModule` and then mismatches the `homologyData.left` module instance that
  `ModuleCat.ofHom` expects. Keep `{ f with map_smul' := … map_zsmul … }`. For the same reason,
  `@[simps]` on a `Cocone` built from such maps generates an ill-typed `ι_app` lemma.

**Debt added:** strict 0. Soft +2 (`Reciprocity::change::brauerInv_injective`,
`Reciprocity::change::brauerInv_surjective`), both annotated `removable:true` with the fix.
**Removed:** none. **Net delta vs `main@8dc89ff`:** strict 0 → 0, soft 20 → 22 (to fall back to
20 in the revision). **Frontier:** 12 → 9 (−3; InvariantMap.Basic 1 → 0, Reciprocity 9 → 7).
`annotations.json`: +2 keys.

### 2026-10-31 — task lcft-93-brauer (worker revision + merge of `main` through lcft-91)

**Scope.** Revision commit applying the three requested fixes: the two soft `change`s in
`brauerInv_injective` / `brauerInv_surjective` are replaced by the reviewer-verified `.trans`
chains, and the stray double blank line before `exists_galoisUnitsMap_fixedField_inf_eq` is
deleted. The two `annotations.json` keys are removed and the dashboard is regenerated (soft
22 → 20). The optional `\uses{thm:brauer-split}` edge on `thm:brauer-iso`'s proof is kept as a
mathematical reference. Then `main@075d185` (lcft-91, census 10) is merged. Textual conflicts were
only in `TechDebt.md` (mirror header, open items, ledger; both ledger sides kept, `main`'s entries
first), the generated `SUMMARY.md` and the baseline. There was no Lean conflict:
`Reciprocity.lean` auto-merged, because lcft-91 (`normResidueMulEquiv`) and lcft-93 (the Brauer
section) touch disjoint declarations. Baseline 9 / 10 → 7.

**Debt added:** none. **Removed:** soft −2 (the two lcft-93 `change`s). **Net delta vs
`main@075d185`:** strict 0 → 0, soft 20 → 20. **Frontier:** 10 → 7 (−3; InvariantMap.Basic
1 → 0, Reciprocity 7 → 5). `annotations.json`: net 0 keys vs `main`.

### 2026-10-31 — task lcft-93-brauer (re-review of `bc4c09c`; verdict approve)

**Scope.** The review covers two worker commits on top of the reviewer's ledger commit `61a1731`.
- `f184a36`, the revision: `Reciprocity.lean` +3/−7, in `brauerInv_injective` and
  `brauerInv_surjective`. `InvariantMap/Basic.lean` loses the one blank line. The two annotation keys
  are deleted and `SUMMARY.md` is regenerated.
- `bc4c09c`, the merge of `main@075d185` (lcft-91).

The revision delta `8a64d3c..f184a36` is exactly the three requested fixes and nothing else.

The merge is honest. `git merge-tree --write-tree f184a36 075d185` reproduces `bc4c09c`
byte-for-byte for `Reciprocity.lean`, `InvariantMap/Basic.lean`, `content.tex`, the root
aggregator, the lcft-91 task file and `annotations.json`. Only the three conflicted files
(`TechDebt.md`, `SUMMARY.md`, the baseline) and the lcft-93 task note were resolved by hand.

Against `main@075d185`, the branch changes `InvariantMap/Basic.lean` (+207/−2) and `Reciprocity.lean`
(+159/−2). It also changes `content.tex` (`\leanok` and proof environments on `thm:brauer-split` and
`thm:brauer-iso`), `SUMMARY.md`, the baseline (10 → 7), the task file and this ledger. The three
pinned signatures (`brauer_split_unramified`, `brauerAddEquiv`, `brauerAddEquiv_apply_layer`) are
byte-identical to `main`, checked mechanically.

**Gate.** The reviewer re-ran it detached on `bc4c09c`: `LOCAL-CFT GATE PASS`.
- Build green; census 7 ≤ baseline 7.
- The dashboard is fresh and agrees with the census; `generate.py` leaves `SUMMARY.md`
  byte-identical.
- Aggregator OK.
- `AXIOM SWEEP PASS — 750 project decls scanned, 14 use sorryAx`. That is the lcft-91 tree's 17
  minus the 3 holes filled here.
- Anchoring and naming OK.
- 7 own-module notices, all `declaration uses 'sorry'`, one per remaining hole. The new code adds
  no linter notice.

The reviewer also ran a scratch `#print axioms` (importing the built tree) on all 17
new or changed declarations. These are the 7 names in `thm:brauer-split`'s `\lean{}` (1 pinned
and 6 helpers) and the 10 in `thm:brauer-iso`'s (2 pinned and 8 helpers). Every one gives
`[propext, Classical.choice, Quot.sound]`.

The dependency trees are clean too:
- `.lake/packages/mathlib`'s "local changes" are only deleted non-Lean files (CI, docs,
  devcontainer), with 0 modified `.lean` files.
- `/tmp/reshape-proof` (CFT_clean) has 0 modified `.lean` files.

**Checks.**
- Faithfulness: PASS, unchanged from the `8a64d3c` review.
  - `brauerAddEquiv` is `AddEquiv.ofBijective` of the explicit `brauerInv`, which is
    `eqToHom ≫ colimit.desc` over the cocone of `inv_{F_U/K} ∘ quotientCohH2UnitsIso`. The spec
    `_apply_layer` pins it on every layer, and every class lies on a layer, so the spec determines it.
  - The blueprint proof prose of both nodes matches the Lean route.
  - All 17 `\lean{}` names resolve.
- Stack: PASS. Every `Br(K)` object is CFT_clean's profinite
  `ContinuousCohomology.{tateProfinite, finiteLayerSystem, inflationMap}`, with transitions
  `inflationMap`. The finite layers go through `groupCohomology.map`/`galoisUnitsMap`. No Mathlib
  finite-`G` Tate cohomology is used.
- Copying / Lubin–Tate: PASS. No hits in the diff. The code is written against this repo's and
  CFT_clean's own API.
- Genuineness: PASS.
  - The splitting rests on the proved `range_inf_unramifiedOfDegree_eq` (lcft-57), applied at
    `F_U`, `K_n`, `F_{U⊓V} = F_U ⊔ F_V`.
  - Naturality rests on the proved `inv_inf` (lcft-70).
  - None of the 7 remaining holes (reciprocity, universal norms, `layerInv_inf`/`layerInv_res`)
    is in the cone.
- Quality: PASS. All three round-1 fixes are applied verbatim. There is no `set_option`, `erw`,
  respectTransparency flag or seam, the soft count is 0 in the touched modules, and docstrings are
  present. The heartbeat budget was met by splitting the proof, not by a bump. Two info-level items
  do not block:
  (a) The duplicated "class lives on a layer" block is now recorded as an unscanned watch item in
  the dashboard-mirror section, with a reviewer-verified extraction.
  (b) An optional golf in `exists_inflationMap_inf_eq`: the 4-line
  `have hzz := Iso.inv_hom_id_apply …; rw [hzz]; exact hz'` collapses into the preceding rewrite,
  as `rwa [quotientCohH2UnitsIso_inflationMap, quotientCohH2UnitsIso_inflationMap,
  Iso.inv_hom_id_apply]`. Reviewer-verified, scratch file, axiom-clean.
  Both can be applied in the next task that touches either decl. The worker kept the optional
  `\uses{thm:brauer-split}` on `thm:brauer-iso`'s proof as a mathematical reference. That is
  acceptable: the statement's own prose cites the node.
- Ledger: the worker's merge-time re-sync of the mirror table was checked against the regenerated
  `SUMMARY.md` and is correct (re-stamped by the reviewer above).

**Lessons (folded into Part II).**
- *Soft debt: `change` before a lemma application* has a new bullet. It covers why `rw` with an
  `rfl` `_apply` lemma misses after `rw [brauerInv_apply_layer]`: the cocone `ι.app` spelling, plus
  a target that is ill-typed at implicit transparency. The scratch probe measured both. `.trans`
  crosses both seams.
- *Maps out of `Br(K)`* is a new section: the cocone construction and layer spec, the
  `toIntLinearMap`/`@[simps]` instance trap, open normal subgroups from finite Galois subfields,
  `fixedField_inf`, and splitting a proof to stay inside the heartbeat budget.

**Coordination note.** lcft-92 (`normResidueMulEquiv_unramified`) is in revision concurrently. That
declaration's `sorry` is the line just above lcft-93's insertion point in `Reciprocity.lean`, so
whichever branch merges second may see an adjacent-hunk textual conflict. There is no semantic
overlap.

**Debt added:** none. The branch is scanned-debt-free against `main`. The unscanned watch item
records a 2-copy duplication that has been present since `8a64d3c`. **Removed:** none at this
re-review; the soft −2 was recorded at the revision. **Net delta vs `main@075d185`:** strict
0 → 0, soft 20 → 20. **Frontier:** 10 → 7 (−3; InvariantMap.Basic 1 → 0, Reciprocity 7 → 5).
`annotations.json`: unchanged, net 0 keys vs `main`.

### 2026-10-31 — task lcft-92-local-reciprocity-unramified (review of `861c044`; verdict request_changes)

**Scope.** One commit on `main@075d185`. It changes `Reciprocity.lean` (+226/−2), adds the
`thm:local-reciprocity-unramified` proof and `\leanok` markers in `content.tex`, and updates
`SUMMARY.md`, the baseline (10 → 9) and the task file (`status: complete`). It fills the single
`sorry` of `LocalField.normResidueMulEquiv_unramified`, whose pinned signature is byte-unchanged.
It adds three sorry-free helpers, all in the node's `\lean{}` list:
- `Rep.intHomOfInvariant`: the `G`-map `ℤ → C`, `m ↦ m • a`, for `a ∈ Cᴳ`;
- `TateCohomology.eq_of_hOneQModZIsoHom_apply_eq`: characters `H¹(G, ℚ/ℤ)` separate points of
  `Gᵃᵇ`, via `CharacterModule.eq_zero_of_character_apply`;
- `ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv`: `χ(rec_G(a)) = I(f_a* δχ)` for any
  additive `I` with `I([c]) = 1/#G`. This unwinds `finrec_nakayama_map_spec` through cup-product
  functoriality (`tateCup_isTateCup.functorial`) and left unitality (`tateCup_left_unitor`).

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS`. Census 9 ≤ baseline 9, the dashboard is
fresh and agrees, the sweep covers 730 decls (16 reach `sorryAx`), anchoring and naming are OK, and
there are 9 own-module notices, none in the new code. A scratch `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for the theorem and the two lemma helpers, and
`[propext, Quot.sound]` for `Rep.intHomOfInvariant`.

**Checks.** Faithfulness: PASS. The pinned statement is unchanged, and the general helper is an
honest, hypothesis-explicit restatement of the characterising identity. Stack: PASS (CFT_clean
`finiteRec`/`rho`/`invTop`/`nakayamaCup`/`hOneQModZIsoHom`/`hTwoZIsoHOneQModZ` and the repo's
`inv_eq_invUnramified`). Copying: PASS. Genuineness: PASS. The proof follows the blueprint route
(`v_L ∘ f_x = v_K(x)•id` by `e = 1`, then `inv = invNr` and evaluation at Frobenius). The sign
`+v_K(x)` comes out of the proof itself, which confirms `rem:sign-convention`. Quality: **FAIL
(one item)**. In `hH2`, `simp [groupCohomology.H2TrivialIntAddEquiv, y]` is a flexible, non-terminal
`simp` followed by `rfl`. **Reviewer-verified replacement** (scratch copy, no errors): the
`simp only` list from `simp?`:
`[groupCohomology.H2TrivialIntAddEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk,
Iso.toLinearMap_toLinearEquiv, Iso.trans_hom, ModuleCat.hom_comp, AddHom.toFun_eq_coe,
LinearMap.coe_toAddHom, LinearMap.coe_comp, LinearEquiv.invFun_eq_symm, Equiv.coe_fn_mk,
Function.comp_apply, Iso.inv_hom_id_apply, y]`, followed by `rfl`. A bare `rfl` does **not** close
the goal (checked). Two info-level nits do not block:
- in `hOneQModZIsoHom_finiteRec_H0Iso_inv`, the inner `have h1` inside `h3` shadows the outer `h1`.
  Rename it, e.g. `hone`;
- the terminal `simp [n]` in `hx` could be `simp only [Nat.cast_one, one_mul, n]`.

The `let : Fintype G := Fintype.ofFinite G` is load-bearing (checked: removing it breaks instance
synthesis at three sites), so it stays.

**Field note (Part II candidate).** To prove `χ(rec(a)) = …` for a specific class module, first
prove it once for an abstract normaliser `I : H²(G, C) →+ ℚ/ℤ` with `I([c]) = 1/#G`. CFT_clean's
`invTop` then agrees with `I` by cyclicity (`isFundamentalClass_iff` + `zmultiples`), so the concrete
`inv_{L/K}` plugs in without unfolding CFT_clean's `inv`.

**Debt added:** none (no strict marker and no `change`/`convert`). **Removed:** none. **Net delta vs
`main@075d185`:** strict 0 → 0, soft 20 → 20. **Frontier:** 10 → 9 (−1, Reciprocity 7 → 6).
`annotations.json`: unchanged.

### 2026-10-31 — task lcft-92-local-reciprocity-unramified (worker revision + merge of `main` through lcft-93)

**Scope.** Revision commit `1fba185` applies the required fix and both optional nits from the
`861c044` review. In `normResidueMulEquiv_unramified`/`hH2`, the unrestricted non-terminal
`simp [groupCohomology.H2TrivialIntAddEquiv, y]` is replaced by the reviewer's `simp only [...]`
list, still followed by `rfl`. In `hOneQModZIsoHom_finiteRec_H0Iso_inv`/`h3`, the inner `have h1`
is renamed `hone`, so it no longer shadows the outer `h1`. In `hx`, `simp [n]` becomes
`simp only [Nat.cast_one, one_mul, n]`. The `let : Fintype G` is kept. No statement changed; census
and dashboard were unchanged before the merge (9), and the gate passed on `1fba185`. Then
`main@0123037` (lcft-93, census 7) is merged. Textual conflicts were only in `TechDebt.md` (mirror
header and ledger; both ledger sides kept, `main`'s entries first), the generated `SUMMARY.md` and
the baseline. There was no Lean conflict: `Reciprocity.lean` and `content.tex` auto-merged, because
lcft-92 (`normResidueMulEquiv_unramified` and its three helpers) and lcft-93 (the Brauer section
below it) touch disjoint declarations, as lcft-93's coordination note predicted. Baseline
9 / 7 → 6.

**Debt added:** none. **Removed:** none. **Net delta vs `main@0123037`:** strict 0 → 0, soft
20 → 20. **Frontier:** 7 → 6 (−1; Reciprocity 5 → 4). `annotations.json`: unchanged, net 0 keys vs
`main`.

### 2026-10-31 — task lcft-92-local-reciprocity-unramified (re-review of `c80a684`; verdict request_changes)

**Scope.** Branch head `c80a684` is three commits on the reviewed `861c044`: the worker revision
`1fba185`, the worker merge `f1d07a3` of `main@0123037` (lcft-93), and a task-notes commit.

Against `main@0123037`, the branch changes:
- `Reciprocity.lean` (+227/−2): the proof of `normResidueMulEquiv_unramified` and its three
  helpers;
- `content.tex` (+29/−1): `\leanok` on `thm:local-reciprocity-unramified` and its new proof
  environment;
- `SUMMARY.md`, the baseline (7 → 6), the task file and this ledger.

The pinned signature is byte-identical to `main`. The revision applies the round-1 required fix and
both nits verbatim:
- the `simp only` list in `hH2`;
- `h1` → `hone` inside `h3`;
- `simp only [Nat.cast_one, one_mul, n]` in `hx`.

The `let : Fintype G` is kept.

**The merge is honest.** `git merge-tree --write-tree 1fba185 0123037` reproduces `f1d07a3`
byte-for-byte for `Reciprocity.lean`, `InvariantMap/Basic.lean`, `content.tex`, the root
aggregator, `annotations.json` and the lcft-93 task file. Only the three conflicted files
(`TechDebt.md`, `SUMMARY.md`, the baseline) were resolved by hand. The Lean/blueprint change lines
against `main` are identical to those of `075d185...1fba185`, so the diff is exactly lcft-92's
change. The worker's resolution of this ledger is accurate and loses nothing from `main`: only the
stale mirror stamp and sorry row were replaced, and the worker's log entry above is kept as
written.

**Gate.** The reviewer re-ran it on `c80a684`: `LOCAL-CFT GATE PASS`.
- Census 6 ≤ baseline 6.
- The dashboard is fresh and agrees with the census; `generate.py` leaves `SUMMARY.md`
  byte-identical.
- Aggregator OK.
- `AXIOM SWEEP PASS — 757 project decls scanned, 13 use sorryAx`.
- Anchoring and naming OK.
- 6 own-module notices, all `declaration uses 'sorry'` (Reciprocity 4, Compatibility 2).

A scratch `#print axioms`, importing the built tree, gives
`[propext, Classical.choice, Quot.sound]` for `normResidueMulEquiv_unramified`,
`hOneQModZIsoHom_finiteRec_H0Iso_inv` and `eq_of_hOneQModZIsoHom_apply_eq`, and
`[propext, Quot.sound]` for `Rep.intHomOfInvariant`.

**Checks.**
- Faithfulness: PASS. It was re-checked against the node text and `rem:sign-convention`. The
  statement is not satisfied through a degenerate definition:
  - `frobenius` is Mathlib's `arithFrobAt`;
  - `IsUnramified` is `Algebra.Unramified`;
  - `fundamentalClass = inv⁻¹(1/n)`, and `inv` is the genuine inflation-to-`LKₙ` construction;
  - `normResidueMulEquiv` is CFT_clean's `finiteRec` at a cocycle for `u_{L/K}`.

  The three helpers are honest and listed in `\lean{}`. The general one makes its normalisation
  hypothesis `I([c]) = 1/#G` explicit.
- Stack: PASS. The finite layer goes through CFT_clean's `finiteRec`/`rho`/`invTop`/`nakayamaCup`.
  The `tateCohomology` there is Mathlib's root-level one, on which CFT_clean's own
  `TateCohomology/Tate.lean` is built. These are the objects `finrec_nakayama_map_spec` speaks
  about, not a parallel stack.
- Copying / Lubin–Tate: PASS. No hits in the diff. The code is written against CFT_clean-only API.
- Genuineness: PASS. The sign `+v_K(x)` is derived in the proof, not assumed.
- Quality: **FAIL. Two items, both new at this round; round 1 missed them.**
  1. `hL`/`hAb` re-prove CFT_clean's `ClassFieldTheory.hOneQModZIsoHom_apply_of` (12 lines). The
     verified one-line retirement is the unscanned item in the mirror section.
  2. The new proof environment's `\uses{}` omits `thm:addVal-algebraMap` and
     `thm:isUnramified-iff`. The Lean proof uses both directly (`addVal_algebraMap`,
     `isUnramified_iff_ramificationIdx_eq_one`, in `hx`). `thm:units-split` and
     `thm:inv-unramified-map` list them in the same situation.

  Both are sent back. Everything else meets the bar: docstrings on all three new public decls,
  no `set_option`/`erw`/flag/seam, and no `change`/`convert`.
- Ledger: the worker's merge-time re-sync of the mirror table is correct. It was re-stamped by
  the reviewer above.

**Measured and dropped.** Folding `simp only […] at this; exact this` in
`eq_of_hOneQModZIsoHom_apply_eq` into `simpa only […] using …` **fails**. After `simp`, the
hypothesis mentions `(AddMonoidHom.toIntLinearMap c') σ` while the goal has `c' σ`. These are
defeq, which `exact` accepts, but `simpa` compares them syntactically. So the current form stays.

**Lessons (folded into Part II, *Reusing CFT_clean's abstract core*).** Two new bullets: evaluate
CFT_clean's character isos with its `_apply_of` lemmas, and abstract the normaliser when
evaluating `finiteRec` against characters. The second one also absorbs round 1's "Part II
candidate" note.

**Debt added:** no scanned debt. There is one unscanned duplicated-CFT_clean-content item (12
lines, open, sent back). **Removed:** none. **Net delta vs `main@0123037`:** strict 0 → 0, soft
20 → 20. **Frontier:** 7 → 6 (−1; Reciprocity 5 → 4). `annotations.json`: unchanged, net 0 keys vs
`main`; the item is unscanned, so it has no key.

### 2026-10-31 — task lcft-92-local-reciprocity-unramified (second re-review, of `c581eaf`; verdict approve)

**Scope.** Branch head `c581eaf` is one worker commit on `cd3f536`, the reviewer's ledger commit
from the `c80a684` re-review. `main` is still `0123037` and is the merge-base, so the branch
fast-forwards onto it. `c581eaf` touches only three files:
- `Reciprocity.lean` (+1/−13), inside the proof of `normResidueMulEquiv_unramified`;
- the `\uses{}` line of the `thm:local-reciprocity-unramified` proof environment in `content.tex`;
- the task file's `notes:`.

Both required items from the `c80a684` review were applied verbatim:
1. the 12-line `have hL` (with its inner `hAb`) is deleted, and the closing chain uses CFT_clean's
   `hOneQModZIsoHom_apply_of`;
2. the proof's `\uses{}` now also lists `thm:addVal-algebraMap` and `thm:isUnramified-iff`. Both
   labels resolve exactly once, and their `\lean{}` lists contain the `addVal_algebraMap` and
   `isUnramified_iff_ramificationIdx_eq_one` that `hx` calls.

No statement changed: the diff touches no signature, and the pinned theorem is byte-identical to
`main`. The `let : Fintype G` is kept. `TechDebt.md` and `annotations.json` were not touched by the
worker, as instructed.

**Gate.** The reviewer re-ran it on `c581eaf`: `LOCAL-CFT GATE PASS`.
- Build green.
- Census 6 ≤ baseline 6.
- The dashboard is fresh and agrees with the census; `SUMMARY.md` is byte-identical and the
  worktree is clean afterwards.
- Aggregator OK.
- `AXIOM SWEEP PASS — 757 project decls scanned, 13 use sorryAx`.
- Anchoring and naming OK.
- 6 own-module notices, all `declaration uses 'sorry'` (Reciprocity 47/59/640/645, Compatibility
  217/232).

No added line exceeds 100 characters (counted in characters, not bytes). An independent
`#print axioms`, in a scratch file importing the built tree, gives
`[propext, Classical.choice, Quot.sound]` for `normResidueMulEquiv_unramified`,
`hOneQModZIsoHom_finiteRec_H0Iso_inv` and `eq_of_hOneQModZIsoHom_apply_eq`, and
`[propext, Quot.sound]` for `Rep.intHomOfInvariant`.

**Checks.**
- Faithfulness: PASS. Nothing changed since the `c80a684` re-check against the node text and
  `rem:sign-convention`.
- Stack: PASS. The proof goes through CFT_clean's `finiteRec`/`rho`/`invTop`/`nakayamaCup`, plus
  `hOneQModZIsoHom_apply_of`.
- Copying / Lubin–Tate: PASS.
- Genuineness: PASS. The sign is derived in the proof, not assumed.
- Quality: PASS.

**Measured and recorded, not requested.** Both `exact @one_smul _ _ _ <inst> _` closers in
`hOneQModZIsoHom_finiteRec_H0Iso_inv` are load-bearing; earlier rounds had not examined them.
Scratch copies show that `one_smul ℤ _` fails, with the synthesized
`instMulActionIntOfSubtractionMonoid` not defeq to the carrier's `C.hV2.toMulAction` /
`isModule.toMulAction`, and that `one_zsmul _` fails too. This is the ℤ-module diamond on
`Rep ℤ G` / `ModuleCat ℤ` carriers, not debt; it is now a Part II note under *Reusing CFT_clean's
abstract core*.

**Ledger.**
- The unscanned duplicated-CFT_clean-content item is **retired**. The mirror section records what
  the worker changed and the verification.
- The Part II `_apply_of` bullet is marked as applied.
- The mirror table was re-stamped at `c581eaf`. Every row is unchanged and matches the regenerated
  `SUMMARY.md`.

**Debt added:** none, scanned or unscanned. **Removed:** one unscanned item (12 duplicated lines,
the lcft-92 `hL`/`hAb`). **Net delta vs `main@0123037`:** strict 0 → 0, soft 20 → 20, unscanned
open items on this branch 1 → 0. **Frontier:** 7 → 6 (−1; Reciprocity 5 → 4). Against the
original base `075d185` it is 10 → 9. `annotations.json`: unchanged, net 0 keys vs `main`.

### 2026-10-31 — task lcft-72-layer-inv-squares (review of `5e7df33`; verdict request_changes)

**Scope.** Diff `origin/main...5e7df33`: `Compatibility.lean` (new sorry-free `rfl` helper
`LocalField.coe_layerInv`; proofs of `LocalField.layerInv_inf` and `LocalField.layerInv_res`),
blueprint (`\leanok` on `def:layer-inv`, `thm:layer-inv-inf`, `thm:layer-inv-res`, with new proof
environments; `coe_layerInv` added to `def:layer-inv`'s `\lean{}`), the regenerated `SUMMARY.md`,
baseline 12 → 10, and the task file.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (`AXIOM SWEEP PASS — 717 project decls
scanned, 9 use sorryAx`; anchoring and naming OK; 9 own-module notices, all `declaration uses
'sorry'`).

**Checks.** The two theorem signatures are byte-unchanged from the scaffold, and they match
`FormationModule.inf_square`/`res_square`, including the `layerIndex_mul hWV hVU ▸` cast.
`coe_layerInv` is the definitional unfolding of `def:layer-inv` (`inv_{F_V/F_U}` of the
layer-bridge image), so it is faithful. The stack is CFT_clean's profinite layer stack, and nothing
was copied. The proofs are genuine transports: `layerCohH2UnitsIso_{inf,res}` (lcft-17) and
`inv_{inf,res}` (lcft-70/71). In `res`, the `ValuativeExtension F_U F_V` instance comes from
`valuativeRel_eq_valuativeRelOfFinite` + `ValuativeExtension.trans`, which is legitimate and cited
in the new proof's `\uses{thm:extension-valuation-unique}`. The local `hcast` (`(h ▸ y : ℚ/ℤ) = y`
by `rintro … rfl; rfl`) is the right way to remove the `res_square` cast. Quality is fine except for one point.

**Debt added:** soft +1, `Compatibility::change::layerInv_inf`. The task notes say "No new debt",
which is wrong for soft debt. The `change` is reviewer-verified removable, with the replacement
`rw [cyclicIncl, AddSubgroup.coe_inclusion, …]` (see the dashboard-mirror item), and has been sent
back. **Lesson:** to unfold the `ℚ/ℤ` value of `cyclicIncl` without a `change`, use
`rw [cyclicIncl, AddSubgroup.coe_inclusion]`. `cyclicIncl` is `@[implicit_reducible]`, so `rw`
unfolds it. A `coe_cyclicIncl` `rfl` lemma next to `coe_cyclicMul` in CFT_clean's
`AxiomsSubstrate.lean` would make this a single rewrite. **Removed:** none. **Net delta vs
`main@8dc89ff`:** strict 0 → 0, soft 20 → 21 (→ 20 once the fix is applied). **Frontier:** 12 → 10
(−2, Compatibility 2 → 0). `annotations.json`: +1 key (`removable:true`).

### 2026-10-31 — task lcft-72-layer-inv-squares (re-review of `d37cb1d`; verdict approve)

**Scope.** Revision `d37cb1d` on top of `5e7df33` (and the previous ledger commit `4fade64`). In
`layerInv_inf` it deletes the `change` and opens the chain with `rw [cyclicIncl,
AddSubgroup.coe_inclusion, coe_layerInv, coe_layerInv, …]`, removes the
`Compatibility::change::layerInv_inf` key from `annotations.json`, and updates the task notes.
Signatures, the blueprint and `layerInv_res` are unchanged since the first review.

**Gate.** Re-run by the reviewer: `LOCAL-CFT GATE PASS` (census 10 ≤ baseline 10; dashboard fresh;
`AXIOM SWEEP PASS — 717 project decls scanned, 9 use sorryAx`, none of them in `Compatibility`).
Dashboard regenerated: byte-identical. Soft 20, strict 0, and no `Compatibility` row in the debt
table.

**Debt added:** none. **Removed:** soft −1, `Compatibility::change::layerInv_inf`. The lesson is in
the previous entry: `rw [cyclicIncl, AddSubgroup.coe_inclusion]` unfolds the `ℚ/ℤ` value of
`cyclicIncl`, and CFT_clean should get a `coe_cyclicIncl` lemma. **Net delta vs `main@8dc89ff`:**
strict 0 → 0, soft 20 → 20. **Frontier:** 12 → 10 (−2, Compatibility 2 → 0; the module is now
sorry-free). `annotations.json`: net unchanged vs `main` (the transient key was added and then removed).
**Unscanned note (not debt-counted):** both proofs repeat a roughly 12-line instance-setup block
(fixed-field algebras, scalar towers, `valuativeRelOfFinite`/topology/`IsNonarchimedeanLocalField`,
`isGalois_fixedField_of_normal`). This is the same "overfield wiring" pattern already flagged in
the dashboard-mirror section. It is a candidate for a shared `SeparableClosure` instance bundle
when that extraction lands.

### 2026-10-31 — task lcft-72-layer-inv-squares (post-merge re-review of `acc1726`; verdict request_changes)

**Scope.** Worker merge commit `acc1726` merges `main@075d185` (through lcft-91, census 10) into
the approved lcft-72 branch (`d37cb1d` + ledger `f7e15a8`). There were conflicts only in this
ledger and the generated `SUMMARY.md`. `Compatibility.lean` is byte-identical to `d37cb1d`
(`git diff d37cb1d acc1726 -- LocalClassFieldTheory/Compatibility.lean` is empty), and the blueprint
auto-merged. Against `d37cb1d`, everything the merge brings in is lcft-91's (`Reciprocity.lean`,
`thm:finite-local-reciprocity`, its task file). Against `main`, the branch changes
`Compatibility.lean` (+103/−4), `content.tex` (`def:layer-inv`, `thm:layer-inv-inf`,
`thm:layer-inv-res`), `SUMMARY.md`, baseline 10 → 8, the task file and this ledger. The worker's
ledger resolution kept both sides (lcft-91's entries first, then lcft-72's). The reviewer checked it
against both parents and nothing was dropped.

**Gate.** Re-run in full by the reviewer on `acc1726`: `LOCAL-CFT GATE PASS`. Census 8 ≤ baseline
8. The dashboard is fresh and agrees (8), and the aggregator is OK. `AXIOM SWEEP PASS — 724 project
decls scanned, 8 use sorryAx`. Anchoring and naming are OK. There are 8 own-module notices, all
`declaration uses 'sorry'` (InvariantMap.Basic 1, Reciprocity 7). `generate.py` leaves `SUMMARY.md`
byte-identical, and the worktree is clean. A scratch `#print axioms` on the merged tree gives
`[propext, Classical.choice, Quot.sound]` for each of `LocalField.layerInv`, `coe_layerInv`,
`layerInv_inf`, `layerInv_res`, `inv_inf` and `inv_res`. So the `\leanok` marks on `def:layer-inv`,
`thm:layer-inv-inf` and `thm:layer-inv-res` still hold.

**Checks.**
- Faithfulness: PASS (unchanged since `d37cb1d`). `layerInv_inf` and `layerInv_res` are
  byte-identical to the scaffold. They are `FormationModule.inf_square`/`res_square` at
  `A := SeparableClosure.unitsRep K`, `inv := layerInv K` and
  `index_ne_zero := SeparableClosure.layerIndex_ne_zero K`, including the
  `layerIndex_mul hWV hVU ▸` cast. `coe_layerInv` is the `rfl` unfolding of `def:layer-inv`.
- Stack, copying, genuineness: PASS.
- Quality: FAIL. There are two small, reviewer-verified fixes, both missed by the two earlier
  reviews:
  (a) the local `hcast` in `layerInv_res` re-proves CFT_clean's
  `ClassFieldTheory.coe_cyclicTarget_cast`. This corrects the two earlier lcft-72 entries, which
  called `hcast` the right way to remove the cast. It duplicates an existing API lemma;
  (b) `coe_layerInv` should be `coe_layerInv_apply` (Mathlib `coe_ofEq_apply`; repo
  `coe_invUnramified_apply`, `coe_invOfRangeEq_apply`).
  Both are in the mirror item above, with the verified replacement. One scratch copy with both
  applied compiles with no warnings. In it, `#print axioms` on `coe_layerInv_apply`, `layerInv_inf`
  and `layerInv_res` gives `[propext, Classical.choice, Quot.sound]`. A negative control (an unknown
  identifier in place of `coe_cyclicTarget_cast`) fails, which shows the scratch does elaborate the
  proof bodies.
- Measured, not requested: `hRV ▸ valuativeExtension_valuativeRelOfFinite _ _` does **not** replace
  the 8-line `ValuativeExtension F_U F_V` block. `▸` fails ("does not contain the expected result
  type"), because the relation is an implicit instance argument of the expected type. The worker's
  `@ValuativeExtension … (valuativeRelOfFinite F_U F_V) _` followed by `rw [hRV] at h` is the right
  shape here.

**Lessons.**
- Before writing a local lemma about CFT_clean's cyclic targets, grep `AxiomsSubstrate.lean`
  (Part II "Reusing CFT_clean's abstract core", new bullet).
- `▸` cannot transport a Prop-valued class across an equality of the *instance* (here two
  `ValuativeRel` structures). State the class with `@` and the explicit structure, then
  `rw [h] at this`.
- A post-merge re-review re-reads the whole contribution, not only the merge delta. Both findings
  here were in code that had already been approved.

**Debt added:** none scanned (strict 0, soft 0). Unscanned: +1 open item (the `hcast` duplicate and
the name), sent back. **Removed:** none. **Net delta vs `main@075d185`:** strict 0 → 0, soft 20 → 20.
**Frontier:** 10 → 8 (−2, Compatibility 2 → 0; the module is sorry-free). `annotations.json`:
unchanged (net 0 keys vs `main`).

### 2026-10-31 — task lcft-72-layer-inv-squares (re-review of revision 2 `b06a82d`; verdict approve)

**Scope.** Revision `b06a82d` on top of the post-merge ledger commit `f5e1f71` (merge base
`main@075d185`). It changes three files:
- `Compatibility.lean` (+4/−7): `hcast` is deleted in favour of `coe_cyclicTarget_cast`;
  `coe_layerInv` becomes `coe_layerInv_apply` at the declaration and its four call sites; one
  `rw` is reflowed.
- `content.tex`: `def:layer-inv`'s `\lean{}` is renamed.
- The task notes: the `acc1726` merge and revision 2 are recorded, and `status: complete` is kept.

The signatures of `layerInv_inf`/`layerInv_res` and the statement of the renamed lemma are
byte-unchanged. The worker did not touch `SUMMARY.md`, the baseline or `annotations.json`.

**Gate.** The reviewer re-ran it in full on `b06a82d`: `LOCAL-CFT GATE PASS`.
- Census 8 ≤ baseline 8; the dashboard is fresh and agrees (8); the aggregator is OK.
- `AXIOM SWEEP PASS — 724 project decls scanned, 8 use sorryAx`, the same count as at `acc1726`,
  since `hcast` was a local `have`, not a declaration.
- Anchoring and naming are OK. There are 8 own-module notices, all `declaration uses 'sorry'`
  (InvariantMap.Basic 1, Reciprocity 7), none in `Compatibility`.
- `generate.py` leaves `SUMMARY.md` byte-identical, and the worktree is clean.

A scratch `#print axioms`, run from `/tmp` with the worktree untouched, gives `[propext,
Classical.choice, Quot.sound]` for `LocalField.layerInv`, `coe_layerInv_apply`, `layerInv_inf` and
`layerInv_res`. `#check LocalField.coe_layerInv` fails (unknown identifier), so this is a true
rename with no stray alias.

**Checks.**
- Faithfulness: PASS. Re-checked against CFT_clean's `FormationModule` fields (`Axioms.lean`):
  `layerInv_inf`/`layerInv_res` are `inf_square`/`res_square` verbatim, at `A := unitsRep K`,
  `inv := layerInv K` and `index_ne_zero := layerIndex_ne_zero K`. The normality instances, the
  domain of `x` and the `layerIndex_mul hWV hVU ▸` cast are all the same. `coe_layerInv_apply` is
  the `rfl` unfolding of `def:layer-inv`. The three `\leanok` marks stand.
- Stack and copying: PASS. Only CFT_clean's profinite layer stack is used, with no kbuzzard or
  Lubin–Tate text.
- Genuineness: PASS. Both proofs are transports along `layerCohH2UnitsIso_{inf,res}` combined
  with `inv_{inf,res}`; nothing is assumed.
- Quality: PASS. Both fixes were applied verbatim:
  - `coe_cyclicTarget_cast` (CFT_clean `AxiomsSubstrate.lean:548`) has exactly `hcast`'s type;
  - the new name follows `coe_<e>_apply`, and no stale `coe_layerInv` remains in Lean or the
    blueprint (only in historical ledger text);
  - the longest line is 99 characters, counted in codepoints (`awk` counts bytes and
    over-reports on `≤`/`ℚ`);
  - `Compatibility` has no `erw`, `set_option`, `change` or flag, and the docstring is present.

**Ledger housekeeping (reviewer, no debt delta).** The reviewer audited every live soft site
against `annotations.json`, using the generator's `RE_CHANGE` + `nearest_decl`. Three lcft-52 keys
were stale: `InvariantMap.Order::change::NormalBasisLatticeBound.{mul_sub_mem,
inv_mem_normalBasisUnits, exists_normalBasisUnits_limit}`. They were written at `118e2a5`, when
those declarations still mixed `change` and `convert`. `1ec9460` then retired the `change`s, leaving
four `convert … using 1` closers, so the keys matched no live site.
- The three keys are re-keyed `::change::` → `::convert::`; the values are unchanged apart from a
  re-key note.
- After the re-key there are 20 sites under 15 keys, no unannotated site, no orphan key, and 4
  `removable:false` sites. The mirror's "4 annotated not-removable" now holds at key level.
- `SUMMARY.md` is unaffected, because `generate.py` reads annotations only for
  `respectTransparency`.

**Lesson:** when a revision retires a `change` but leaves a `convert` in the same declaration,
re-key its annotation; the key must name the live marker. Re-run the site↔key audit whenever the
mirror's not-removable count is copied forward.

**Merge note.** `main` moved to `0123037` (lcft-93) after `acc1726`. A read-only
`git merge-tree --write-tree` shows that `Compatibility.lean` and `content.tex` merge cleanly. The
only conflicts are in this ledger, `SUMMARY.md` and `scripts/.sorry-baseline` (main 7, branch 8).
The merge is semantically clean too:
- lcft-93 only adds declarations and fills three sorries (`InvariantMap.Basic` 1, `Reciprocity`
  2; census 10 → 7 on `main`), and it changes no existing signature;
- nothing on `main` references `coe_layerInv*`;
- `FormationModule.lean` uses `layerInv_inf`/`layerInv_res` by their unchanged names.

Resolving the merge:
- expect census 5 (Reciprocity 5) and set the baseline to 5;
- regenerate `SUMMARY.md` rather than hand-merging it;
- in this ledger, keep both sides' log entries (lcft-93's first, then lcft-72's) and re-sync the
  mirror;
- soft 20 and strict 0 hold on both sides; `annotations.json` merges cleanly, since `main` has not
  touched it since `075d185`.

**Debt added:** none (strict 0, soft 0, unscanned 0). **Removed:** the unscanned lcft-72 item (the
`hcast` duplicate and the non-standard name). **Net delta vs `main@075d185`:** strict 0 → 0, soft
20 → 20; the unscanned item was opened and closed within lcft-72, so net 0. **Frontier:** 10 → 8
(−2, Compatibility 2 → 0). `annotations.json`: 3 keys re-keyed as housekeeping, net 0 keys vs
`main`.

### 2026-10-31 — task lcft-72-layer-inv-squares (worker merge of `main` through lcft-93)

**Scope.** The orchestrator's merge of the approved branch `fa84d57` into `main` failed on textual
conflicts, because lcft-93 had landed (`main@0123037`, census 7). The worker merged `main` into the
branch. Textual conflicts were only in `TechDebt.md` (mirror header, open debt items, ledger), the
generated `dashboard/SUMMARY.md` and `scripts/.sorry-baseline` (main 7, branch 8). Resolution, as
the revision-2 merge note asks:
- the baseline is set to the merged census, 5;
- `SUMMARY.md` is regenerated, not hand-merged;
- both ledger sides are kept (lcft-93's entries first, then lcft-72's), the open-items list keeps
  both retired items (lcft-93's first, the more recent retirement), and the mirror is re-synced on
  the merged tree. A line-multiset check against both parents shows that only the two superseded
  mirror headers and frontier rows, and the rewritten open-items header, were dropped.

There was no Lean or blueprint conflict. `Compatibility.lean` is byte-identical to `b06a82d`.
`content.tex` auto-merged, because lcft-93's `thm:brauer-split`/`thm:brauer-iso` and lcft-72's
`def:layer-inv`/`thm:layer-inv-inf`/`thm:layer-inv-res` are disjoint. `annotations.json` is the
branch's, since `main` has not touched it since `075d185`. The site↔key audit (generator's
`RE_CHANGE` + `nearest_decl`), re-run on the merged tree, finds 20 soft sites under 15 keys, no
unannotated site, no orphan key, and 4 `removable:false` sites.

**Gate.** The worker ran it in full on the merged tree: `LOCAL-CFT GATE PASS`.
- Build green; census 5 ≤ baseline 5; the dashboard is fresh and agrees (5); aggregator OK.
- `AXIOM SWEEP PASS — 751 project decls scanned, 5 use sorryAx`, i.e. only the five sorried
  `Reciprocity` declarations themselves.
- Anchoring and naming OK. There are 5 own-module notices, all `declaration uses 'sorry'`
  (`Reciprocity`).

A scratch `#print axioms` on the merged tree gives `[propext, Classical.choice, Quot.sound]` for
`LocalField.layerInv`, `coe_layerInv_apply`, `layerInv_inf`, `layerInv_res`, `inv_inf` and
`inv_res`. **Coordination note:** it also gives the same for `LocalField.formationModule` and
`LocalField.isClassFormation`, so lcft-80's certification of `def:local-formation-module` and
`thm:is-class-formation` is now unblocked. That is left to lcft-80, which owns those nodes.

**Debt added:** none. **Removed:** none. **Net delta vs `main@0123037`:** strict 0 → 0, soft
20 → 20. **Frontier:** 7 → 5 (−2, Compatibility 2 → 0). `annotations.json`: net 0 keys vs `main`.

### 2026-10-31 — task lcft-72-layer-inv-squares (post-merge re-review of `0a4130c`; verdict request_changes)

**Scope.** This review covers the worker's merge commit `0a4130c` and, following the `acc1726`
lesson, the whole lcft-72 contribution against `main`, not only the merge delta. The merge's
parents are the approved branch `fa84d57` and `main@0123037` (through lcft-93). Against `main`, the
branch changes:
- `Compatibility.lean` (+100/−4): the `rfl` lemma `coe_layerInv_apply` and the proofs of
  `layerInv_inf`/`layerInv_res`;
- `content.tex`: `\leanok` on `def:layer-inv`, `thm:layer-inv-inf` and `thm:layer-inv-res`, with
  their proof environments;
- `SUMMARY.md`, baseline 7 → 5, and the task file;
- this ledger and `annotations.json` (the reviewer's earlier `::change::` → `::convert::` re-key).

**Merge verification.**
- `Compatibility.lean` is byte-identical to `b06a82d`, and `annotations.json` to the branch side
  `fa84d57`.
- One correction to the worker's note that `annotations.json` was "untouched on main since
  `075d185`": two `main` commits did touch it. lcft-93's ledger commit `61a1731` added two transient
  keys, and its revision `f184a36` deleted them. The net change on `main` is zero, so taking the
  branch's file is correct.
- Against `main`, `content.tex` carries only the lcft-72 node edits.
- For this ledger, a line-multiset check against both parents and the merge base `075d185` shows
  that only the superseded mirror headers, frontier rows and open-items header were dropped (15
  lines from the branch, 9 from `main`). No base line kept by both sides was lost.

**Gate.** The reviewer re-ran it in full on `0a4130c`: `LOCAL-CFT GATE PASS`.
- Census 5 ≤ baseline 5; the dashboard is fresh and agrees (5); the aggregator is OK.
- `AXIOM SWEEP PASS — 751 project decls scanned, 5 use sorryAx`. All five are the sorried
  `Reciprocity` declarations.
- Anchoring and naming are OK. There are 5 own-module notices, all `declaration uses 'sorry'`
  (`Reciprocity`), none in `Compatibility`.

**Axioms and environment.**
- A scratch `#print axioms`, run from `/tmp`, gives `[propext, Classical.choice, Quot.sound]` for
  `LocalField.layerInv`, `coe_layerInv_apply`, `layerInv_inf`, `layerInv_res`, `inv_inf`,
  `inv_res`, `formationModule` and `isClassFormation`.
- So lcft-80's certification of `formationModule`/`isClassFormation` is unblocked. That is
  lcft-80's to do.
- Lake reports "local changes" in the Mathlib checkout. They are deleted non-Lean files only: no
  `.lean` file is modified, and the checkout is at the manifest rev `b5d0cc06`.

**Checks.**
- Faithfulness: PASS. Re-checked against `FormationModule` (`Axioms.lean:113–147`):
  - `layerInv_inf`/`layerInv_res` are `inf_square`/`res_square` verbatim, at
    `A := unitsRep K`, `inv := layerInv K` and `index_ne_zero := layerIndex_ne_zero K`, and their
    signatures are unchanged from the scaffold;
  - `coe_layerInv_apply` is the `rfl` unfolding of `def:layer-inv`;
  - the proof-level `\uses{thm:extension-valuation-unique, thm:layer-index}` resolve to
    `valuativeRel_eq_valuativeRelOfFinite` and `layerIndex_eq_finrank`, which the proof uses.
- Stack, copying, genuineness: PASS. Both proofs are transports along
  `layerCohH2UnitsIso_{inf,res}` combined with `inv_{inf,res}`, and nothing is assumed.
- Quality: FAIL, on one point.
  - The `have : IsScalarTower K F_U F_V` in `layerInv_res` (L297–298) is dead, because
    `IsScalarTower.of_algHom` already supplies it; see the open item at the top of this file.
  - The fix is a two-line deletion, reviewer-verified under the lakefile options: no warnings, still
    axiom-clean, and heartbeats 171,119 → 164,213.

**How it was found.** The reviewer ablated all 33 instance-setup statements of the two proofs, one
at a time. Two harness pitfalls turned up, and both are now in Part II:
- plain `lake env lean` ignores `[leanOptions]`, so an unmodified copy of
  `Foundations/Layers.lean` fails without `-DmaxSynthPendingDepth=3`;
- parallel `lake env` runs can fail spuriously, with `rc=1` and no Lean error.

The same dead restatement sits at six sites outside lcft-72: three in `Foundations.Layers`, one in
`Reciprocity`, and two at statement level in `InvariantMap.Basic`. They are recorded as a Part IV
repo-internal follow-up and **not** requested here, because they belong to other tasks'
declarations.

**Lessons.**
- Over `K`, the `fixedFieldAlgebra` towers come for free. Only towers whose algebra structures are
  all local need to be stated.
- Ablate long instance telescopes, compiling with the lakefile options, before approving them.

**Debt added:** none scanned (strict 0, soft 0). Unscanned: +1 open item (the dead `have`), sent
back. The six non-lcft-72 sites already exist on `main`; this review only *records* them.
**Removed:** none. **Net delta vs `main@0123037`:** strict 0 → 0, soft 20 → 20. **Frontier:** 7 → 5
(−2, Compatibility 2 → 0). `annotations.json`: unchanged (net 0 keys vs `main`). A dead `have` is
not a scanned marker, so it gets no key.

### 2026-10-31 — task lcft-72-layer-inv-squares (revision 3 + worker merge of `main` through lcft-92)

**Scope.** Revision 3 `c20a79c` applies the post-merge re-review's single item verbatim: the dead
two-line `have : IsScalarTower K F_U F_V := .of_algebraMap_eq fun _ => rfl` in
`LocalField.layerInv_res` is deleted, and nothing else (the `IsScalarTower F_U F_V F_W` `have`
stays). Signatures, `content.tex` and `annotations.json` are unchanged. On the pre-merge tree the
census stays 5 (baseline 5) and the regenerated `SUMMARY.md` is byte-identical. `#count_heartbeats`
in a scratch copy (lakefile options, unmodified copy as control): `layerInv_res` 170,740 → 163,825;
`layerInv_inf` 117,454, unchanged. Gate on `c20a79c`: `LOCAL-CFT GATE PASS` (751 decls swept, 5 use
`sorryAx`).

`main` had moved to `5686b7f` (lcft-92, census 6), so the worker merged it into the branch, as the
re-review asks. Textual conflicts were only in `TechDebt.md` (mirror header, ledger), the generated
`dashboard/SUMMARY.md` and `scripts/.sorry-baseline` (main 6, branch 5). Resolution:
- the baseline is set to the merged census, 4;
- `SUMMARY.md` is regenerated, not hand-merged; it is exactly the union of both sides' row changes;
- both ledger sides are kept (lcft-92's entries first, then lcft-72's), and the mirror is re-synced
  on the merged tree. A line-multiset check against both parents and the merge base shows that
  of the lines either side added, only the two superseded mirror headers and frontier rows were
  dropped; every base line missing from one parent is an edit made by the other side.

There was no Lean or blueprint conflict. `Compatibility.lean` is `c20a79c`'s and `Reciprocity.lean`
is `main`'s. `content.tex` auto-merged, because lcft-92's `thm:local-reciprocity-unramified` and
lcft-72's `def:layer-inv`/`thm:layer-inv-inf`/`thm:layer-inv-res` are disjoint. `annotations.json`
is the branch's: no commit in `0123037..main` touches it. The site↔key audit, re-run on the merged
tree, finds 20 soft sites under 15 keys, no unannotated site, no orphan key, and 3
`removable:false` keys covering 4 sites. **Line drift, for the reviewer:** the Part IV follow-up's
`Reciprocity.lean` site (`brauerLayerInv_inflationMap`) is L487 on the merged tree (L274 before
lcft-92's insertion above it).

**Gate.** The worker ran it in full on the merged tree: `LOCAL-CFT GATE PASS`.
- Build green; census 4 ≤ baseline 4; the dashboard is fresh and agrees (4); aggregator OK.
- `AXIOM SWEEP PASS — 758 project decls scanned, 4 use sorryAx`, i.e. only the four sorried
  `Reciprocity` declarations themselves.
- Anchoring and naming OK. There are 4 own-module notices, all `declaration uses 'sorry'`
  (`Reciprocity`); none in `Compatibility`.

A scratch `#print axioms` on the merged tree gives `[propext, Classical.choice, Quot.sound]` for
`LocalField.layerInv`, `coe_layerInv_apply`, `layerInv_inf`, `layerInv_res`, `inv_inf`, `inv_res`,
`formationModule` and `isClassFormation`.

**Debt added:** none. **Removed:** the unscanned lcft-72 dead-`have` item (2 lines), pending the
reviewer's confirmation. **Net delta vs `main@5686b7f`:** strict 0 → 0, soft 20 → 20.
**Frontier:** 6 → 4 (−2, Compatibility 2 → 0). `annotations.json`: net 0 keys vs `main`.

### 2026-10-31 — task lcft-72-layer-inv-squares (post-merge re-review of `19be492`; verdict request_changes)

**Scope.** The head `19be492` is the worker's merge of `main@5686b7f` (through lcft-92) into
revision 3 `c20a79c`. Following the `acc1726` lesson, the reviewer re-read the whole lcft-72
contribution against `main`, not only the delta. Against `main`, the branch changes:
- `Compatibility.lean` (+98/−4): `coe_layerInv_apply` and the proofs of
  `layerInv_inf`/`layerInv_res`;
- `content.tex`: `\leanok` on `def:layer-inv`, `thm:layer-inv-inf` and `thm:layer-inv-res`, two
  proof environments, and `def:layer-inv`'s `\lean{}` list;
- `SUMMARY.md`, the baseline (6 → 4) and the task file;
- this ledger and `annotations.json` (the reviewer's earlier `::change::` → `::convert::` re-key of
  three keys; net 0 keys).

**Revision 3.** `git show c20a79c` deletes exactly the two requested lines
(`have : IsScalarTower K F_U F_V`) and changes nothing else in Lean. The signatures are unchanged.

**Merge verification.**
- The parents are `c20a79c` and `main@5686b7f`.
- At the head, `Compatibility.lean` equals `c20a79c`'s and `Reciprocity.lean` equals `main`'s
  (both diffs empty). Of the `.lean` files, only `Compatibility.lean` differs from `main`.
- `content.tex`: the delta from `c20a79c` to the head is exactly lcft-92's
  `thm:local-reciprocity-unramified` hunk. Against `main`, only the three lcft-72 nodes differ.
- `annotations.json` equals `c20a79c`'s. `git log 0123037..main -- dashboard/annotations.json` is
  empty, so the worker's note is right this time.
- This ledger: a line-multiset check against both parents and the merge base `0123037` shows
  that, of the lines either side added, only the superseded mirror headers and frontier rows were
  dropped (11 lines from the branch, 10 from `main`). No base line kept by both parents was lost.
  The new lines are the worker's merge entry and the re-synced header.
- Baseline 4 = census 4.

**Gate.** The reviewer re-ran it in full on `19be492`: `LOCAL-CFT GATE PASS`.
- Build green (5163 jobs); census 4 ≤ baseline 4; the dashboard is fresh and agrees (4);
  aggregator OK.
- `AXIOM SWEEP PASS — 758 project decls scanned, 4 use sorryAx`. All four are the sorried
  `Reciprocity` declarations.
- Anchoring and naming OK. There are 4 own-module notices, all `declaration uses 'sorry'`
  (`Reciprocity` L47, L59, L640, L645), none in `Compatibility`.
- `generate.py` leaves `SUMMARY.md` byte-identical, and the worktree is clean.

**Axioms.** A scratch `#print axioms`, run from `/tmp`, gives `[propext, Classical.choice,
Quot.sound]` for:
- `LocalField.layerInv`, `coe_layerInv_apply`, `layerInv_inf`, `layerInv_res`, `inv_inf` and
  `inv_res`;
- `SeparableClosure.layerCohH2UnitsIso_inf`/`_res` and `layerIndex_eq_finrank`;
- `LocalField.valuativeRel_eq_valuativeRelOfFinite`, `formationModule` and `isClassFormation`.

`#check LocalField.coe_layerInv` fails (unknown identifier). The three `\leanok` marks stand.

**Checks.**
- Faithfulness: PASS. Re-checked against `FormationModule` (`Axioms.lean:113–147`):
  - `layerInv_inf`/`layerInv_res` are `inf_square`/`res_square` verbatim, at `A := unitsRep K`,
    `inv := layerInv K` and `index_ne_zero := layerIndex_ne_zero K`. Binders, normality instances,
    the domain of `x` and the `layerIndex_mul hWV hVU ▸` cast are all identical.
  - The consumer `LocalField.formationModule` (`FormationModule.lean:33–38`) plugs them into
    those fields directly.
  - `coe_layerInv_apply`'s instance telescope is textually identical to `layerInv`'s, and the
    lemma is `rfl`.
  - The blueprint node texts match the Lean types. All ten `\uses` labels resolve, each defined
    once.
- Stack and copying: PASS.
- Genuineness: PASS. The proofs are transports along `layerCohH2UnitsIso_{inf,res}` (lcft-17,
  which are real commuting-square proofs) combined with `inv_{inf,res}` (lcft-70/71). `hRV` is the
  uniqueness theorem applied to `ValuativeExtension.trans`. Nothing is assumed.
- Quality: FAIL, on one point. The positional `@ValuativeExtension F_U F_V _ _ _ R _` ascription
  in `layerInv_res` (L325–333) is fragile and unnecessary. The open item at the top of this file
  gives the verified 4-line replacement. Everything else is at the bar:
  - no `erw`, `set_option`, flag, `change` or `convert` in `Compatibility`;
  - the longest line is 99 codepoints, with no trailing whitespace;
  - all four public declarations have docstrings;
  - an unmodified control copy compiles with no warnings under the lakefile options.

**Measurements** (sequential scratch compiles with the lakefile options).
- The control copy gives rc 0 and no output.
- `#count_heartbeats`: `coe_layerInv_apply` 37,220; `layerInv_inf` 117,305; `layerInv_res`
  163,650 (171,119 before revision 3).
- The fix compiles (rc 0) at 160,978 and is axiom-clean.
- A negative control (`← hRV`) fails with the rewrite error.
- `rwa` alone, with the `@` kept, also compiles, but the ascription is the point.

**Harness notes.**
- On this Mathlib pin the command is `#count_heartbeats in`, with the `#`; plain
  `count_heartbeats in` is a parse error. In a `module` scratch file, add
  `import Mathlib.Util.CountHeartbeats` after the `public import`.
- The tool shell is `/bin/sh`, so `${PIPESTATUS[0]}` gives "Bad substitution". Wrap the command in
  `bash -c`.

**Lessons.**
- `letI` in a lemma's statement inlines its value, so the lemma's type already pins the
  structure. `have h := lemma args` therefore beats an `@`-ascription (Part II, new bullet). This
  supersedes the `acc1726` entry's advice to "state the class with `@`".
- Measure every reasonable alternative before calling a shape "the right shape" in the ledger.
  The `acc1726` entry tried only `▸`, not the ascription-free form.

**Convergence note.** This review re-audited the whole lcft-72 contribution, and the single open
item is the only one outstanding. The next re-review only needs to check the 7 → 4-line patch in
`layerInv_res` and any merge.

**Debt added:** none scanned (strict 0, soft 0). Unscanned: +1 open item (the `@ValuativeExtension`
ascription), sent back. **Removed:** the unscanned dead-`have` item, now reviewer-confirmed.
**Net delta vs `main@5686b7f`:** strict 0 → 0, soft 20 → 20. **Frontier:** 6 → 4 (−2,
Compatibility 2 → 0). `annotations.json`: unchanged (net 0 keys vs `main`; no scanned marker was
touched).

### 2026-10-31 — task lcft-72-layer-inv-squares (re-review of revision 4 `709d3a1`; verdict approve)

**Scope.** The head `709d3a1` is revision 4, on top of the reviewer's ledger commit `a92fd5f` and
the worker's merge `19be492` of `main@5686b7f`. `main` has not moved: `main@5686b7f` is an
ancestor of the head, so the merge is a fast-forward. The `19be492` convergence note named one
outstanding item. The reviewer checked that patch, re-ran the whole gate, and re-checked the
contribution's statements against `main`.
- `git diff a92fd5f 709d3a1` touches only `Compatibility.lean` (the 7 → 4-line block in
  `layerInv_res`, now L325–330) and the task file (the Revision 4 note). The worker left the
  signatures, `content.tex`, `annotations.json`, the baseline and this ledger untouched.
- Against `main`, the branch still changes exactly `Compatibility.lean`, `content.tex` (the three
  lcft-72 nodes), `SUMMARY.md`, the baseline (6 → 4), the task file, this ledger and
  `annotations.json` (the earlier re-key of three keys; net 0 keys).

**Gate.** Re-run in full on `709d3a1`, detached because it outlasts the 600 s tool limit:
`LOCAL-CFT GATE PASS`, exit 0.
- Build green (5163 jobs); census 4 ≤ baseline 4; the dashboard is fresh and agrees (4);
  aggregator OK.
- `AXIOM SWEEP PASS — 758 project decls scanned, 4 use sorryAx`: the four sorried `Reciprocity`
  declarations.
- Anchoring and naming OK. 4 own-module notices, all `declaration uses 'sorry'` (`Reciprocity`
  L47, L59, L640, L645); none in `Compatibility`.
- `generate.py` leaves `SUMMARY.md` byte-identical and the worktree clean.

**Patch verification** (scratch copies in `/tmp`, lakefile options, run sequentially).
- The HEAD copy of `Compatibility.lean` compiles with rc 0 and no warnings. `#print axioms` gives
  `[propext, Classical.choice, Quot.sound]` for `layerInv`, `coe_layerInv_apply`,
  `layerInv_inf`, `layerInv_res`, `inv_inf` and `inv_res`. Against the built tree it gives the
  same for `formationModule` and `isClassFormation`.
- Negative control: replacing `rwa [hRV] at h` by `exact h` fails at L330 with a type mismatch
  (`h : @ValuativeExtension … (valuativeRelOfFinite F_U F_V) …` against the ambient
  `valuativeRelOfFinite K F_V`). So the scratch elaborates the block, and the rewrite is
  load-bearing.
- `#count_heartbeats`, HEAD against a same-session control copy of `a92fd5f`: `layerInv_res`
  160,422 against 163,650 (−3,228); `layerInv_inf` 117,305 and `coe_layerInv_apply` 37,220 in
  both. The control reproduces the `19be492` entry's 163,650 exactly. The worker's own pair
  (163,825 → 160,596) agrees within the drift noted in Part II.

**Checks.**
- Faithfulness: PASS. `layerInv_inf`/`layerInv_res` remain `FormationModule.inf_square`/
  `res_square` verbatim (`Axioms.lean:113–147`) at `A := unitsRep K`, `inv := layerInv K` and
  `index_ne_zero := layerIndex_ne_zero K`. `formationModule` uses them directly as those fields,
  so the kernel checks the shape. `coe_layerInv_apply` is unchanged and `rfl`. The blueprint is
  unchanged since the last review. The proof `\uses` of `thm:layer-inv-res` name the nodes that
  anchor `valuativeRel_eq_valuativeRelOfFinite` (`thm:extension-valuation-unique`) and
  `layerIndex_eq_finrank` (`thm:layer-index`).
- Stack and copying: PASS. Only the profinite layer API is used; no kbuzzard text, no Lubin–Tate.
- Genuineness: PASS. The proofs are transports along `layerCohH2UnitsIso_{inf,res}` combined with
  `inv_{inf,res}`. `hRV` is the uniqueness theorem applied to `ValuativeExtension.trans`. Nothing
  is assumed.
- Quality: PASS. The ascription is gone. `Compatibility.lean` has no `erw`, `set_option`, flag,
  seam, `change`, `convert` or `simp`. The longest line is 99 codepoints, there is no trailing
  whitespace, and every public declaration has a docstring.
- Task file: valid YAML, `status: complete`. The Revision 4 note matches the diff and the
  measurements.

**Annotation audit** (the generator's `RE_CHANGE` + `nearest_decl` + `load_annotations`, on
`709d3a1`): 20 soft sites under 15 keys, no unannotated site, no orphan key, 3 `removable:false`
keys covering 4 sites, no site in `Compatibility`. `annotations.json` needs no change.

**Harness notes.**
- `#count_heartbeats in` must go *before* the declaration's docstring. Placed between the
  docstring and `theorem`, it is a parse error, because a doc comment must be followed by the
  declaration itself.
- Here, scratch compiles started after the gate's axiom sweep had begun did not disturb it (the
  sweep passed). Still run the scratch compiles one after another, never in parallel with each
  other: concurrent `lake env` start-ups can collide (Part II, parallel `lake env` runs).

**Lesson.** The convergence note worked. The `19be492` entry pinned the single outstanding item
together with its verified replacement and a negative control, and this round closed it without
new findings. Keep writing the replacement *and* its negative control into the open item, so the
next review is a check, not a search.

**Debt added:** none (strict 0, soft 0, unscanned 0). **Removed:** the unscanned
`@ValuativeExtension`-ascription item (retired in `709d3a1`, reviewer-confirmed). **Net delta vs
`main@5686b7f`:** strict 0 → 0, soft 20 → 20. Every unscanned item opened during lcft-72 is now
retired; the not-requested fixed-field-telescope design follow-up stays open. **Frontier:** 6 → 4
(−2, Compatibility 2 → 0). `annotations.json`: unchanged (net 0 keys vs `main`).

---

### 2026-10-31 — task lcft-80-formation-module (review of `7b44d1c`; verdict approve)

**Scope.** There is one worker commit, `7b44d1c`, directly on `main@f8fa7ff`; the merge base is
`main`, and `main` has not moved. This is a certification task. Node 7 (`LocalField.formationModule`,
`LocalField.isClassFormation`) had no sorries of its own at filing, and both of its dependencies
(lcft-60, lcft-72) have landed and are `complete`.
- `git diff origin/main...HEAD` touches three files:
  - `blueprint/src/content.tex` (+6): `\leanok` on `def:local-formation-module`, and `\leanok` on
    `thm:is-class-formation` plus a new one-line proof environment that also carries `\leanok`;
  - `blueprint/src/macros/common.tex` (+1): `\newcommand{\Tr}{\operatorname{Tr}}`;
  - the task file: `status: complete` and the notes.
- No Lean file changes, and neither do `SUMMARY.md`, the baseline or `annotations.json`.
  `FormationModule.lean` is unchanged since the lcft-01 scaffold `60ae535`.
- The worker reports that the blueprint edits were already in the worktree, uncommitted, when its
  session started. It checked and committed them, so they were reviewed like any other diff.

**Gate.** Re-run in full on `7b44d1c`, detached because it outlasts the 600 s tool limit:
`LOCAL-CFT GATE PASS`. The sweep alone took about 11 minutes, in line with the worker's 680 s.
- Build green (5163 jobs); census 4 ≤ baseline 4; the dashboard is fresh and agrees (4);
  aggregator OK.
- `AXIOM SWEEP PASS — 758 project decls scanned, 4 use sorryAx`: the four sorried `Reciprocity`
  declarations (node 8, lcft-90/94).
- Anchoring and naming OK. 4 own-module notices, all `declaration uses 'sorry'` (`Reciprocity`
  L47, L59, L640, L645).
- `generate.py` leaves `SUMMARY.md` byte-identical and the worktree clean.

**Independent axiom check.** A scratch file in `/tmp`, run with `lake env lean` from the
worktree, applies `Lean.collectAxioms` to each constant (rc 0). Every constant below gets
`[propext, Classical.choice, Quot.sound]`:
- the two node-7 declarations, `formationModule` and `isClassFormation`;
- the spine they assemble: `layerInv`, `layerInv_inf`, `layerInv_res`, `inv`, `inv_inf`, `inv_res`,
  `invUnramified` and `SeparableClosure.{unitsRep, layerCohH2UnitsIso, layerIndex_ne_zero,
  isZero_layerCohH1_unitsRep}`;
- the two hard nodes: `range_inf_unramifiedOfDegree_eq` (every class is split by an unramified
  extension) and `IsUnramified.tateTrivial_integerUnits` (units are cohomologically trivial).

The same file shows that the instance on `Gal(SeparableClosure ℚ/ℚ)` is
`krullTopology ℚ (SeparableClosure ℚ)`, by `rfl`. So `OpenSubgroup G_K` is the profinite notion
that `FormationModule` quantifies over.

Non-vacuity: Mathlib has `instance : IsNonarchimedeanLocalField ℚ_[p]`
(`Mathlib/NumberTheory/Padics/LocalField.lean:25`). The reviewer did not compile the instantiation
at `ℚ_[p]`. That module has no prebuilt `.olean` in the shared CFT_clean tree, and building it
would write outside the worktree.

**Blueprint build.** Copies of `blueprint/src` in `/tmp`, built with
`latexmk -pdf -interaction=nonstopmode -halt-on-error print.tex`:
- `main@f8fa7ff`: exit 12, `! Undefined control sequence.` at `l.1272 …$x\mapsto\Tr`, and no PDF.
  That line is in lcft-52's proof of `thm:exists-tateTrivial-units-subgroup` (L1272–1274),
  introduced in `17a71f6`; `main` has taken 39 merges since.
- `7b44d1c`: exit 0, PDF written. The final-pass `print.log` has no undefined control sequence
  and no undefined reference, only the cosmetic `OMS/cmtt` font-shape substitutions. Because
  `macros/print.tex` turns every `\uses{}` label into an invisible `\ref`, this also validates
  every DAG edge.
- Nothing else defines `\Tr`: no package loaded by `print.tex` or `web.tex` provides it, so the
  `\newcommand` cannot clash. `web.tex` inputs the same `macros/common.tex`. The web (plasTeX)
  build was not run, because `plastex` and `leanblueprint` are not installed on this box.

**Checks.**
- Faithfulness: PASS. No Lean statement changed.
  - `formationModule : FormationModule (SeparableClosure.unitsRep K)` fills the five fields of
    CFT_clean's `FormationModule` (`Axioms.lean:113–147`). The fillers are exactly the `\uses{}`
    of `def:local-formation-module`, over `unitsRep K` (`def:units-rep`):

    | field | filled by | node |
    |---|---|---|
    | `inv` | `layerInv K` | `def:layer-inv` |
    | `index_ne_zero` | `layerIndex_ne_zero K` | `thm:layer-index` |
    | `h1_trivial` | `isZero_layerCohH1_unitsRep K` | `thm:layer-h1-zero` |
    | `inf_square` | `layerInv_inf K` | `thm:layer-inv-inf` |
    | `res_square` | `layerInv_res K` | `thm:layer-inv-res` |

    Every used node is `\leanok`.
  - `isClassFormation := ⟨formationModule K⟩` has type `IsClassFormation (unitsRep K)`, which
    unfolds to `Nonempty (FormationModule …)`. That is the node's "`(G_K, (Kˢᵉᵖ)ˣ)` is a class
    formation", and the new proof sentence says exactly that.
- `\leanok` conventions: PASS.
  - None of the 38 definitions in `content.tex` has a proof environment, so the statement-only
    `\leanok` on `def:local-formation-module` is consistent.
  - A theorem or corollary may carry `\leanok` on the statement alone (13 existing nodes do) or
    on a proof as well. The worker's new proof environment is accurate either way.
- Stack: PASS. The node uses CFT_clean's profinite `FormationModule`/`IsClassFormation` over
  `layerCohH2`/`layerCohH1`/`layerInf`/`layerRes`/`cyclicIncl`/`cyclicMul`/`layerIndex`. Mathlib's
  finite-`G` Tate cohomology does not appear.
- Copying: PASS. The diff has no code, only a one-line blueprint proof and a macro.
- Genuineness: PASS (see the axiom check above). The assembly adds no hypothesis: the fields are
  the dependency theorems applied as they are, and the kernel checks their shapes.
- Quality: PASS.
  - `FormationModule.lean` is unchanged. It has a module docstring, docstrings on both public
    declarations and the `-- blueprint:` comments. Its longest line is 98 characters, it has no
    trailing whitespace and it carries no debt marker.
  - `git diff --check` is clean. The `\Tr` macro follows the file's `\operatorname` style
    (`\Nm`, `\Frob`, `\inv`).
- Scope: the macro lies outside node 7. It is accepted: it is one line, it repairs a real build
  break that the worker found while certifying, and the task notes record it.
- Task file: valid YAML, `status: complete`. The notes match the diff and the reviewer's
  measurements.

**Annotation audit** (the generator's `RE_CHANGE` + `nearest_decl` + `load_annotations`, on
`7b44d1c`): 20 soft sites under 15 keys, no unannotated site, no orphan key, and 3
`removable:false` keys covering 4 sites. There is no strict marker anywhere and no site in
`FormationModule`. `annotations.json` needs no change.

**Lesson.** No gate step compiles the blueprint: `blueprint_anchor.py` only matches `\lean{}`
names against sorried declarations. An undefined macro therefore reached `main` in lcft-52 and
survived 39 merges and every review in between. Two changes follow:
- Part I §3 now asks the reviewer to build the PDF from a `/tmp` copy whenever `blueprint/src/`
  changes (about a second here).
- Part IV records the gate follow-up that would make the check mechanical.

A certification task that changes no Lean is still worth a full review. The `\leanok` it adds is
the dashboard-invisible claim, so check it against `#print axioms` on the whole spine, not only
the two assembly declarations.

**Debt added:** none (strict 0, soft 0, unscanned 0). **Removed:** one unscanned item, the broken
PDF blueprint build (`\Tr` undefined since lcft-52). **Net delta vs `main@f8fa7ff`:** strict 0 → 0,
soft 20 → 20. **Frontier:** 4 → 4. The change is 0 because this is a certification and node 7
had no sorries. **Milestone:** node 7 is `\leanok`, and `(G_K, (Kˢᵉᵖ)ˣ)` is a class formation,
axiom-clean. `annotations.json`: unchanged.

### 2026-11-01 — task lcft-90-local-reciprocity (review of `c2983f1`; verdict request_changes)

**Scope.** There is one worker commit, `c2983f1`, directly on `main@8ff8568`; the merge base is
`main`, and `main` has not moved. It proves the two lcft-90 sorries of node 8 and certifies five
nodes. `git diff origin/main...HEAD` touches five files:
- `Reciprocity.lean` (+133/−4): the two proofs and four new sorry-free helpers, each directly
  above its first user. They are `LocalField.localReciprocityMap_apply`,
  `LocalField.mem_universalNormSubgroup_iff`, and `SeparableClosure.coe_layerNorm_quotientUnitsHom`
  and `SeparableClosure.mem_normImage_unitsRep_iff`. The last two sit in a new
  `namespace SeparableClosure` block that repeats `Layers.lean`'s local `G_K` notation; after it,
  `namespace LocalField` is reopened for `localReciprocityMap_eq_one_iff`. No other declaration
  moved or changed (checked on the diff).
- `blueprint/src/content.tex` (+27/−6): `\leanok` on `def:local-reciprocity`,
  `thm:local-reciprocity-dense` (statement and a new proof), `def:universal-norm-subgroup`,
  `thm:local-reciprocity-ker` (statement and an expanded proof) and `def:tate-nakayama-duality`.
  The `\lean{}` lists gain the four helpers.
- `SUMMARY.md` and `.sorry-baseline` (4 → 2), and the task file (`status: complete`, notes).

**Gate.** Re-run in full on `c2983f1`, detached because it outlasts the tool limit:
`LOCAL-CFT GATE PASS`.
- Build green (5163 jobs). `Reciprocity` was replayed from the worker's build with only the two
  lcft-94 notices (`declaration uses 'sorry'`, L765 and L770). Census 2 ≤ baseline 2; the
  dashboard is fresh and agrees (2); aggregator OK.
- `AXIOM SWEEP PASS — 768 project decls scanned, 2 use sorryAx`: `universalNormSubgroup_eq_bot`
  and `localReciprocityMap_injective`, both lcft-94's. Anchoring and naming OK; 2 own-module
  notices.
- An independent fresh compile of a `/tmp` copy of `Reciprocity.lean` with the lakefile options
  gives rc 0 in 21 s, with the same two notices and nothing else. So the replay hides no warning.
- `generate.py` leaves `SUMMARY.md` byte-identical and the worktree clean.

**Independent axiom check.** A scratch file importing the built tree applies
`Lean.collectAxioms` (rc 0). Each constant below gets `[propext, Classical.choice, Quot.sound]`:
- the lcft-90 declarations: `localReciprocityMap`, `localReciprocityMap_apply`,
  `denseRange_localReciprocityMap`, `universalNormSubgroup`, `mem_universalNormSubgroup_iff`,
  `coe_layerNorm_quotientUnitsHom`, `mem_normImage_unitsRep_iff`,
  `localReciprocityMap_eq_one_iff` and `tateNakayamaDuality`;
- the spine underneath: `formationModule`, `isClassFormation`, `layerInv_inf`, `layerInv_res`,
  `SeparableClosure.isZero_layerCohH1_unitsRep`, and the two hard nodes
  `range_inf_unramifiedOfDegree_eq` and `IsUnramified.tateTrivial_integerUnits`;
- the CFT_clean theorems being specialised, `rec_denseRange` and `rec_ker`.

Only the two lcft-94 declarations reach `sorryAx`, so all five new `\leanok`s are earned.

**Blueprint build** (Part I §3). Copies of `blueprint/src` in `/tmp`, built with
`latexmk -pdf -interaction=nonstopmode -halt-on-error print.tex`:
- `c2983f1`: exit 0, 27 pages. The final `print.log` has no undefined control sequence and no
  undefined reference, so every new `\uses{}` and `\ref` label resolves.
- It has 13 warnings, the same kinds and count as `main@8ff8568`: the cosmetic `OMS/cmtt`
  substitutions and hyperref PDF-string tokens.

**Checks.**
- Faithfulness: PASS. Both proved statements are the untouched scaffold, and they match their
  nodes:
  - `DenseRange (localReciprocityMap K)` is "`rec_K(Kˣ)` is dense in `G_Kᵃᵇ`";
  - `localReciprocityMap K x = 1 ↔ x ∈ universalNormSubgroup K` is "`rec_K(x) = 1` iff
    `x ∈ N(K)`", where `universalNormSubgroup` is the `⨅` over finite Galois `L ⊆ Kˢᵉᵖ` of
    `N_{L/K}(Lˣ)`, as in `def:universal-norm-subgroup`.

  The helpers, checked with `#check`:
  - `localReciprocityMap_apply` is the definitional unfolding that `def:local-reciprocity` states;
  - `mem_universalNormSubgroup_iff` is `N(K) = ⋂_U N_{F_U/K}(F_Uˣ)` over open normal `U`;
  - `mem_normImage_unitsRep_iff` is `N_{G_K/U}(C_K^U) ∩ Kˣ = N_{F_U/K}(F_Uˣ)`;
  - `coe_layerNorm_quotientUnitsHom` is `N_{G_K/U}(ι w) = N_{F_U/K}(w)`.

  None of them adds a hypothesis. The `FiniteDimensional`/`IsGalois` facts on `F_U` are derived
  inside the proofs, and the three bridge lemmas hold for any field: `#check` shows that they
  carry no local-field instance (one by `omit`, two by construction).
- Stack: PASS. The proofs use CFT_clean's profinite `recMul`, `rec_denseRange`, `rec_ker`,
  `universalNorms`, `normImage` and `layerNorm` over `formationModule K`. Mathlib's finite-`G`
  Tate cohomology does not appear.
- Copying: PASS. Every step goes through CFT_clean's `FormationModule` API and this repo's
  layer bridge, which kbuzzard/ClassFieldTheory does not have. A grep finds no Lubin–Tate
  anywhere in the tree.
- Genuineness: PASS. Both theorems are honest specialisations of `rec_denseRange` and
  `rec_ker`, which is the intended route. The hard content sits in node 7 and below, re-checked
  axiom-clean above.
- Quality: **FAIL** (two items, sent back).
  1. `mem_universalNormSubgroup_iff` re-builds the witness of
     `SeparableClosure.exists_openNormalSubgroup_coe_eq` inline. The verified replacement is in the
     open-items list at the top. This is the class of lcft-72's `hcast` (which re-proved
     `coe_cyclicTarget_cast`) and lcft-92's `hL`, both sent back. In mitigation, this ledger's own
     Part II note taught the literal; that note is corrected now.
  2. (Minor, blueprint.) The new ker proof cites Krull's correspondence as
     `Theorem~\ref{thm:open-subgroup-fixed-field}`. The correspondence node is `thm:krull-galois`,
     which supplies the converse step (`L = F_{Fix(L)}`, with `Fix(L)` open and normal). Cite both.
     Verified: the patched copy builds with the same 13 warnings.

  Everything else meets the bar. Every public declaration has a docstring and a `-- blueprint:`
  comment, the longest line is 100 characters, and `git diff --check` is clean. There is no
  `change`, `convert`, `erw`, `set_option` or seam, and every `simp` is a `simp only` with an
  explicit list. The names follow Mathlib (`_apply`, `mem_…_iff`, `coe_…`). Two points were not
  requested:
  - The two `SeparableClosure` bridge lemmas belong next to `quotientUnitsHom` in `Layers.lean`
    (Part IV follow-up below). The task protocol puts a helper directly above its user, so the
    placement is accepted.
  - The `congrArg … |>.trans` chain in `coe_layerNorm_quotientUnitsHom` is the pattern this
    ledger recommends for carrier defeqs. Accepted.
- Task file: valid YAML, and the notes match the diff. The worker's performance figures were
  re-measured and hold where they are attributed (Part II, *Reusing CFT_clean's abstract core*):
  `rfl` for `_apply` costs 3.16 s of elaboration and 48 ms of kernel; the 40 s is in the kernel
  check of `toMul_eq_one` against `localReciprocityMap K x = 1` (40.3 s).

**Annotation audit** (on `c2983f1`): 20 soft sites under 15 keys, no unannotated site, no orphan
key, and 3 `removable:false` keys covering 4 sites. No site is in `Reciprocity`.
`annotations.json` needs no change.

**Lessons.**
- A field note that records a *recipe* goes stale once a later task packages the recipe as a
  lemma: lcft-93 packaged the open-normal-subgroup literal as `exists_openNormalSubgroup_coe_eq`
  but left the Part II note quoting the literal. When a contribution packages a technique, update
  the note to name the lemma first and give the recipe only as its body. The `Br(K)` note now
  points at `exists_openNormalSubgroup_coe_eq` and `fixedField_inf`.
- The 40 s kernel cost is not in the `_apply` `rfl` (48 ms) but in matching `toMul_eq_one`
  against the `= 1` statement. An `_apply` lemma proved by `simp only` and used by `rw` is
  therefore the cheap route for every later statement about `rec_K`, lcft-94's two included.

**Debt added:** one unscanned item, the re-built witness (open, sent back). Scanned: none (strict
0, soft 0). **Removed:** none. **Net delta vs `main@8ff8568`:** strict 0 → 0, soft 20 → 20,
unscanned +1 (open). **Frontier:** 4 → 2 (−2, both lcft-90 sorries; the two left are
lcft-94's). `annotations.json`: unchanged.

### 2026-11-01 — task lcft-90-local-reciprocity (re-review of `ff2b416`; verdict approve)

**Scope.** The head `ff2b416` is the worker's revision. It sits on the reviewer's ledger commit
`b2de659`, which sits on the worker's `c2983f1`, on `main@8ff8568`. `main` has not moved, so the
merge is a fast-forward. The `c2983f1` review sent back two items, each with a verified fix.
- `git diff b2de659 ff2b416` touches exactly three files (+8/−6). They are `Reciprocity.lean`
  (the `⇐` branch of `mem_universalNormSubgroup_iff`, 6 → 4 lines, now L85–88), `content.tex`
  (the Krull citation in the proof of `thm:local-reciprocity-ker`, L1717) and the task file (a
  4-line revision note). The worker left the signatures, `annotations.json`, `SUMMARY.md`, the
  baseline and this ledger untouched.
- Against `main`, the branch changes exactly `Reciprocity.lean` (+127/−4), `content.tex`
  (+28/−5), `SUMMARY.md`, the baseline (4 → 2), the task file and this ledger.

**Gate.** Re-run in full on `ff2b416`, detached because it outlasts the tool limit:
`LOCAL-CFT GATE PASS`, exit 0, in 11 min 38 s (log start 01:08:02, last write 01:19:40).
- Build green (5163 jobs). `Reciprocity` was replayed with only the two lcft-94 notices, now at
  L763 and L768 (L765/L770 at `c2983f1`; the file is two lines shorter). Census 2 ≤ baseline 2;
  the dashboard is fresh and agrees (2); aggregator OK.
- `AXIOM SWEEP PASS — 768 project decls scanned, 2 use sorryAx`: `universalNormSubgroup_eq_bot`
  and `localReciprocityMap_injective`, both lcft-94's. Anchoring and naming OK; 2 own-module
  notices.
- `generate.py` leaves `SUMMARY.md` byte-identical and the worktree clean (`index.html` is
  git-ignored).

**Patch verification** (scratch copies in `/tmp`, lakefile options, run one after another and
after the sweep had started).
- The HEAD copy of `Reciprocity.lean` compiles with rc 0 in 21 s, with only the two lcft-94
  notices. `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for:
  - all nine lcft-90 declarations (`localReciprocityMap`, `localReciprocityMap_apply`,
    `denseRange_localReciprocityMap`, `universalNormSubgroup`, `mem_universalNormSubgroup_iff`,
    `coe_layerNorm_quotientUnitsHom`, `mem_normImage_unitsRep_iff`,
    `localReciprocityMap_eq_one_iff` and `tateNakayamaDuality`);
  - `formationModule`, `isClassFormation` and the newly reused
    `exists_openNormalSubgroup_coe_eq`.

  `#check` shows the six theorem signatures unchanged from `c2983f1`.
- Negative control at HEAD: with `← hU` dropped from the `rw`, the copy fails (rc 1) at L88
  (`exact h U`) with a type mismatch, `fixedField ↑U.toOpenSubgroup` against
  `fixedField L.fixingSubgroup`. So the scratch elaborates the branch, and the rewrite is
  load-bearing.

**Blueprint build** (Part I §3). Copies of `blueprint/src` at `ff2b416` and at `main@8ff8568`,
each in its own parent directory, built with
`latexmk -pdf -interaction=nonstopmode -halt-on-error print.tex`:
- both exit 0 with 27 pages;
- neither final `print.log` has an undefined control sequence, reference or citation, so the new
  `\ref{thm:krull-galois}` resolves;
- both have 13 warning lines (`grep -ci warning`), identical up to input-line numbers: the
  cosmetic `OMS/cmtt` substitutions and hyperref PDF-string tokens.

**Checks.**
- Faithfulness: PASS. The revision changes no statement (`#check` above). The new citation is
  right. `thm:krull-galois` (closed subgroups ↔ intermediate fields, normal ↔ Galois, open ↔
  finite) gives the converse step, `L = F_{Fix(L)}` with `Fix(L)` open and normal.
  `thm:open-subgroup-fixed-field` gives the forward step (`F_U` finite, and Galois for normal
  `U`). The whole branch was re-read against its nodes, not just the delta. The two proved
  statements and the four helpers are as recorded at `c2983f1`, and all five `\leanok`s stay
  earned (axioms above).
- Stack, copying: PASS, unchanged. The proofs specialise CFT_clean's `rec_denseRange`
  (`Dense (range (recMul fm))`) and `rec_ker` (`rec fm x = 0 ↔ ↑x ∈ universalNorms A`, with
  `mem_universalNorms` as `∀ U, ↑x ∈ normImage A U`). Neither carries extra hypotheses. A
  grep of the Lean tree and `content.tex` for Lubin–Tate, formal groups and kbuzzard finds only
  the blueprint's own disclaimer (`content.tex` L44, "We never use Lubin--Tate theory").
- Genuineness: PASS. The branch now *uses* `exists_openNormalSubgroup_coe_eq` (axiom-clean)
  instead of re-building it.
- Quality: PASS. Both items were applied verbatim, and the `▸` is gone. `git diff --check` is
  clean, and the longest line is 100 codepoints (L36, pre-existing scaffold). The branch adds no
  `change`, `convert`, `erw`, `set_option` or seam.
- **Correction to the `c2983f1` entry.** It says every `simp` is a `simp only` with an explicit
  list. That is not quite true. `mem_normImage_unitsRep_iff` has one bare `by simp` (L156). It
  closes the side goal `(unitsRepInvariantsEquiv K).symm (ofMul (toMul (unitsRepInvariantsEquiv
  K v))) = v` of the opening `obtain`. It is terminal, so it is within the bar and not requested.
- Task file: valid YAML, `status: complete`; the revision note matches the diff.

**Annotation audit** (on `ff2b416`): 20 soft sites under 15 keys, no unannotated site, no orphan
key, and 3 `removable:false` keys covering 4 sites. No site is in `Reciprocity`.
`annotations.json` needs no change. CFT_clean's ledger (`/tmp/reshape-proof/TechDebt.md`, last
commit `9e25e90e9`) is unchanged since the last sync, and its marker classes are the ones
mirrored above.

**Harness note.** `blueprint/src/latexmkrc` sets `$out_dir = '../print'`, so `print.log` is
written to `../print/`, not beside `print.tex`. If two copies share a parent directory, they also
share one output directory. The first attempt at this review read a non-existent
`print.log`. Build each copy as `<dir>/src` and read `<dir>/print/print.log`. The Part IV
"compile the PDF blueprint in the gate" recipe now says so.

**Lesson.** The convergence note worked again, as it did at lcft-72 revision 4. The `c2983f1`
entry pinned the replacement, the citation fix and the negative control, and this round closed
both items with no new findings.

**Debt added:** none (strict 0, soft 0, unscanned 0). **Removed:** the unscanned
re-built-witness item (retired in `ff2b416`, reviewer-confirmed). **Net delta vs
`main@8ff8568`:** strict 0 → 0, soft 20 → 20, unscanned 0 (+1 opened at `c2983f1`, −1 retired at
`ff2b416`). **Frontier:** 4 → 2 (−2, both lcft-90 sorries; the two left are lcft-94's).
`annotations.json`: unchanged.

### 2026-11-01 — task lcft-94-universal-norms-trivial (review of `bc942a0`; verdict request_changes)

**Scope.** Two worker commits sit on `main@f8d1138`, the merge base. `main` has not moved, so the
merge is a fast-forward. `1431ee3` holds the Lean and blueprint work. `bc942a0` holds the task
notes, adds `lcft-95-local-existence` to `depends_on`, and files that new task.
`git diff origin/main...HEAD` touches six files:
- `Reciprocity.lean` (+118/−5), all directly above the two lcft-94 decls at the end of the file:
  - new, proved: `LocalField.exists_subgroup_isOpen_finiteIndex_notMem` (L766), in the new node
    `thm:open-finite-index-separate` (`\leanok` on statement and proof);
  - new, sorried: `LocalField.exists_range_units_map_norm_le` (L859), in the new node
    `thm:local-existence` (no `\leanok`);
  - the pinned `universalNormSubgroup_eq_bot` (L867) and `localReciprocityMap_injective` (L880)
    lose their textual `sorry`. Their signatures are byte-identical to `main`.
- `content.tex` (+76/−5): the two new nodes, placed just before `thm:universal-norms-trivial`.
  That node's statement `\uses{}` is cut to what the statement needs (`def:universal-norm-subgroup`,
  `def:local-reciprocity`). Its proof gets a real argument with
  `\uses{thm:local-existence, thm:open-finite-index-separate, thm:local-reciprocity-ker}`. It gets
  no `\leanok`, correctly, because both of its decls still reach `sorryAx`.
- `SUMMARY.md`, `.sorry-baseline` (2 → 1), the lcft-94 task file (`status: open`, notes) and the
  new `lcft-95` task file.

**Gate.** Re-run in full on `bc942a0`, detached because it outlasts the tool limit (the first,
attached run was killed at 600 s inside the sweep): `LOCAL-CFT GATE PASS`, about 12 min.
- Build green (5163 jobs). `Reciprocity` was replayed with one notice, `declaration uses 'sorry'`
  at L859 (the anchored hole). Census 1 ≤ baseline 1; the dashboard is fresh and agrees (1);
  aggregator OK.
- `AXIOM SWEEP PASS — 772 project decls scanned, 3 use sorryAx` (768 at `ff2b416`). The census
  has one textual `sorry`, and a grep finds exactly two consumers. So the three are
  `exists_range_units_map_norm_le`, `universalNormSubgroup_eq_bot` and
  `localReciprocityMap_injective`, as the worker's notes say. Every other project decl is
  axiom-clean, the hard spine nodes included.
- Anchoring and naming OK, with 1 own-module notice. `generate.py` leaves `SUMMARY.md`
  byte-identical and the worktree clean. `tend-task verify tasks` reports the set valid.

**Independent checks.** Scratch copies in `/tmp`, compiled with `lake env lean` and the lakefile
options.
- A byte-identical copy of the HEAD `Reciprocity.lean`, with probes appended, compiles with rc 0 in
  22 s. Its only diagnostic is the L859 `sorry` notice, so the replay hides no linter warning on the
  new lines (the Mathlib standard set is on).
- `#print axioms`:
  - `exists_subgroup_isOpen_finiteIndex_notMem`: `[propext, Classical.choice, Quot.sound]`;
  - `exists_range_units_map_norm_le`, `universalNormSubgroup_eq_bot` and
    `localReciprocityMap_injective`: `[propext, sorryAx, Classical.choice, Quot.sound]`;
  - the reused `localReciprocityMap_eq_one_iff`, `mem_universalNormSubgroup_iff`,
    `addVal_units_map_integer_subtype`, `addVal_uniformizerUnit`, `ker_addVal` and
    `Ideal.Quotient.units_map_mk_eq_one_iff`: `[propext, Classical.choice, Quot.sound]`.
- **Conditional reduction.** The two consumer proofs were re-stated with the existence theorem as
  an explicit hypothesis `hex : ∀ H, IsOpen ↑H → H.FiniteIndex → ∃ L, …`, with the proof text
  otherwise unchanged. Both give `[propext, Classical.choice, Quot.sound]`. So `sorryAx` enters only
  through the anchored hole, and the reduction is genuine.
- **Dependency walk** (Part II, *Auditing a node's `\uses{}`*). The proof term of
  `exists_subgroup_isOpen_finiteIndex_notMem` references six project constants:
  - `addVal` (`def:normalized-valuation`) and `ker_addVal` (`thm:addVal-surjective-ker`);
  - `uniformizerUnit`, `addVal_uniformizerUnit` and `addVal_units_map_integer_subtype`, all in
    `thm:units-split`;
  - `Ideal.Quotient.units_map_mk_eq_one_iff` (`def:units-filtration`).

  The two consumers reference exactly the nodes their new `\uses{}` name.

**Blueprint build** (Part I §3). Copies of `blueprint/src` at `bc942a0` and at `main@f8d1138`, each
built as `<dir>/src` with `latexmk -pdf -interaction=nonstopmode -halt-on-error print.tex`:
- both exit 0, with 28 and 27 pages;
- neither final `print.log` has an undefined reference, citation or control sequence, a
  multiply-defined label, or a pending rerun, and the new labels resolve (Lemma 10.14, Theorem
  10.15);
- both have 13 warning lines, identical up to line numbers (the cosmetic `OMS/cmtt` substitutions
  and hyperref tokens).

**Checks.**
- Faithfulness: PASS.
  - `exists_subgroup_isOpen_finiteIndex_notMem : x ≠ 1 → ∃ H : Subgroup Kˣ, IsOpen ↑H ∧
    H.FiniteIndex ∧ x ∉ H` is the node's "for every `x ≠ 1` there is an open subgroup of finite
    index `H ≤ Kˣ` with `x ∉ H`", for Mathlib's topology on `Kˣ`.
  - `exists_range_units_map_norm_le : IsOpen ↑H → [H.FiniteIndex] → ∃ L : IntermediateField K Kˢᵉᵖ,
    FiniteDimensional K L ∧ IsGalois K L ∧ (Units.map (Algebra.norm K)).range ≤ H` is the node's
    containment statement. It uses the same `L`-encoding as `universalNormSubgroup`.
    - It is true in every characteristic: the existence theorem implies it, and with norm
      limitation the two are equivalent.
    - It is not vacuous. Taking `L = K` would need `Kˣ ≤ H`, and `FiniteDimensional K L` rules out
      the `Algebra.norm = 1` junk value.
    - Both hypotheses are needed: in characteristic `p` a subgroup of finite index need not be
      open, while a norm group always is.
    - The node says it states only the containment half, so the title does not overclaim.
  - The two pinned statements are unchanged. The worker's reason for dropping the old
    `⋂ₘ (Kˣ)ᵐ = 1` route is right. In characteristic `p`, `(Kˣ)ᵖ` is closed of infinite index
    (`U⁽¹⁾ ≅ ℤ_p^ℕ`), so it is not open and the existence theorem does not apply to it. The
    separation lemma avoids the problem in every characteristic.
  - The `thm:local-existence` sketch was read step by step and holds as a sketch: base change, the
    prime-index reduction, Kummer over `K(μ_ℓ)` with finite local reciprocity for the index count,
    and Artin–Schreier with Schmid's formula. Step 1's "hence" passes silently from a norm group
    of `K'` to one of the Galois closure over `K`, and lcft-95 will have to make that explicit.
- Stack: PASS. No cohomology is used directly. The kernel step is lcft-90's
  `localReciprocityMap_eq_one_iff`, i.e. CFT_clean's profinite `rec_ker`. Mathlib's finite-`G`
  Tate cohomology does not appear.
- Copying: PASS. In the diff, "Lubin–Tate" appears only in the disclaimers. The proofs are written
  against this repo's `addVal`/`uniformizerUnit`/`ker_addVal` API.
- Genuineness: PASS. The separation lemma is genuinely proved (axiom-clean above), the hole is an
  honest, anchored, true statement, and the conditional reduction is axiom-clean. The census fell
  by one net (−2 + 1), entirely through anchored scaffold, as the task protocol allows.
- Quality: **FAIL (one item, sent back).**
  1. **Blueprint DAG.** The proof `\uses{}` of `thm:open-finite-index-separate` (`content.tex`
     L1868) is `{thm:addVal-surjective-ker}`. The Lean proof calls three declarations from
     `thm:units-split` and one from `def:units-filtration` (dependency walk above). Neither node is
     in the closure of the node's edges, which is {`def:local-field`, `def:normalized-valuation`,
     `def:dvr-addVal`, `thm:addVal-surjective-ker`}. This is the lcft-92 `c80a684` defect, which
     was sent back there.

     In the other direction, the statement `\uses{}` (L1862) lists `def:normalized-valuation`,
     which the statement does not use. In the same diff the worker trimmed
     `thm:universal-norms-trivial`'s statement edges by exactly this rule.

     Verified fix: statement `\uses{def:local-field}`; proof `\uses{def:normalized-valuation,
     thm:addVal-surjective-ker, thm:units-split, def:units-filtration}`. A patched copy builds
     with exit 0, 28 pages, no undefined reference and the same 13 warnings. Optionally, the proof
     text can cite `thm:units-split` at "fix a uniformiser π" (`v_K(π) = 1`) and
     `def:units-filtration` at the step `y − 1 ∈ 𝓂_K^m`.

  Otherwise the Lean code meets the bar:
  - all four decls have docstrings and `-- blueprint:` comments;
  - the new lines are at most 96 codepoints, and `git diff --check` is clean;
  - there is no `change`, `convert`, `erw`, `set_option` or seam;
  - mid-proof `simp`s are `simp only` with explicit lists, and the bare `simp [φ, hval]`,
    `simpa [φ] using hxH` and the closing `simpa [universalNormSubgroup_eq_bot]` are terminal;
  - names follow Mathlib (`notMem`, `units_map`, `_eq_bot`, `_injective`).

  **Optional, verified, not required** (scratch, rc 0, axiom-clean). In the `v(x) = 0` branch,
  replace L843–853 by:
  ```lean
      obtain ⟨u, rfl⟩ := hball y (hy.trans_le (pow_le_one₀ zero_le ϖ.2))
      have hmem : ((u : 𝒪[K]) - 1) ∈ ((𝓂[K] ^ m : Ideal 𝒪[K]) : Set 𝒪[K]) := by
        rw [Irreducible.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) hϖ m]
        exact hy.le
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hι ((hρ _).trans (hψ0 _ (hval u))),
        Ideal.Quotient.units_map_mk_eq_one_iff]
      exact hmem
  ```
  Substituting `y` removes the `hu ▸` cast, `hρy`, and `hu1`'s `rw [← hu]; rfl`. Also fold
  L820–821 into `rwa [ker_addVal] at h`. Net −5 lines.
- Task files: valid YAML, and the lcft-94 notes match the diff. Every measured claim in them was
  reproduced: the gate line, the sweep count, the one notice, and strict 0 / soft 20. One minor
  point, recommended but not required: `depends_on` still lists `lcft-37-norm-units-surjective`,
  which is no longer an edge (`thm:norm-units-surjective` left the node's `\uses{}`), and
  `lcft-91-finite-local-reciprocity`, now an edge of `thm:local-existence` only (lcft-95 lists
  it). Both are complete, so scheduling is unaffected.

**Measured and dropped** (Part II, *Reusing the `L / K` units API at `L = K`*).
- The inline `ψ`/`ρ` (L812–829) cannot be replaced by `IsUnramified.unitsRetraction K K`, because
  `IsUnramified K K` does not synthesize. The inline form is the only debt-free route.
- The inline Krull step (L831–836) *can* go through `eq_zero_of_forall_mem_unitsFiltration K K`
  (scratch compiles). That saves two lines, but makes a base-field fact depend on
  `integerUnitsRep K K`, a `Gal(K/K)`-representation. The relative lemma is itself a four-line
  wrapper of the same Mathlib call, so this is not the lcft-90 re-built-witness class (a lemma
  stating exactly the inline fact). Not requested.
- `hopen` (L769–776) has a sibling `hopen` in `InvariantMap/Order.lean` (L556, for `𝒪[L]ˣ`).
  Neither re-builds an existing lemma.

The clean fix for all three is a design follow-up (Part IV, *a base-field unit API for `Kˣ`*), not
requested.

**Annotation audit** (on `bc942a0`): 20 soft sites under 15 keys, no unannotated site, no orphan
key, 3 `removable:false` keys covering 4 sites, and no strict marker anywhere. No site is in
`Reciprocity`, so `annotations.json` needs no change. CFT_clean's ledger is unchanged since the last
sync (last commit `9e25e90e9`), and its marker classes are the ones mirrored above.

**Lessons** (folded into Part II).
- The PDF build checks that a `\uses{}` *exists*; no gate step checks that it is *right*. The
  dependency walk lists every edge of a proof mechanically. Run it on every new `\leanok` proof
  before reading the `.tex`: reading alone missed the same class at lcft-92 round 1.
- A theorem's body is invisible twice over: to an importing file (module system), and to
  `ConstantInfo.value?` without `allowOpaque := true`. Three probe runs came back type-only before
  both traps were found.

**Debt added:** none (strict 0, soft 0, unscanned 0). One not-requested design follow-up was
recorded (Part IV). **Removed:** none. **Net delta vs `main@f8d1138`:** strict 0 → 0, soft 20 → 20,
unscanned 0. **Frontier:** 2 → 1. That is −2 (the lcft-94 sorries) and +1 (the anchored hole in
`thm:local-existence`, owned by lcft-95), which is now the only sorry in the repository.
`annotations.json`: unchanged.

### 2026-11-01 — task lcft-94-universal-norms-trivial (re-review of `814fbcc`; verdict approve)

**Scope.** The commits stack as follows, oldest first:
- `main@f8d1138`, the merge base;
- `bc942a0`, the first-round head;
- `b77aada`, the reviewer's ledger commit;
- `4a19807`, the worker's revision;
- `814fbcc`, the head, which records the worker's gate run in the task notes.

`main` has not moved, so the merge is a fast-forward. The `bc942a0` review sent back one required
item, the `\uses{}` edges of `thm:open-finite-index-separate`. It also recommended a `depends_on`
fix and offered an optional golf, each with a verified fix.
- `git diff b77aada 814fbcc` touches exactly three files:
  - `Reciprocity.lean` (+5/−10): the golf, applied verbatim (`rwa [ker_addVal] at h`, and
    `obtain ⟨u, rfl⟩` in the `v(x) = 0` branch);
  - `content.tex` (+10/−8): the node's statement and proof `\uses{}`, and two citations in its
    proof text;
  - the lcft-94 task file (+25/−2): `depends_on` and the revision notes.

  The revision changes no signature. It leaves `annotations.json`, `SUMMARY.md`, the baseline and
  this ledger untouched.
- Against `main`, the branch changes:
  - `Reciprocity.lean` (+113/−5) and `content.tex` (+78/−5);
  - `SUMMARY.md` and the baseline (2 → 1);
  - the lcft-94 task file (+75/−2) and the new lcft-95 task file (+95);
  - this ledger.

**Gate.** Re-run in full on `814fbcc`, detached because it outlasts the tool limit:
`LOCAL-CFT GATE PASS`, in 11 min 40 s (log 03:54:49 to 04:06:29).
- Build green (5163 jobs). `Reciprocity` was replayed with one notice, `declaration uses 'sorry'`
  at L854 (the anchored hole; L859 at `bc942a0`, as the golf removed five lines above it). Census
  1 ≤ baseline 1. The dashboard is fresh and agrees (1). Aggregator OK.
- `AXIOM SWEEP PASS — 772 project decls scanned, 3 use sorryAx`, the same as at `bc942a0`: the
  hole and its two consumers.
- Anchoring and naming OK, with 1 own-module notice. `generate.py` leaves `SUMMARY.md`
  byte-identical and the worktree clean. `tend-task verify tasks` reports the set valid.

**Independent checks.** A byte-identical scratch copy of the HEAD `Reciprocity.lean` with probes
appended, compiled with `lake env lean` and the lakefile options, gives rc 0 in 22 s. Its only
diagnostic is the L854 notice.
- `#check`: the four statements are as reviewed at `bc942a0`. The two pinned ones are unchanged
  from `main`.
- `#print axioms`:
  - `exists_subgroup_isOpen_finiteIndex_notMem` and the reused `localReciprocityMap_eq_one_iff`:
    `[propext, Classical.choice, Quot.sound]`;
  - the hole and both consumers: `[propext, sorryAx, Classical.choice, Quot.sound]`.
- Conditional reduction, re-run on the golfed tree. Both consumers, re-stated with the existence
  theorem as an explicit hypothesis and the proof text otherwise verbatim, give
  `[propext, Classical.choice, Quot.sound]`.
- Non-vacuity of the hole, compiled. `L = ⊥` satisfies the conclusion only for `H = ⊤`: the norm
  from `⊥` is the identity, by `Algebra.norm_algebraMap` and `IntermediateField.finrank_bot`. The
  hypotheses are satisfiable, since `⊤` is open and of finite index.
- Dependency walk over all four declarations in one pass (Part II, *Walking several declarations
  at once*):
  - the separation lemma reaches exactly the six project constants recorded at `bc942a0`. They
    sit in `def:normalized-valuation`, `thm:addVal-surjective-ker`, `thm:units-split` and
    `def:units-filtration`, now all direct proof edges;
  - `universalNormSubgroup_eq_bot` reaches `universalNormSubgroup`, the separation lemma and the
    hole;
  - `localReciprocityMap_injective` reaches `localReciprocityMap`, `universalNormSubgroup` and
    `localReciprocityMap_eq_one_iff`, plus `universalNormSubgroup_eq_bot` from its own node;
  - the hole reaches none.

  Every edge matches the nodes' statement and proof `\uses{}`.

**Blueprint build** (Part I §3). Copies of `blueprint/src` at `814fbcc` and at `main@f8d1138`,
each built as `<dir>/src` with `latexmk -pdf -interaction=nonstopmode -halt-on-error print.tex`:
- both exit 0, with 28 and 27 pages;
- neither final `print.log` has an undefined reference, citation or control sequence, a
  multiply-defined label, or a pending rerun;
- the new `\ref`s to `thm:units-split` and `def:units-filtration` resolve, as do labels 10.14
  to 10.16;
- both have 13 warning lines, identical up to line numbers (the cosmetic `OMS/cmtt`
  substitutions and hyperref tokens).

A script over `content.tex` finds no `\uses{}` or `\ref` to a missing label (the only hit is the
template `\uses{<labels>}` in the L7 comment). `thm:norm-units-surjective` is now a leaf: no node
uses it since the first round re-routed `thm:universal-norms-trivial`. It is proved and `\leanok`,
and a leaf is legitimate. It would be used again if lcft-95's sub-graph computes the norm group of
an unramified extension (`π^{fℤ} × 𝒪_Kˣ`); the current four-step sketch does not.

**Checks.**
- Faithfulness: PASS. No Lean statement changed. The whole branch was re-read against its nodes:
  - `thm:open-finite-index-separate`'s statement `\uses{def:local-field}` is what the statement
    needs;
  - its proof text is still a correct proof;
  - the new citations are accurate. `addVal_uniformizerUnit` (`v_K(π) = 1`) is in
    `thm:units-split`'s `\lean{}` list. `Ideal.Quotient.units_map_mk_eq_one_iff`, the kernel of
    `𝒪ˣ → (𝒪/𝓂ᵐ)ˣ`, is in `def:units-filtration`'s.

  The worker cited `def:units-filtration` where `H` is defined, not at the `y − 1 ∈ 𝓂ᵐ` step
  the review suggested. That is the better place, because the same kernel fact serves both
  `x ∉ H` and the ball. `thm:universal-norms-trivial` correctly still has no `\leanok`.
- Stack, copying: PASS, unchanged. The kernel step is CFT_clean's profinite `rec_ker` via
  lcft-90. A grep for Lubin–Tate, formal groups and kbuzzard finds only the two disclaimers
  (`content.tex` L44 and L1897).
- Genuineness: PASS (axioms and conditional reduction above). The golf replaces a hand-proved
  `rfl` bridge with the same `rfl` inside `exact`; no assumption moved.
- Quality: PASS. All three items were applied, the golf verbatim:
  - `git diff --check` is clean, and the longest new line is 96 codepoints;
  - the branch adds no `change`, `convert`, `erw`, `set_option` or seam;
  - the new code follows the repo's `fun … =>` house style (421 `=>` to 4 `↦` across the tree).

  One cosmetic point, not requested: `by_cases hv : … = 0` followed by `swap` could be
  `rcases ne_or_eq (addVal K (Additive.ofMul x)) 0 with hv | hv`. That takes the `≠ 0` branch
  first without a `swap`.
- Task files: valid YAML. lcft-94 stays `status: open`, correctly: both listed decls rest on the
  hole owned by lcft-95, and the task's Completion rule needs them axiom-clean. `depends_on` is now
  `[lcft-90, lcft-95]` and mirrors the edges. lcft-95's `depends_on` (`[lcft-91]`) mirrors
  `thm:local-existence`'s proof edge. The revision notes match the diff, and their gate line,
  sweep count and L854 notice were reproduced.

**Annotation audit** (on `814fbcc`): 20 soft sites under 15 keys, no unannotated site, no orphan
key, 3 `removable:false` keys covering 4 sites, and no strict marker anywhere. No site is in
`Reciprocity`, so `annotations.json` needs no change. CFT_clean's ledger
(`/tmp/reshape-proof/TechDebt.md`, last commit `9e25e90e9`) is unchanged since the last sync, and
its marker classes are the ones mirrored above.

**Ledger corrections.** The Part IV follow-up *a base-field unit API for `Kˣ`* cited the
`InvariantMap/Order.lean` `hopen` at L556. The `have` is at L555 (L556 is its `refine`). It also
listed the `hu ▸` cast as something the follow-up would retire, but the revision has already
removed it. Both are fixed in place, and the entry's site lines are re-based to `814fbcc`.

**Lessons** (folded into Part II).
- Substitute, don't transport. When an existential's equation ends in a local variable,
  `obtain ⟨u, rfl⟩` removes every bridge back to that variable: a `▸` cast, a restated
  hypothesis, an `rfl` lemma. `exact` then sees the `Subring`/`Units.map` coercion defeqs.
- A multi-declaration dependency walk needs `#eval show Lean.CoreM Unit from do`. Without it the
  loop elaborates in `IO` and fails to typecheck. This cost one probe run.
- The convergence note worked a third time, after lcft-72 revision 4 and lcft-90. The `bc942a0`
  entry pinned the exact edge sets, the citation sites and the golf text. This round closed all
  three items with no new findings.

**Debt added:** none (strict 0, soft 0, unscanned 0). **Removed:** the `hu ▸` cast (not a
dashboard marker; listed in the Part IV follow-up). **Net delta vs `main@f8d1138`:** strict 0 → 0,
soft 20 → 20, unscanned 0. **Frontier:** 2 → 1 for the branch (−2 for the lcft-94 sorries, +1 for
the anchored hole of `thm:local-existence`, owned by lcft-95). The revision itself changes no
count. `annotations.json`: unchanged.

### 2026-11-01 — task lcft-95-local-existence (review of `dfa57af`; verdict request_changes)

**Scope.** Seven worker commits sit on `main@60a46f4`, the merge base. `main` has not moved, so the
merge is a fast-forward.
- `24748c3`: the blueprint sub-graph (new section `sec:local-existence`, 14 new nodes) and the Lean
  scaffold, two new modules with 6 anchored sorries (census and baseline 1 → 6). It also proves
  `exists_range_units_map_norm_le` from the sub-nodes.
- `f1acbc2`, `21adfd3`, `8ea5818`: the sub-nodes, proved in dependency order (census 6 → 3 → 2 → 1;
  baseline back to 1 at `8ea5818`).
- `1776f97`: retires the soft `convert` that `24748c3` put in `of_comap_norm`; task notes; files
  `lcft-96-artin-schreier`.
- `e5350b5`: proof `\uses{}` completed from a walk of the proof terms. `dfa57af`: task notes.

`git diff --numstat origin/main...HEAD` touches eight files: the root aggregator (+4/−1, the two
new imports); `Existence/NormSubgroup.lean` (+273, new); `Existence/Kummer.lean` (+359, new);
`Reciprocity.lean` (+92/−1); `content.tex` (+281/−29); `SUMMARY.md` (+1/−1, 17 → 19 modules); the
lcft-95 task file (+71); the new lcft-96 task file (+106). The baseline, `annotations.json` and this
ledger are unchanged on net. The Lean diff has 18 new declarations and one changed body:
- `NormSubgroup`: `ContainsNormSubgroup` (a `Prop`-valued def) with `.mono`, `.top`,
  `.of_comap_norm`, `.exists_intermediateField`; `exists_norm_one_add_mul_eq`;
  `continuous_units_map_norm`; `containsNormSubgroup_of_forall_index_prime`;
- `Kummer`: `IsGalois.ker_le_range_powMonoidHom`, `exists_isGalois_forall_exists_pow_eq`,
  `IsAdicComplete.exists_eq_add_mul_eval`, `LocalField.exists_forall_exists_pow_eq`,
  `LocalField.finiteIndex_range_powMonoidHom`;
- `Reciprocity`: `containsNormSubgroup_range_powMonoidHom_of_hasEnoughRootsOfUnity`,
  `containsNormSubgroup_range_powMonoidHom`, the new hole `containsNormSubgroup_of_index_eq_charP`,
  `containsNormSubgroup_of_index_prime`, `exists_range_units_map_norm_le_of_charZero`;
- the pinned `exists_range_units_map_norm_le` loses its `sorry`; its signature is byte-identical
  to `main`.

**Gate.** Re-run in full on `dfa57af`, detached: `LOCAL-CFT GATE PASS`, exit 0, in about 12 min
(log 06:20:57 to 06:33:06).
- Build green (5166 jobs). The two new modules build with no warning. `Reciprocity` is replayed
  with one notice, `declaration uses 'sorry'` at L904 (the new hole). Census 1 ≤ baseline 1; the
  dashboard is fresh and agrees (1); aggregator OK.
- `AXIOM SWEEP PASS — 804 project decls scanned, 5 use sorryAx` (772 at `814fbcc`). The five are
  the hole and its consumer chain, `containsNormSubgroup_of_index_prime` →
  `exists_range_units_map_norm_le` → `universalNormSubgroup_eq_bot` →
  `localReciprocityMap_injective`. A grep finds no other consumer.
- Anchoring and naming OK, 1 own-module notice. `generate.py` leaves `SUMMARY.md` byte-identical
  and the worktree clean. `tend-task verify tasks` reports the set valid; both task files parse.

**Independent checks.** Byte-identical scratch copies of the three modules, with probes after `end`,
compiled with `lake env lean` and the lakefile options: `NormSubgroup` rc 0 (5 s), `Kummer` rc 0
(3 s), `Reciprocity` rc 0 (22 s). The only diagnostic is the L904 notice.
- `#print axioms`: 17 of the 18 new declarations have no textual `sorry`, and 16 of those give
  `[propext, Classical.choice, Quot.sound]` (all but `containsNormSubgroup_of_index_prime`), as
  does the reused `normResidueMulEquiv`. The hole, `containsNormSubgroup_of_index_prime`,
  `exists_range_units_map_norm_le` and lcft-94's two consumers give
  `[propext, sorryAx, Classical.choice, Quot.sound]`.
- **Conditional reduction.** `containsNormSubgroup_of_index_prime` and
  `exists_range_units_map_norm_le`, re-proved with the Artin–Schreier step as an explicit hypothesis
  (`∀ F` local field, `p` prime, `[CharP F p]`, `H` open of index `p`, `ContainsNormSubgroup H`) and
  the proof text otherwise verbatim, both give `[propext, Classical.choice, Quot.sound]`. An
  `example` checks that the hole has exactly that type. So `sorryAx` enters only through the
  anchored hole.
- **Statement stability.** `blueprint_anchor.py` on an archive of `24748c3` passes, so the six
  scaffold sorries were anchored when the census rose. All six were proved (or kept, for the hole)
  with byte-identical signatures.
- **Dependency walk** (Part II, *Auditing a node's `\uses{}`*), over all 18 declarations. Every
  project constant maps to the node itself or to a direct statement or proof edge.
  `exists_spectralNorm_of_finite` (reached by `continuous_units_map_norm`) is a pre-existing
  unanchored helper of `Foundations/Basic.lean`; its content belongs to `def:extension-valuation`,
  a direct proof edge. `\leanok` matches the measured axioms on all 16 nodes from
  `def:contains-norm-subgroup` to `thm:universal-norms-trivial`. Twelve are marked on statement and
  proof (`def:contains-norm-subgroup` has no proof environment). Four are unmarked: the hole, the
  prime node, `thm:local-existence` and `thm:universal-norms-trivial`.
- **Import ablation** (Part II, *Import hygiene*). This found the first required item (mirror,
  *an unneeded `public import Mathlib.RingTheory.Henselian`*). A full copy of the tree with the
  import deleted and the docstring fixed builds green (5165 jobs, rc 0).
- The fifth copy of the `IsAdicComplete 𝓂[K] 𝒪[K]` uniform-space idiom
  (`exists_forall_exists_pow_eq`) is load-bearing: without its two lines,
  `IsAdicComplete 𝓂[K] ↥𝒪[K]` fails at L298 (Part IV repo-internal follow-up, now five copies).

**Blueprint build** (Part I §3). `blueprint/src` at `dfa57af` and at `main@60a46f4`, each copied as
`<dir>/src`, built with `latexmk -pdf -interaction=nonstopmode -halt-on-error print.tex`:
- both exit 0, with 30 and 28 pages;
- neither final `print.log` has an undefined reference, citation or control sequence, a
  multiply-defined label or a pending rerun, and the new labels resolve (section 10.1, nodes
  10.15–10.29);
- both have 13 warning lines, identical up to numbers (the cosmetic `OMS/cmtt` substitutions and
  hyperref tokens).

**Checks.**
- Gate: PASS.
- Faithfulness: PASS. Every new Lean type was read against its node.
  - `ContainsNormSubgroup H := ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
    Algebra.IsSeparable K L ∧ (Units.map (Algebra.norm K)).range ≤ H` is the definition's "some
    finite separable `L/K` with `N_{L/K}(Lˣ) ≤ H`". It is not degenerate: `FiniteDimensional` rules
    out the junk norm, and at `L = K` the condition is `H = ⊤`.
  - Galois closure, base change, continuity, the prime-index reduction (quantified over every
    local field `F : Type`, as the node is), Hensel, finite index, Kummer extension, Kummer counting,
    the Kummer step and the power step are exact encodings. `[NeZero n] [HasEnoughRootsOfUnity K n]`
    is "a primitive `n`-th root of unity"; `(n : K) ≠ 0` is "`n ≥ 1`, `n ≠ 0` in `K`".
  - The hole, `[Fact p.Prime] [CharP K p]`, `IsOpen ↑H`, `H.index = p` ⊢ `ContainsNormSubgroup H`, is
    the node, and it is true (local existence in characteristic `p`). Its hypotheses are
    satisfiable (`{x | p ∣ v(x)}`).
  - The prime node and the characteristic-0 node are exact. The latter rightly drops openness:
    `n = [Kˣ : H] ≠ 0` in `K` gives `Kˣⁿ ≤ H`.
  - The Artin–Schreier proof sketch was read step by step (unramified case, Artin–Schreier
    characters, Schmid's formula or the conductor count) and holds as a sketch.
- Stack: PASS. No cohomology is used directly. The index count goes through lcft-91's
  `normResidueMulEquiv`, i.e. CFT_clean's profinite `finiteRec` on the class module `Lˣ`.
- Copying: PASS. In the diff, "Lubin–Tate" occurs only in "no Lubin–Tate theory" disclaimers (and
  in the lcft-96 protocol's ban), and the proofs are written against this repo's API.
- Genuineness: PASS. The hard proofs (Kummer counting, Hensel by contraction, the companion-matrix
  congruence, the prime-index induction) are real arguments, axiom-clean, with nothing assumed in a
  helper (conditional reduction above). The census stays at 1, but the hole is strictly narrower
  and the theorem is now proved for every `p`-adic field.
- Quality: **FAIL (two items, sent back).**
  1. The unneeded `public import Mathlib.RingTheory.Henselian` (`Kummer.lean` L12), with the
     measured downstream effects (mirror item).
  2. The `Kummer.lean` module docstring puts `exists_isGalois_forall_exists_pow_eq` under "For a
     field `K` containing the `n`-th roots of unity", a hypothesis that lemma does not have (it needs
     `n ≠ 0` in `K` and finite `Kˣ/Kˣⁿ`). It also omits `IsAdicComplete.exists_eq_add_mul_eval`.
     The verified replacement text is in the review feedback.

  Otherwise the code meets the bar:
  - all 18 declarations have docstrings and `-- blueprint:` comments;
  - the longest line is 100 codepoints, and `git diff --check` is clean;
  - there is no `change`, `convert`, `erw`, `set_option` or seam;
  - mid-proof `simp`s are `simp only`, and the bare `simp`/`simpa` calls are terminal;
  - names follow Mathlib.

  **Optional, verified, not required** (scratch, rc 0, no warnings, axiom-clean). Three of the six
  term-mode `▸` casts have cast-free forms:
  - `NormSubgroup` L247: `(Subgroup.index_strictAnti hHH₁).trans_eq hn`;
  - `NormSubgroup` L268–269: `exact eq_top_iff.1 (Subgroup.index_eq_one.1 h1) (Subgroup.mem_top x)`
    for the `have hx … ▸ …` / `exact hx` pair;
  - `Kummer` L148: `exact le_sup_left.trans hPS.ge`.

  Also optional: `thm:norm-continuous`'s statement `\uses{thm:finite-ext-local-field}` names a node
  that neither the Lean statement nor its proof uses. `\uses{def:local-field}` follows the README
  rule. Scheduling is unaffected, since both nodes are complete.
- Task files: lcft-95 stays `status: open`, correctly: its Completion rule needs the hole gone.
  `depends_on` adds lcft-96. lcft-96's `depends_on` (lcft-91, lcft-37) mirrors its node's proof
  edges, and it rightly does not list lcft-95, which would be a cycle (`def:contains-norm-subgroup`
  is already `\leanok`). The notes' measured claims were reproduced: the gate line, the 804/5 sweep,
  the L904 notice, the census history 1 → 6 → 1, and strict 0 / soft 20.

**Annotation audit** (on `dfa57af`): 20 soft sites under 15 keys, no unannotated site, no orphan
key, 3 `removable:false` keys covering 4 sites, and no strict marker anywhere. The new modules carry
no marker, so `annotations.json` needs no change. CFT_clean's ledger
(`/tmp/reshape-proof/TechDebt.md`, last commit `9e25e90e9`) is unchanged since the last sync, and
its marker classes are the ones mirrored above.

**Lessons** (folded into Part II).
- `#min_imports` is not an unused-import oracle: an import that only supplies an incidental
  instance path looks used to it. Delete the import and recompile, with a negative control.
- A `public import` can change the proof terms of proved declarations two modules away. Probe the
  importers (iterating over auxiliaries too) before approving a new import.
- Hensel for `xⁿ = u` when `p ∣ n`: rescale, then iterate a contraction
  (`IsAdicComplete.exists_eq_add_mul_eval`). The norm congruence `N(1 + c u) ≡ 1 mod c` comes from
  the companion matrix. Kummer theory is easiest in counting form.
- The worker retired its own soft `convert` inside the branch by stating the bridge equation as a
  `have` and rewriting with it. That is the move to reuse.

**Debt added:** strict 0; soft 0 net (one `convert`, added in `24748c3` and retired in `1776f97`);
unscanned 2 (the import, sent back; the `ψ`/`ρ` copy, a watch item); and one more copy in a Part IV
follow-up (the `IsAdicComplete` idiom, four → five). **Removed:** the in-branch `convert`. **Net
delta vs `main@60a46f4`:** strict 0 → 0, soft 20 → 20, unscanned +2. **Frontier:** 1 → 1, with a
scaffold peak of 6. The −1 is `exists_range_units_map_norm_le`, proved from the sub-graph. The +1 is
the anchored and strictly narrower hole `containsNormSubgroup_of_index_eq_charP`, owned by lcft-96.
`annotations.json`: unchanged.

### 2026-11-01 — task lcft-95-local-existence (re-review of `4c7a877`; verdict approve)

**Scope.** Two worker commits on top of the first-review ledger commit `ee297e9`. The branch is
`main@60a46f4`, the seven commits reviewed at `dfa57af`, `ee297e9`, and these two. `main` has not
moved, so the merge is a fast-forward of ten commits.
- `9c255be` (code and blueprint):
  - deletes `public import Mathlib.RingTheory.Henselian` from `Existence/Kummer.lean`;
  - replaces the module docstring's two bullet groups with the reviewer-verified text;
  - removes the three optional `▸` casts (two in `NormSubgroup`, one in `Kummer`);
  - makes `thm:norm-continuous`'s statement `\uses` `def:local-field`.
- `4c7a877`: the lcft-95 task notes (a "Revision 1" block and the gate result). Status stays
  `open`.

`git diff --numstat ee297e9..HEAD`: `Kummer.lean` +9/−7, `NormSubgroup.lean` +3/−4,
`content.tex` +1/−1, the lcft-95 task file +37. No declaration signature changed. Outside the
docstring and the import line, both Lean hunks are proof bodies
(`containsNormSubgroup_of_forall_index_prime`, `IsGalois.ker_le_range_powMonoidHom`).

**Gate.** Re-run in full on `4c7a877`, detached: `LOCAL-CFT GATE PASS`, exit 0, 12 min 9 s.
- Build green: 5165 jobs, one fewer than at `dfa57af` (the dropped Mathlib module).
- The one own-module notice is `declaration uses 'sorry'` at Reciprocity L904.
- Census 1 ≤ baseline 1; the dashboard is fresh and agrees (1); aggregator OK.
- `AXIOM SWEEP PASS — 804 project decls scanned, 5 use sorryAx`; anchoring and naming OK.
- `generate.py` leaves `SUMMARY.md` byte-identical and the worktree clean.
- `tend-task verify tasks`: valid.

**Independent checks.** Plain (non-`module`) probes importing the root, compiled with
`lake env lean` and the lakefile options, each with a failing negative control.
- *Import retirement.* `Mathlib.RingTheory.Henselian` is not in `env.header.moduleNames`, and
  `Field.henselian` and `HenselianLocalRing.toIsLocalRing` are not in the environment. No project
  constant references `HenselianLocalRing.*`, `HenselianRing.*` or `Field.henselian`: all 804 were
  scanned, auxiliaries included, in both the elaborated and the kernel view. Positive control:
  the same scan finds `Algebra.norm_norm` (used only in proofs) in exactly its three users.
- *Axioms.* `[propext, Classical.choice, Quot.sound]` on the 16 sorry-free new declarations, on
  `normResidueMulEquiv` and on `brauerInv_injective`. `sorryAx` on the hole and on
  `containsNormSubgroup_of_index_prime`, `exists_range_units_map_norm_le`,
  `universalNormSubgroup_eq_bot` and `localReciprocityMap_injective`.
- *Where `sorryAx` enters.* The closure walk from each of those four consumers lists exactly one
  constant whose own term mentions `sorryAx`, the anchored hole
  `containsNormSubgroup_of_index_eq_charP`. The walk from
  `exists_range_units_map_norm_le_of_charZero` lists none (Part II, *The local existence
  sub-graph*).
- *Statement pinning.* `example`s with the full binder lists of the hole and of the pinned
  `exists_range_units_map_norm_le` typecheck against the constants. `N_{K/K}(Kˣ) = ⊤` is proved in
  two lines, so the trivial extension witnesses `ContainsNormSubgroup H` only for `H = ⊤`.
- *Blueprint.* `blueprint/src` at `4c7a877` (a `git archive` copy), built with `latexmk -pdf`:
  rc 0, 30 pages, two pdflatex passes to a fixed point. There is no undefined reference or
  citation. The 13 warning lines are the cosmetic `OMS/cmtt` substitutions, as at `dfa57af`.
  `def:local-field` exists (L161).
- *Docstring.* Each bullet was checked against its signature. `HasEnoughRootsOfUnity K n` forces
  `(n : K) ≠ 0`, so listing the counting lemma under "`n ≠ 0` in a field `K`", with "if moreover
  `K` contains the `n`-th roots of unity", is accurate.
- *Module-probe control.* A probe that is itself a `module` sees no theorem body (Part II,
  *Auditing a node's `\uses{}`*, refined).

**Checks.**
- Gate: PASS.
- Faithfulness: PASS. No signature changed in the revision, so the first review's reading of all
  18 types against their 14 nodes stands. The pinning `example`s re-check the two that matter
  most.
- Stack: PASS (unchanged). The index count goes through lcft-91's `normResidueMulEquiv`.
- Copying: PASS (unchanged).
- Genuineness: PASS (the closure walk above).
- Quality: PASS.
  - Both required items are fixed as specified. All three optional casts and the `\uses` fix are
    applied.
  - All lines are ≤ 100 codepoints, and `git diff --check` is clean.
  - There is no `change`, `convert`, `erw`, `set_option` or seam in the new modules.
  - Three term-mode `▸` remain (`Kummer` L350, `NormSubgroup` L242 and L270). They were not
    requested and are idiomatic.
- Task files: lcft-95 stays `open`, correctly. Its binding Completion rule needs the hole gone,
  and that outranks the generic revision prompt's "leave the task file complete". The notes'
  Revision 1 claims were reproduced: 5165 jobs, the closure probe, the unchanged axioms, the
  olean timestamp (04:49:30), the byte-identical `SUMMARY.md`, and the PDF.

**Annotation audit** (on `4c7a877`):
- 20 soft sites under 15 keys, with no unannotated site and no orphan key;
- 3 `removable:false` keys covering 4 sites;
- no strict marker anywhere, and none in the `Existence.*` modules.

`annotations.json` is unchanged. CFT_clean's ledger (`/tmp/reshape-proof/TechDebt.md`, last commit
`9e25e90e9`, mtime 2026-10-30) is unchanged since the last sync.

**Environment note.** After the gate, the shared packages' `remote.origin.url` reads `https://…`
(the worker saw `ssh`). Lake rewrites the remotes on every invocation (Part II, *Fixed-field
scalar towers, and how to ablate an instance telescope*). This is not debt of this contribution.

**Lessons** (folded into Part II).
- A plain import probe sees theorem bodies; a `module` probe does not. An import probe must
  iterate `env.constants.map₁`: `map₂` holds only the probe's own constants, so it gives a silent
  false "clean" (*Import hygiene*; *Auditing a node's `\uses{}`*).
- Certify an import's retirement from the root, not from the edited file (*Import hygiene*).
- List the direct `sorryAx` sites in a consumer's closure instead of re-proving it with the hole
  as a hypothesis. The conclusion is the same, and no proof text is copied (*The local existence
  sub-graph*).
- Three cast-free replacements for `▸` (*The local existence sub-graph*).

**Debt added:** none (strict 0, soft 0, unscanned 0). **Removed:** one unscanned item, the
unneeded `public import Mathlib.RingTheory.Henselian`. **Net delta vs `main@60a46f4`:**
- strict 0 → 0 and soft 20 → 20;
- unscanned +1, the `ψ`/`ρ` watch item (the import was opened and closed within lcft-95);
- the `IsAdicComplete` follow-up's fifth copy.

**Frontier:** 1 → 1 (scaffold peak 6), unchanged by the revision. `annotations.json`: unchanged.

### 2026-11-01 — task lcft-96-artin-schreier (review of `43f5195`; verdict request_changes)

**Scope.** Three worker commits on `main@4552344`, the merge base. `main` has not moved, so the
merge is a fast-forward.
- `38094fe` (Lean): three new modules, `Existence/ArtinSchreier.lean` (+408),
  `Existence/ArtinSchreierCounting.lean` (+725) and `Existence/ArtinSchreierSymbol.lean` (+331),
  wired into the root aggregator and imported by `Reciprocity.lean`. In `Reciprocity`, the diff adds
  `abelianizedProj_localReciprocityMap_eq_one_iff` and replaces the hole's `sorry` by a three-line
  application. The hole's signature is byte-identical to `main`.
- `1f6c881` (blueprint and certification): 12 new nodes in `sec:local-existence`, all `\leanok`.
  The proof of `thm:artin-schreier-norm-subgroup` is rewritten with new `\uses`, and `\leanok` is
  added to it and to `thm:local-existence-prime`, `thm:local-existence` and
  `thm:universal-norms-trivial`. One sentence of the char-0 proof changes. Census and baseline
  1 → 0; README "Status".
- `43f5195`: task notes; lcft-94 and lcft-95 set `complete`.

`git diff --stat origin/main...HEAD`: 12 files, +1901/−42. The Lean diff has 64 new declarations
(24, 29 and 10 in the three modules, 1 in `Reciprocity`) and one changed body. `annotations.json`
and this ledger are untouched.

**Gate.** Re-run in full on `43f5195`: `LOCAL-CFT GATE PASS`, exit 0 (finished 10:45:35).
- Build green, 5168 jobs, no own-module warning. Census 0 ≤ baseline 0; the dashboard is fresh
  and agrees (0); aggregator OK.
- `AXIOM SWEEP PASS — 914 project decls scanned, 0 use sorryAx` (804 and 5 at lcft-95).
- Anchoring and naming OK, 0 own-module notices. `generate.py` leaves `SUMMARY.md` byte-identical
  and the worktree clean. `tend-task verify tasks`: valid.

**Independent checks.** Plain probes importing the root, compiled with `lake env lean` and the
lakefile options, each with a failing negative control.
- *Axioms.* `[propext, Classical.choice, Quot.sound]` on the hole,
  `containsNormSubgroup_of_index_eq_charP_of_denseRange`,
  `abelianizedProj_localReciprocityMap_eq_one_iff`, `denseRange_localReciprocityMap`, the counting
  theorem, `irreducible_X_pow_sub_X_sub_C`, `artinSchreierChar_eq_one_iff`, the `Hom` count, the
  conductor bound and Hensel for `℘`, and on the four certified consumers
  (`containsNormSubgroup_of_index_prime`, `exists_range_units_map_norm_le`,
  `universalNormSubgroup_eq_bot`, `localReciprocityMap_injective`). An `example` with the hole's
  full binder list typechecks against the constant.
- *Names.* All 433 `\lean{}` names in `content.tex` resolve (`env.contains`); the 434th entry is
  the `<decl>` placeholder in the convention comment at L6. All 132 nodes carry `\leanok` on
  statement and proof, as README's new "Sorry-free" paragraph says.
- *Imports.* The root's closure grows by exactly the three new project modules, with no new
  Mathlib or CFT module (Part II, *Import hygiene*, closure delta). The new modules declare no
  `instance`, `@[simp]` or `attribute`, so no pre-existing proof term can change.
- *Shared tree.* No file under `/tmp/reshape-proof` outside `.git` is newer than `4552344`.
- *`\uses` walk* (Part II, *Auditing a node's `\uses{}`*), over all 65 declarations of the 13
  nodes. One edge is **not reachable**: `fixingSubgroup_le_ker_artinSchreierChar` (node
  `def:artin-schreier-character`) uses `artinSchreierChar_apply_eq_one_iff` (node
  `thm:artin-schreier-character`, whose statement `\uses` the def), an inverted anchor. Six edges
  are reachable but not direct, which is info (as at lcft-70):
  `thm:artin-schreier-norm-subgroup` → `localReciprocityMap` (`def:local-reciprocity`);
  `thm:artin-schreier-norm-subgroup-of-reciprocity` → `uniformizerUnit` (`thm:units-split`) and
  `artinSchreierRoot`, `artinSchreierRoot_pow_sub` (`def:artin-schreier-character`);
  `thm:local-reciprocity-layer` → `formationModule`, `unitsRep`, `unitsRepInvariantsEquiv`.
- *Idiom ablation.* Without its two uniform-space lines, `exists_pow_sub_eq_of_valuation_lt_one`
  fails to synthesize `IsAdicComplete 𝓂[K] ↥𝒪[K]` at L289: load-bearing.
- *Verified fixes.* See the mirror's new unscanned item.

**Blueprint build.** `git archive HEAD blueprint/src` into a `mktemp -d` directory, then
`latexmk -pdf -interaction=nonstopmode -halt-on-error print.tex`: rc 0, 32 pages, no undefined
reference or citation, no pending rerun. The only `undefined` lines are the cosmetic `OMS/cmtt`
font substitutions.

**Checks.**
- Gate: PASS.
- Faithfulness: PASS. All 64 new types were read against their 12 nodes.
  - `Xᵖ − X − a` is separable for any `CharP K p`, irreducible for `a ∉ ℘(K)` (stated as
    `∀ b, bᵖ − b ≠ a`), and splits once it has a root. `K⟮β⟯` is a finite Galois splitting field,
    with `N(β) = a` when `a ∉ ℘(K)`. Exact.
  - `artinSchreierChar a : G_K →* Multiplicative (ZMod p)`, with `castHom (χ σ) = σ α − α`:
    additive in `a`, `= 1 ↔ ∃ b, bᵖ − b = a`, open kernel, factors through
    `profiniteAbelianization`. Exact.
  - `higherUnitGroup K n = {x | v x = 1 ∧ v(x − 1) ≤ v(π)ⁿ}` (`1 + 𝓂ⁿ` for `n ≥ 1`, `𝒪ˣ` at `0`),
    `poleSubgroup K k = (valuation K).leAddSubgroup (v(π)^{-k})` and `artinSchreierRange` (the range
    of `b ↦ bᵖ − b`) are the node's definitions.
  - The count is `index ≠ 0 ∧ index ≤ A.relIndex V_k`, with `A.relIndex V = [V : A ⊓ V]`.
    Finiteness is asserted, so it is not a `0 ≤ 0` degenerate.
  - Hensel for `℘` holds for every prime `p` with no `CharP` (true: the derivative at `0` is
    `−1`), so it is more general than the node. The `Hom` count takes `[NeZero n]`, the node's
    `ℤ/n`.
  - The symbol's items (1)–(4) each take only the hypothesis they use (density for (1), the
    layer-norm property for (2)–(4)), which is more general than the node's joint hypothesis.
  - The reciprocity-parametric step is exact. `thm:local-reciprocity-layer` is an iff,
    `abelianizedProj U (rec_K x) = 1 ↔ x ∈ N_{F_U/K}(F_Uˣ)`. Exact.
  - The changed char-0 sentence ("no openness hypothesis") matches
    `exists_range_units_map_norm_le_of_charZero`, which takes `[H.FiniteIndex]` and no `IsOpen`.
- Stack: PASS. The only cohomological input is CFT_clean's profinite stack:
  `profiniteAbelianization`, `abelianizedProj`, and the class-formation `rec` through
  `toAbelianizedLimit_recMul`, `recToLimit_apply_val` and `recLayerHom_eq_zero_iff`. No Mathlib
  finite-`G` Tate cohomology appears.
- Copying: PASS. In the diff, "Lubin–Tate" occurs only in the task notes' "no Lubin–Tate"
  disclaimer. No `kbuzzard/ClassFieldTheory` checkout is on the box, and the proofs are written
  against this repo's API (`uniformizerUnit`, `addVal`, `ker_addVal`,
  `IsAdicComplete.exists_eq_add_mul_eval`).
- Genuineness: PASS. Irreducibility, the counting induction, the conductor bound and the
  surjectivity count are full arguments. The two hypotheses of the parametric step are discharged
  by proved theorems. Sweep 914/0.
- Quality: **FAIL (sent back).** The mirror's new unscanned item: `valuation_one_add_eq_one`
  duplicates `Valuation.map_one_add_of_lt`, the file re-proves it twice inline, and two exponent
  identities close by `ring_nf` then `rw`. Otherwise the code meets the bar:
  - every one of the 64 declarations has a docstring and a `-- blueprint:` comment;
  - all lines are ≤ 100 codepoints, and `git diff --check` is clean;
  - there is no `change`, `convert`, `erw`, `set_option`, seam, `instance` or `@[simp]`;
  - bare `simp`/`simpa` calls are terminal, and names follow Mathlib.

  **Optional, not required:** (a) `valuation_uniformizerUnit_pow_mul` restates
  `map_mul`/`map_pow`; (b) the five-line layer-norm hypothesis is repeated in four signatures, and
  a named `Prop` would shorten them; (c) the conjunction-valued counting lemmas
  (`… ≠ 0 ∧ … ≤ …`) could be split, or carried by `FiniteIndex`; (d) `artinSchreierRange` and
  `artinSchreierSymbol` are stated for any field of characteristic `p` but live in `LocalField`.
- Blueprint DAG: **FAIL (sent back).** Re-anchor `SeparableClosure.artinSchreierChar_apply_eq_one_iff`
  at `def:artin-schreier-character`: move it from the `\lean{}` list of
  `thm:artin-schreier-character` (L2163–2164) to that of the def (L2142–2147), and change its
  `-- blueprint:` comment (`ArtinSchreier.lean` L327). The six reachable edges are info.
- Task files: lcft-96 `complete` is right (its Completion rule holds: the hole is sorry-free and
  axiom-clean, no sub-node sorry, gate PASS). lcft-94 and lcft-95 `complete` are right too: their
  consumers are axiom-clean. lcft-96's `depends_on` (lcft-90, lcft-10, lcft-31) mirrors the
  sub-graph's edges into other tasks, and rightly omits lcft-95 (a cycle). The notes' measured
  claims were reproduced: 5168 jobs, 914/0, census 1 → 0, strict 0 / soft 20, 32 pages, nothing
  written to the shared tree.

**Annotation audit** (on `43f5195`): 20 soft sites under 15 keys, no unannotated site, no orphan
key, and 3 `removable:false` keys covering 4 sites. No strict marker anywhere, and none in the new
modules, so `annotations.json` is unchanged. CFT_clean's ledger (`/tmp/reshape-proof/TechDebt.md`,
last commit `9e25e90e9`, mtime 2026-10-30) is unchanged since the last sync, and its marker
classes are the ones mirrored above.

**Lessons** (folded into Part II).
- Grep `Valuation/Basic.lean` before stating a valuation fact (mirror item).
- An inverted anchor cannot be fixed by an edge; move the helper to the earlier node (*Auditing a
  node's `\uses{}`*).
- The closure delta certifies all of a contribution's imports in two compiles (*Import hygiene*).
- Do not run `lake` in parallel against the shared packages; make the scratch directory in its own
  step (*Lake / repository layout*).
- The Artin–Schreier techniques: an abstract reciprocity input, counting instead of Schmid, a
  relative index bounded by a surjection of sets, the conductor bound from `[a, a) = 0` (*The
  Artin–Schreier step*).

**Debt added:** strict 0; soft 0; unscanned 1 item (sent back); in Part IV, the `IsAdicComplete`
idiom's sixth copy (load-bearing) and two pointwise sites for the base-field unit API.
**Removed:** none. **Net delta vs `main@4552344`:** strict 0 → 0, soft 20 → 20, unscanned +1
(to be retired by the revision). **Frontier:** 1 → 0 with no scaffold: the repository is
sorry-free. `annotations.json`: unchanged.

### 2026-11-01 — task lcft-96-artin-schreier, revision 1 (re-review of `c8e4ca8`; verdict approve)

**Scope.** Two revision commits on `8c615b4` (the first review's ledger commit), on
`main@4552344`. `main` has not moved, so the merge is a fast-forward.
- `743b67c` (Lean and blueprint): the four required fixes, verbatim, and the feedback's optional
  items (a)–(c). The feedback letters them (a) `valuation_uniformizerUnit_pow_mul`, (b) a named
  layer-norm predicate, (c) six direct `\uses` edges, (d) split the conjunctions, (e) the
  namespace. The first-review log entry above letters its optional list differently: its (c) and
  (d) are the feedback's (d) and (e). (d) and (e) were not taken: both rename API that the
  blueprint cites, and they fit the upstream move (M11).
- `c8e4ca8`: the task notes' "Revision 1" block. `depends_on` gains lcft-13 and lcft-80 (both
  `complete`), the owners of the new direct edges of `thm:local-reciprocity-layer`'s proof.
  `status` stays `complete`.

`git diff --stat 8c615b4..HEAD`: 5 files, +142/−92. Against `origin/main...HEAD`: 13 files,
+2277/−69. Lean: two declarations deleted (`valuation_one_add_eq_one`,
`valuation_uniformizerUnit_pow_mul`), one added (`KillsLayerNorms`), and four signatures
shortened to `(hr : KillsLayerNorms r)`. `Reciprocity.lean` is untouched since `43f5195`.

**Gate.** Re-run in full on `c8e4ca8`: `LOCAL-CFT GATE PASS`, exit 0 (12:36–12:49).
- Build green, 5168 jobs. Every build warning is in the `cft` dependency; there are 0 in project
  modules.
- Census 0 ≤ baseline 0. The dashboard is fresh and agrees (0), and the aggregator is OK.
- `AXIOM SWEEP PASS — 924 project decls scanned, 0 use sorryAx`. The 914 → 924 rise is
  accounted for exactly in the mirror paragraph.
- Anchoring and naming OK; 0 own-module notices. `generate.py` leaves `SUMMARY.md`
  byte-identical and the worktree clean. `tend-task verify tasks`: valid.

**Independent checks.** A plain probe importing the root, compiled with `lake env lean` and the
lakefile options, 3 s. Its sorried negative control gives `[sorryAx]`, and its closing
`example : (1 : ℕ) = 2 := rfl` fails, the probe's only error.
- *Axioms.* `[propext, Classical.choice, Quot.sound]` on the hole,
  `containsNormSubgroup_of_index_eq_charP_of_denseRange`, `KillsLayerNorms`, the four symbol
  lemmas that take it (and `artinSchreierSymbol_eq_one_iff`), and the counting theorem. Also on
  every changed Counting declaration (`one_add_ne_zero_of_valuation_lt_one`,
  `mem_higherUnitGroup_iff`, `valuation_pow_mul_le_of_mem_poleSubgroup`,
  `relIndex_poleSubgroup_succ_ne_zero`, `relIndex_higherUnitGroup_sup_le`,
  `higherUnitGroup_sup_le_succ`) and on Hensel for `℘`. Also on the re-anchored
  `artinSchreierChar_apply_eq_one_iff`, `fixingSubgroup_le_ker_artinSchreierChar`,
  `artinSchreierCharAb`, `irreducible_X_pow_sub_X_sub_C`, the `Hom` count, the layer lemma,
  `denseRange_localReciprocityMap`, and the four consumers certified at lcft-94/95.
- *The predicate.* `#check @LocalField.KillsLayerNorms` is `{K : Type u_1} → [Field K] →
  (Kˣ →* profiniteAbelianization Gal(Kˢᵉᵖ/K)) → Prop`. `#print` shows the old binder
  verbatim: `∀ U, ∀ x ∈ (Units.map (Algebra.norm K)).range, abelianizedProj _ U (r x) = 1`, with
  the norm from `fixedField U`.
- *Deletions.* Both deleted helpers are absent from the environment. Outside the review records
  and the task notes, no reference to either remains in the tree.
- *The hole.* An `example` with `main`'s full binder list typechecks against the constant.
- *`\uses` walk over the 64 declarations of the 13 nodes:* 179 direct and 95 same-node edges,
  0 reachable-only, 0 unreachable, nothing unmapped. The worker's "94 + 1 unmapped `_private
  …match_1_1`" is the same 95 once the `_private` prefix is stripped. There is no undefined
  label and no cycle, and the inverted anchor is gone.
- *Whole-blueprint walk:* all 432 `\lean{}` names resolve, and all 132 nodes are `\leanok`. The
  23 pre-existing unreachable pairs, none in the lcft-96 sub-graph, are triaged in the new Part IV
  follow-up.
- *PDF.* `git archive HEAD blueprint/src`, unpacked as `$T/src`, then `latexmk -pdf
  -interaction=nonstopmode -halt-on-error print.tex`: rc 0, 32 pages, no undefined reference or
  pending rerun.
- *Code.* 62 declarations in the three modules (24 · 27 · 11), plus one new and one changed
  declaration in `Reciprocity`. Every one has a docstring and a `-- blueprint:` comment, all
  lines are ≤ 100 codepoints, and `git diff --check` is clean. There is no `change`, `convert`,
  `erw`, `set_option`, seam, `instance`, `@[simp]`, `attribute` or `ring_nf`, and every bare
  `simp`/`simpa` closes its own sub-block.
- *Scratch measurements* (copies in `/tmp`, lakefile options, one at a time):
  - the `Reciprocity` L782–785 fix compiles, and its negative control fails at L783;
  - the `classical` in the parametric step is not load-bearing;
  - the `classical` in `splits_X_pow_sub_X_sub_C` is load-bearing (`DecidableEq E` fails at
    L105 and L107);
  - old/new local-constant diffs of the three modules give the sweep accounting.

  All of these are recorded in the mirror's unscanned items.
- *Shared tree.* This review wrote nothing under `/tmp/reshape-proof` outside `.git`. The `.git`
  hits in the 10 packages are the remote-URL rewrite of every lake call. One seamcache JSON
  (`.lake/seamcache/CFT…Duality.HomRepPrimeToPTorsion.…json`) is newer than the gate start, but
  it was written at 13:02:22, two minutes after this review's last Lean process exited
  (13:00:29). No project module imports that CFT module, and the box runs other agents, so it is
  not this review's.

**Checks.**
- Gate: PASS.
- Faithfulness: PASS. The 64 statements were re-read against the 13 nodes, re-confirming the
  first round. The revision's changes:
  - `KillsLayerNorms` is the node's new "kills the layer norms" clause
    (`def:artin-schreier-symbol`), verbatim the old binder, so the four shortened signatures state
    the same thing;
  - the re-anchored lemma matches the def's new sentence "χ_a(σ) = 0 iff σ fixes α_a";
  - the rewritten statements of `thm:artin-schreier-symbol` and
    `thm:artin-schreier-norm-subgroup-of-reciprocity` cite the definition and restate it
    correctly;
  - the hole's signature is unchanged.
- Stack: PASS, unchanged: `profiniteAbelianization`, `abelianizedProj`, and `rec` through
  CFT_clean's finite-layer lemmas.
- Copying: PASS.
- Genuineness: PASS. Sweep 924/0. The two hypotheses of the parametric step are discharged by
  proved theorems, and the counting argument has its indexing right: pole order `k` ↔
  `U^{(k+1)}`, and both sides jump exactly when `p ∤ k + 1`.
- Quality: PASS. The four required fixes landed verbatim. Optional (a)–(c) were taken cleanly,
  and (a)'s one awkward use (a right-to-left `← map_pow`) was restated forwards rather than
  forced. Two info items, measured and not requested: the inline `OpenNormalSubgroup` literal
  (justified: the repo lemma is out of the import closure and universe-monomorphic) and one
  removable `classical`.
- Blueprint DAG: PASS. The walk is clean, the PDF builds, there are no cycles.
- Task files: lcft-96 `complete` is right. lcft-94 and lcft-95 `complete` are unchanged since the
  first round and remain right.

**Annotation audit** (on `c8e4ca8`): 20 soft sites under 15 keys, no unannotated site, no
orphan key, 3 `removable:false` keys covering 4 sites, and no strict site. `annotations.json` is
unchanged, and consistent with this ledger, because no item recorded here has a scanned marker.
CFT_clean's ledger (`/tmp/reshape-proof/TechDebt.md`, last commit `9e25e90e9`, mtime
2026-10-30 09:37) is unchanged since the last sync, and its marker classes are the ones mirrored
above.

**Lessons** (folded into Part II).
- Name a repeated hypothesis binder as a `def … : Prop`. Check its variables with `#check @`,
  expect no consumer edits, and expect the predicate's node in each consumer's proof `\uses`
  (*The Artin–Schreier step*).
- When `← map_pow` would hit a second factor, state the hypothesis so that it rewrites forwards.
  Pin `zpow` exponents with `show … by omega`, not `ring_nf` (*The Artin–Schreier step*).
- In a `\uses` walk, an edge carried only by another declaration's `_proof_i` is an aux-cache
  artifact. The whole blueprint walks in one probe, and every unreachable pair should be tested
  for a reverse path (inverted anchor) before it is reported (*Auditing a node's `\uses{}`*).
- Reviewer discipline. Measure a suggested repair before writing it down. Two of this review's
  own draft notes failed that test and were corrected before commit:
  - a `classical` assumed redundant is load-bearing;
  - a proposed one-move re-anchoring of `integerMulSemiringAction` would have been a design
    change: its 12 users' only cycle-free common ancestor is `thm:finite-ext-local-field`.

  So were an unmeasured owning-task list and a sweep-count reconciliation that did not add up.

**Debt added:** strict 0; soft 0. Unscanned: two info items from this task (not requested).
Two pre-existing items now recorded: lcft-94's `map_one_add_of_lt` re-derivation, split out with
a reviewer-verified fix, and the Part IV `\uses` repair follow-up (23 pairs on `main`).
**Removed:** the lcft-96 unscanned item (a duplicated `Valuation.map_one_add_of_lt`, its two
in-file re-proofs, and two `ring_nf`-then-`rw` normalisations), plus the optional
`valuation_uniformizerUnit_pow_mul` restatement. **Net delta vs `main@4552344`:** strict 0 → 0,
soft 20 → 20. Unscanned: the lcft-96 item was added and retired within the task (net 0), and
there are 2 info items (+2, not requested). **Frontier:** 1 → 0 with no scaffold: the repository
is sorry-free. `annotations.json`: unchanged.

### 2026-11-01 — task lcft-u0-upstream-prep (review of `cabbed4`; verdict request_changes)

**Scope.** One worker commit, `cabbed4`, on `main@c37a384` (the lcft-96 merge `dbe0129` plus the
operator's commit filing lcft-u0). `git diff --stat origin/main...HEAD`: 23 files, +2970/−1, all
under `tasks/`: 22 new task files `lcft-u10..u44-*.yaml` (all `status: open`) and the lcft-u0
notes (`status: complete`). No Lean, blueprint, dashboard, baseline, script or ledger change. Like
lcft-02, this is a meta-task: the deliverable is the task DAG, so the checks are on the task files.

**Gate.** Re-run in full on `cabbed4`: `LOCAL-CFT GATE PASS`, exit 0 (14:46–15:00).
- Build green, 5168 jobs; every build warning is in the `cft` dependency.
- Census 0 ≤ baseline 0; the dashboard is fresh and agrees (0); the aggregator is OK.
- `AXIOM SWEEP PASS — 924 project decls scanned, 0 use sorryAx`, the same count as at `c8e4ca8`
  (no Lean change).
- Anchoring and naming OK; 0 own-module notices. `generate.py` leaves `SUMMARY.md`
  byte-identical.
- `tend-task verify tasks`: valid. All 22 files parse (`yaml.safe_load`), each file name is its
  `id`, and every `depends_on` resolves. The DAG is the one the notes give (roots u10–u17, u20,
  u30, u31, u40–u43; longest chain 4, u11 → u33 → u34 → u35 or u37).

**Independent checks of the tasks' measured claims** (scratch files under `/tmp/u0rev`,
`lake env lean` from the root, lakefile options):
- *Soft sites.* 20 sites under 15 keys, at the lines the Track A tasks cite (Basic L544; Layers
  L58/L195/L306; Galois L84/L112; Order L391/L423/L450/L471/L658; InvariantMap.Unramified L239;
  UnitsCohomology L470/L479/L482/L626/L641; Unramified.Basic L200/L722; MaximalUnramified L168).
  The 16 removable sites (12 keys) are each owned by exactly one Track A task (1+3+2+1+1+5+2+1),
  and the 4 idiomatic `convert` closers are excluded.
- *`#lint in LocalClassFieldTheory`*: "Found 3 errors in 434 declarations (plus 490 automatically
  generated ones) … with 15 linters", the three `unusedArguments` of lcft-u31 (7 s).
- *Namespaces.* 35 `_root_.` declarations in 8 files (13/6/5/4/3/2/1/1, in the nine namespaces
  lcft-u30 §5 lists), and exactly the 12 root-namespace declarations it lists (a
  namespace-tracking scan).
- *Other claims.* All 22 files carry `Authors: Local Class Field Theory contributors`, and none of
  the 21 content modules has `## Main definitions`, `## Main statements` or `## References`. The
  8 `rightUniformSpace` lines (lcft-u32) and the 6 `IsScalarTower K (fixedField …)` lines
  (lcft-u33) are where stated. `Mathlib/Algebra/Group/Units/Action.lean` is absent at the pin.
  `groupCohomology.functor` is `@[simps]` (`functor_map`) with only a `PreservesZeroMorphisms`
  instance. Every helper named in lcft-u41's sweep exists in the stated file. seamcheck's flags
  and behaviour (`--upstream superset`, `--cache none`, default `--timeout 1500`, probes in
  `.lake/seamcheck/`, "ours" = `CFT.*`) are as the Track A tasks describe.

**Checks.**
- Gate: PASS.
- Statement faithfulness: n/a (no Lean or blueprint change). The tasks pin statements, allow only
  generalisations, each with its condition (lcft-u31's unused instances, lcft-u34's `Type` →
  `Type*`, lcft-u33's proof-irrelevant statement-level `haveI`s), and route headline renames to
  the reviewer.
- Stack: PASS (n/a). Track C/D keep CFT_clean-dependent declarations out of the Mathlib proposals.
- Copying: PASS (n/a).
- Genuineness (the Track A honesty design): PASS in substance. A term that crosses the same seam
  by default-transparency unification is a relocation, not a removal (Part I §2.4; CFT_clean
  §8). The reviewer re-read the six affected keys against their own notes and agrees (the mirror's
  re-classification paragraph). The oracle is the gap: fix 3.
- Quality of the task set: FAIL, three fixes, each small:
  1. *lcft-u20 cannot keep the Lean-side anchors honest.* Re-anchoring moves the `-- blueprint:`
     comment with the `\lean{}` entry (lcft-96 revision 1, `743b67c`, did both for
     `artinSchreierChar_apply_eq_one_iff`). `SeparableClosure.exists_units_fixedField_eq` carries
     `-- blueprint: thm:layer-coeff-iso` (`Foundations/Layers.lean` L104), and the preferred
     re-anchoring of `exists_openNormalSubgroup_coe_eq`/`fixedField_inf` would leave
     `-- blueprint: thm:brauer-split` at `InvariantMap/Basic.lean` L805/L815. As written, u20
     forbids any Lean change, and its diff-hygiene check reads only `content.tex`.
  2. *lcft-u35's placement is infeasible.* `uniformizerUnit` and `addVal_uniformizerUnit`
     (`UnitsCohomology/Basic.lean` L151/L158, `thm:units-split`) are invisible from
     `Foundations/Basic.lean`, which holds `ker_addVal` (L214) and imports no project module. So
     "`valuation_eq_zpow_addVal` … moves beside `ker_addVal`, name unchanged" cannot be done with
     its statement unchanged. And anchoring a `uniformizerUnit`-using API at `ker_addVal`'s node
     `thm:addVal-surjective-ker`, which reaches only `def:normalized-valuation`, `def:dvr-addVal`
     and `def:local-field`, is a new unreachable pair. The source was this ledger's own Part IV
     text, corrected in this commit.
  3. *Track A's evidence oracle is the weak one.* Item (iii) accepts "the replaced step elaborates
     with `with_reducible` in front" as proof of a non-relocation. CFT_clean Part II §20 lists
     the tactic-level `with_implicit` probe among the *Oracles that do not work*: it misses seams
     in application arguments, where the elaborator raises transparency (`exact ⟨…, rfl⟩`,
     `rw [show … from rfl]` and `obtain` pass it), and `with_reducible` is a probe of the same
     kind. The seamcheck row of the touched declaration, before and after, should be the
     required evidence, with `with_reducible` as a pre-filter.

  Info, not required: (a) lcft-u14 could warn that Mathlib declares `functor` and its
  `PreservesZeroMorphisms` instance under `respectTransparency false`: a strict flag for a soft
  site is a net loss (but see the measurement below). (b) The commit lists of lcft-u32, u34, u35
  and u37 omit `blueprint/src/content.tex`, which they may edit. (c) lcft-u36 depends only on
  lcft-u30, so docstrings written first may cite helpers that lcft-u34 moves later; lcft-u37
  covers renames, lcft-u34 does not say it. (d) The notes call the high-priority tasks "the tasks
  others wait on", but u10, u12, u14, u16 and u17 (waited on by u37) and u40–u43 (by u44) are
  default.
- Task file: lcft-u0 `status: complete` is premature while fixes 1–3 are open.
- Debt ledger: updated and committed (this entry, the mirror, Part II, Part IV, annotations).

**Reviewer measurement for lcft-u14 / M13** (scratch `/tmp/u0rev/Additive.lean`, not committed).
The pin has no `(groupCohomology.functor k G n).Additive`, but it compiles **without any flag**,
two ways, both axiom-clean:
- `Functor.additive_of_iso` along
  `NatIso.ofComponents (fun _ => Iso.refl _) …` from
  `cochainsFunctor k G ⋙ HomologicalComplex.homologyFunctor _ _ n` (naturality:
  `simp only [Functor.comp_map, Iso.refl_hom]` then `rfl`);
- directly, `map_add` from `(cochainsFunctor k G).map_add` and
  `simp only [functor_map, map, h, HomologicalComplex.homologyMap_add]`, closed by `rfl`.

The closing `rfl` of the direct form fails under `with_reducible`: the `+` is on
`(functor k G n).obj A ⟶ (functor k G n).obj B` against
`homology (inhomogeneousCochains A) n ⟶ …`. So the instance's own proof carries the defeq, which
is where it belongs (API at the definition). A first attempt, `rw [Functor.map_add (F :=
cochainsFunctor k G)]` after `simp only [functor_map, map]`, found no instance of the pattern, and
Lean noted that the target is not type-correct at the `implicit` transparency level: the same
seam. Recorded in the key's annotation note for lcft-u14 and lcft-u41.

**Annotation audit** (on `cabbed4`, before and after this commit's `annotations.json` edit): 20
soft sites under 15 keys, no unannotated site, no orphan key, 3 `removable:false` keys covering 4
sites, no strict site. The edit appends to the note of each of the 12 removable keys its
classification (relocation or genuine) and its owning task, and points `needs` at that task. No
key is added, deleted or re-classified as `removable:false`. `SUMMARY.md` is byte-identical
after regeneration. CFT_clean's ledger (`/tmp/reshape-proof/TechDebt.md`, last commit `9e25e90e9`,
mtime 2026-10-30 09:37) is unchanged since the last sync, and its marker classes are the ones
mirrored above.

**Lessons** (task authoring; the soft-debt one is folded into Part II).
- A blueprint-only task that re-anchors must still allow the `-- blueprint:` comment edit of
  each re-anchored declaration, and check it.
- Before writing "move X beside Y", check the import order: a declaration whose statement
  mentions a constant from a downstream module cannot move upstream with its statement unchanged.
  The ledger's own follow-up text had this wrong, and the generated task copied it.
- A soft retirement is honest only by a term-level oracle (seamcheck), not by a tactic-level
  probe (CFT_clean §20). Several retirements this ledger accepted earlier describe their fix as
  default-transparency unification, so they may be relocations (Part II, *Soft debt*, first
  bullet). They are noted there and not re-opened unmeasured.

**Debt added:** none. **Removed:** none. **Net delta vs `main@c37a384`:** strict 0 → 0, soft
20 → 20. Unscanned: unchanged. **Frontier:** 0 → 0 (sorry-free). `annotations.json`: 12 notes
extended, 0 keys added or deleted.

---

### 2026-11-01 — task lcft-u0-upstream-prep, revision 1 (re-review of `8ccb064`; verdict approve)

**Scope.** `origin/main...HEAD` is `c37a384..8ccb064`, three commits:
- `cabbed4`: 22 task files and the lcft-u0 notes;
- `fd6b48e`: this ledger's commit for the first review;
- `8ccb064`: revision 1.

`git diff fd6b48e 8ccb064` covers 17 files under `tasks/`, +836/−166: the lcft-u0 notes and 16
generated tasks (u10–u17, u20, u31–u37). There is no Lean, blueprint, dashboard, baseline, script
or ledger change, and every added line has at most 100 characters.

**Gate.** Re-run in full on `8ccb064`: `LOCAL-CFT GATE PASS`, exit 0.
- Build green, 5168 jobs. All 103 build warnings are in `CFT/`; the two other `warning:` lines
  are lake's known "mathlib: repository has local changes" (deleted non-Lean files only).
- Census 0 ≤ baseline 0; the dashboard is fresh and agrees; `SUMMARY.md` is byte-identical; the
  aggregator is OK.
- `AXIOM SWEEP PASS — 924 project decls scanned, 0 use sorryAx`. Anchoring and naming OK; 0
  own-module notices.
- `tend-task verify tasks`: valid. The 23 `lcft-u*` files parse, each `id` is its file name,
  and every `depends_on` resolves. The longest chain is 4. The `high` set is exactly the eight
  transitive prerequisites of lcft-u35, as the corrected notes say.

**The three fixes, checked** (scratch under `/tmp/u0rev1r`; probes one Lean job at a time):
1. *lcft-u20 and lcft-u34, anchor comments.*
   - The comment lines are where the tasks say. `Foundations/Layers.lean` L104 has
     `thm:layer-coeff-iso`, above `exists_units_fixedField_eq`. `InvariantMap/Basic.lean` L805
     and L815 have `thm:brauer-split`. `Unramified/Basic.lean` L96 has none. `Reciprocity.lean`
     L105 and L152 have `thm:local-reciprocity-ker`.
   - The tree has 370 `-- blueprint:` lines.
   - The Constraints, acceptance 3, Protocol, Dependencies, summary and commit list agree with
     each other. Acceptance 3 checks the `.lean` lines against the merge base and greps each
     moved declaration (the converse check).
   - The gate's anchoring check reads only sorried declarations, so acceptance 3 is the only
     check a moved comment gets. Spelling it out was right.
2. *lcft-u35, placement and anchors.*
   - Every line, anchor and import fact holds. The in-file site is L500. The five site
     declarations are anchored at the five nodes the task names.
   - An independent textual `\uses` closure of `content.tex` (135 nodes, 350 edges, acyclic, and
     still acyclic with lcft-u20's twelve edges) reproduces every reachability claim. The closure
     of `thm:addVal-surjective-ker` is {`def:normalized-valuation`, `def:dvr-addVal`,
     `def:local-field`}. The four site nodes reach both targets, and
     `thm:exists-tateTrivial-units-subgroup` reaches neither, with or without the twelve edges.
   - That node and `thm:open-finite-index-separate` have exactly the seven common ancestors
     listed. Neither target reaches the node, so option (2)'s edge is cycle-free.
3. *Track A oracle (u10–u17).*
   - The shared block is byte-identical across the eight files, apart from module, declarations
     and task id.
   - `seamprobe.probe` returns `(rows, output, timed_out)`, its `main` truncates at 400
     characters, and its script goes to `.lake/seamprobe-<module>.lean`, as the tasks say.
   - Both CFT_clean citations check out: Part II §20, *Oracles that do not work*; and Part III
     §G9, the `deflation_thirdIso_naturality_negOne` revert after a `with_reducible exact` probe
     had passed it.
   - Run as written, the snippet reproduced the recorded before-rows exactly for 7 of the 11
     Prop-typed touched declarations, all `captured` and `default-ok`. They are
     `moduleFinite_integer` (4, 5 s), `groupCohomology.map_id_zsmul_apply` (3, 4 s),
     `exists_pow_eq_self_sub_mem_of_isAdicComplete` (`Nat.rawCast`) and `frobenius_restrict`
     (18; 13 s together), `norm_units_surjective` (26, the same order; 8 s),
     `FiniteField.tateTrivial_units` (37, 46 s) and `exists_isSplittingField_finrank_eq` (14,
     71 s).
   - `unitsFiltrationGradedSuccIso` gives no row. The superset command as written finishes
     `Foundations.Basic` with `completed: true, checked: 29` in 9 s, and the superset row of
     `moduleFinite_integer` has 23 constants.
   - `Functor.Additive` is Prop-valued and seamcheck takes `defnInfo` constants of Prop type, so
     lcft-u14's request for the new instance's own row is well-posed.
4. *Info items (a)–(d):* all applied. Mathlib's flags (`Functoriality.lean` L531 and L542) and
   the `@[simps]` lemma `functor_map` are as stated. The two flag-free routes in lcft-u14 are
   copied correctly from the first review's measurement.

**Checks.**
- Gate: PASS.
- Statement faithfulness: PASS (n/a). The revision changes no Lean or blueprint file, and the
  tasks pin statements: lcft-u35 now says "name and statement unchanged" for the moved
  declarations.
- Stack: PASS (n/a).
- Copying: PASS (n/a).
- Genuineness of the Track A honesty design: PASS. The required evidence is the term-level
  oracle, the minimised row before and after. `with_reducible` is a pre-filter, and the cases
  that cannot be measured go to the reviewer.
- Quality of the task set: PASS. One info item, not sent back: the probe snippet prints
  `name`, `status` and `needs`, but not `captured` or `default`, which its own escalation
  paragraph reads. NOT-CAPTURED rows are common here (3 of the 14 FAIL rows of
  `Foundations.Basic`). The Part II oracle bullet now says to print both. The Track A tasks cite
  that bullet as background, and the reviewer re-takes each after-row with both fields.
- Task file: lcft-u0 `status: complete` is right now.
- Debt ledger: updated and committed (this entry, the mirror, Part I §1, Part II, Part IV,
  annotations).

**Recorded from the measurements** (the mirror's paragraph, Part I §1, Part II):
- The crossing behind `FiniteField.tateTrivial_units` is `Rep.norm`, `Representation.norm` and
  `Rep.applyAsHom`. It is not the `ConcreteCategory.hom (ModuleCat.ofHom …)` wrapper that the
  first review's re-classification named: no wrapper constant is in the minimised row. The
  verdict stands on the corrected account.
- A first measured seam on one of this repo's own definitions: `LocalField.inertiaDeg`, needed
  by `exists_isSplittingField_finrank_eq` (minimised row). Neither the scanner nor seamcheck's
  "ours" counts such seams. Not filed: a census is an operator decision.
- Sixteen of the 370 `-- blueprint:` lines name a node whose `\lean{}` list does not hold the
  declaration below them. They sit on helpers that no list holds (5 in
  `InvariantMap/Unramified.lean`, 11 in `Unramified/Basic.lean`) and name the node each helper
  serves. That is a second convention beside "the node that lists the declaration". It is
  input for lcft-u30 §3's comment policy and not a defect of this contribution: lcft-u20 checks
  only the declarations it moves.

**Annotation audit** (on `8ccb064`, before and after this commit's `annotations.json` edit):
- 20 soft sites under 15 keys, no unannotated site, no orphan key, 3 `removable:false` keys
  covering 4 sites, no strict site.
- The edit appends to the note of each of the 12 removable keys its measured minimised before-row
  (or, for `unitsFiltrationGradedSuccIso`, the fact that it has none). No key is added, deleted or
  re-classified.
- `SUMMARY.md` is byte-identical after regeneration: notes do not feed it.
- CFT_clean's ledger is unchanged since the last sync (commit `9e25e90e9`, mtime 2026-10-30
  09:37), and its marker classes are the ones mirrored above.

**Lessons.**
- Measure the constant a relocation crosses before naming it. A note's prose can name a constant
  that is not load-bearing (Part II).
- A snippet that prints a row must print every field its escalation rule reads.
- seamcheck at `--jobs > 1` can drop modules silently on a shared packages checkout (Part II,
  *Parallel `lake env` runs*). Read `completed` and `checked` first.

**Debt added:** none. **Removed:** none. **Net delta vs `main@c37a384`:** strict 0 → 0, soft
20 → 20. Unscanned: one project-definition seam measured and recorded, not counted.
**Frontier:** 0 → 0 (sorry-free). `annotations.json`: 12 notes extended, 0 keys added or deleted.

### 2026-11-01 — task lcft-u20-blueprint-uses-repair (review of `e822d01`; verdict approve)

*Placement.* This entry sits above the lcft-u11 entry, although it was written after it. Both
branches start at `3be5401`, and lcft-u11 (`cd61bea`) reached `main` first. Two insertions at
the end of Part III conflict at merge time (measured with `git merge-file`), and a conflict
sends the branch back to its worker. With unchanged lines between the two insertions, the merge
is clean (measured on `cd61bea`).

**Scope.** `origin/main...HEAD` is `3be5401..e822d01`, six worker commits: `6f15582` (the walk
script), `223f407` (the repair as filed: 3 re-anchorings, 11 edges, 4 comment lines), `bb758f5`
(five deep-walk edges), `88004cf` (task notes), `936953b` (script hardening) and `e822d01`
(task notes). Files: `content.tex` +19/−18, the new `scripts/blueprint_uses_walk.py` (621
lines), the task file, and one line in each of `Foundations/Layers.lean`,
`InvariantMap/Basic.lean` (two lines) and `Unramified/Basic.lean` (an added line). No
declaration, statement, proof, docstring, attribute or import changed. No ledger, dashboard or
baseline file changed.

**Gate.** Re-run in full on `e822d01`: `LOCAL-CFT GATE PASS`.
- Build green, 5168 jobs; census 0 ≤ 0; `SUMMARY.md` byte-identical; aggregator OK.
- `AXIOM SWEEP PASS — 924 project decls scanned, 0 use sorryAx`; anchoring and naming OK; 0
  own-module notices.
- The shared packages checkout shows only the known 89 deleted non-Lean Mathlib files.

**Checks** (scratch under `/tmp/u20r_*`):
- *Diff hygiene* (acceptance 3).
  - With every `\lean{…}` and `\uses{…}` list stripped, base and head `content.tex` agree line
    for line (1938 lines).
  - The two changed lines that do not open a list are continuation lines: the deleted
    `thm:brauer-split` line and the `thm:exists-tateTrivial-units-subgroup` proof line.
  - `\leanok` 209 → 209; the 147 labels are identical.
  - The `.lean` diff is the three re-anchored comment lines and the one added line. Each names
    the node that now lists its declaration (`grep -B2`).
- *The graph.* An independent parser finds 135 nodes, 132 with `\lean{}`, and 432 names. No name
  is anchored twice, no label is undefined, and there is no cycle. Edges: 350 → 366. The 16 added
  edges and the 5 moved names are exactly the ones in the task notes.
- *The walk* (acceptance 1).
  - The committed script reproduces the worker's figures (Part IV entry). An independent
    classifier over the same dump agrees.
  - Negative control: the same dump, classified against the `3be5401` graph, reproduces the
    `c8e4ca8` baseline and exits 1.
- *Artifacts.* All 14 carriers have instance-proof types (Part II). The six pairs are
  artifact-only, as the task asked to re-confirm.
- *Re-anchorings.* Every user node reaches the new node: seven for (a), two for (b), three for
  (c). Each body's anchored constants sit at nodes that the new node reaches: `def:local-field`
  for (a), none for (b), `def:galois-group` for (c).
- *The five extra edges.* Each carrier is real and anchored where its edge points:
  - `Rep.ofAlgebraAutOnUnits`, in `unitsRep`'s body;
  - `ContinuousCohomology.tateProfinite`, in the type of `tateNakayamaDuality`;
  - `krullTopology`, in the `≃ₜ*` types of `galMaximalUnramifiedEquivZHat` and others;
  - `ClassFieldTheory.QModZ`, in the type of `H2TrivialIntAddEquiv`;
  - `IsGalois.normalBasis_equivFun_smul`, via `normalBasisLatticeCoord_algEquiv` and
    `algEquiv_mem_normalBasisLattice`.

  The statement/proof placement follows the rule (Part II). Accepted: it is the same repair,
  found by a deeper walk, and `bb758f5` can be reverted on its own.
- *PDF* (acceptance 2). A fresh `mktemp -d` copy of `blueprint/src`, built with `latexmk -pdf
  -interaction=nonstopmode -halt-on-error print.tex`: rc 0, 32 pages, no undefined control
  sequence, no undefined reference, no LaTeX warning. The copy is deleted; the tree is clean.
- *Comments.* Of the 371 `-- blueprint:` lines, 355 name the node that lists their declaration.
  The other 16 sit on helpers that no list holds, the pre-existing set (lcft-u0 review).
- *Merge.* `git merge-tree` onto `main@cd61bea` (lcft-u11) is clean. The comment line survives
  above `exists_units_fixedField_eq`, and the merged tree's `SUMMARY.md` is byte-identical to
  `main`'s.
- Statement faithfulness: PASS. No statement changed.
  - (a) and (c) went where the task put them.
  - (b) went to one of the task's two named homes, chosen by a sound tie-break.
  - A better home for (b) exists. It is measured and recorded as a non-blocking follow-up (Part
    IV).
- Stack: PASS (n/a). Copying: PASS: an original stdlib script, no Lean proof text. Genuineness:
  PASS (n/a): no proof changed, and the axiom sweep is clean.
- Quality: PASS.
  - The script is stdlib-only. Its module docstring documents usage and exit codes, and its probe
    goes to a temporary directory. It reports parse and probe errors as exit 2.
  - The added lines of the script and the task file are at most 100 characters. The long
    `content.tex` lines are list lines, as elsewhere in that file.
- Debt ledger: updated and committed (this entry, Part II and Part IV).

**Mirror.** Not edited on this branch.
- The branch's `SUMMARY.md` (soft 20, strict 0) matches the mirror as synced at `8ccb064`.
- The merged tree's `SUMMARY.md` (soft 18) matches the mirror as the lcft-u11 review re-synced
  it on `main`. Editing the mirror here would only collide with that sync.
- Site↔key audit (the generator's `RE_CHANGE`, `nearest_decl` and `load_annotations`): 20 soft
  sites under 15 keys on the branch, 18 under 13 on the merged tree. In both there is no
  unannotated site, no orphan key and no strict site, and 3 `removable:false` keys cover 4 sites.
- CFT_clean's ledger is unchanged since the last sync (`9e25e90e9`, mtime 2026-10-30 09:37).

**Lessons** (Part II, *The committed walk*):
- Re-classify one dump against the merge base's graph: that is the negative control for a
  blueprint edit.
- Run `--deep`. The default walk sees neither through unanchored helpers nor into upstream
  anchors.
- A moved helper's candidate homes include its user nodes: take the common ancestor reflexively.
- Two reviews that append at the end of Part III from the same base collide. When the branch
  changes no count, leave the mirror alone, and keep unchanged lines between the insertions.

**Debt added:** none. **Removed:** none (scanned). Unscanned: the Part IV `\uses` follow-up is
retired (its 17 real pairs, plus 5 that the deep walk found). **Net delta vs `main@3be5401`:**
strict 0 → 0, soft 20 → 20 (18 → 18 on the merged tree). **Frontier:** 0 → 0 (sorry-free).
`annotations.json`: unchanged (no key added, deleted or re-noted).

---

### 2026-11-01 — task lcft-u11-soft-foundations-layers (review of `0a06af7`; verdict approve)

**Scope.** `origin/main...HEAD` is `3be5401..0a06af7`, two worker commits:
- `bdfa889` changes three files:
  - `Foundations/Layers.lean` (+14/−22), proof bodies only: the `IsGalois F_U L` step of
    `isGalois_fixedField_of_normal` (L175–198 → L175–190) and L306 of
    `layerIndex_eq_finrank` (now L298);
  - `annotations.json` (+1/−14): two keys deleted, and the `isDiscrete_unitsRep` note extended
    append-only, with `removable`/`cause` untouched;
  - `SUMMARY.md`, regenerated: soft 20 → 18, Layers 3 → 1.
- `0a06af7`: the task notes, `status: complete`.

No signature, blueprint, baseline or script change; no new declaration (the sweep count stays
924). The `IsScalarTower` lines that lcft-u33 owns are untouched. Every line of `Layers.lean` is
at most 100 characters long.

**Gate.** Re-run in full on `0a06af7`: `LOCAL-CFT GATE PASS`, exit 0.
- Build green, 5168 jobs. All 103 build warnings are in `CFT/`; the other two `warning:` lines
  are lake's known "mathlib: repository has local changes".
- Census 0 ≤ baseline 0. The dashboard is fresh and agrees; `SUMMARY.md` is byte-identical after
  regeneration. The aggregator is OK.
- `AXIOM SWEEP PASS — 924 project decls scanned, 0 use sorryAx`. Anchoring and naming OK; 0
  own-module notices.

**Independent measurements.** Rows were taken with `seamprobe.probe()`, minimised, printing
`captured`/`default`. The probes ran one at a time, alongside the gate's axiom sweep; the sweep
had started first, so no two `lake` start-ups raced. The before-rows come from a `git archive`
export of `main@3be5401` to `/tmp/u11rev-main`, with the shared packages symlinked, two project
modules built and no git metadata touched.
- *Before* (`main@3be5401`; no reviewer had measured these rows before), all `FAIL`, `captured`,
  `default-ok`, identical to the rows recorded at lcft-u0 revision 1:
  - `isDiscrete_unitsRep`: 14 needs;
  - `layerIndex_eq_finrank`: `Subalgebra.inclusion`, `IntermediateField.inclusion`;
  - `isGalois_fixedField_of_normal`: 15 needs, with `IntermediateField.fixingSubgroupEquiv`,
    `MulEquiv.symm` and `AlgEquiv.restrictScalars`.
- *After* (`0a06af7`, 102 s for the three), identical to the worker's:
  - `isDiscrete_unitsRep`: unchanged;
  - `layerIndex_eq_finrank`: unchanged (`layerIndex` is in neither row);
  - `isGalois_fixedField_of_normal`: 8 needs (`Subsemiring.subtype`,
    `IntermediateField.extendScalars`, `Subalgebra.inclusion`, `Antitone`,
    `Subfield.extendScalars`, `IntermediateField.inclusion`, `Subfield.toIntermediateField`,
    `Function.Surjective`). The three constants of the `change` are gone.
- *The local swap is a relocation (worker claim, reproduced).* On the `/tmp` copy, the `change` and
  its `rw` were replaced by `rw [coe_fixingSubgroupEquiv_symm_apply, ← AlgEquiv.mul_apply,
  mul_inv_cancel, AlgEquiv.one_apply]`, the `let`s kept. It builds, and its row is the
  before-row: 15 needs, the three constants included. The restructure was necessary.
- *The gained `Function.Surjective` has a cure* (optional; Part II, *Soft debt*). A
  `he.forall.2` variant on the `/tmp` copy builds, and its row is 7 needs, all from the
  before-row.
- `#print axioms` (plain probe importing the built `Layers`, lakefile options) of
  `isDiscrete_unitsRep`, `isGalois_fixedField_of_normal`, `layerIndex_eq_finrank`,
  `layerIndex_ne_zero`, `layerMulEquiv` and `layerCoeffUnitsHom`: `[propext, Classical.choice,
  Quot.sound]`. The same file reproduces the worker's site-3 claim (`simp only
  [Rep.ofAlgebraAutOnUnits, Rep.ofMulDistribMulAction_ρ_apply_apply]` after `intro a`: "`simp`
  made no progress"), and its negative control (`(1 : ℕ) = 2 := rfl`) fails.
- The Mathlib facts behind the kept site were checked at the pin:
  - `Algebra/Algebra/Equiv.lean` L730: `smul := fun f => Units.map f`;
  - `Algebra/Group/Action/Units.lean` L150: `mulDistribMulActionRight`, an `abbrev`;
  - `FieldTheory/KrullTopology.lean` L261: `stabilizer_isOpen_of_isIntegral` ends with
    `convert …; ext g`;
  - `FieldTheory/Galois/Basic.lean` L272/L277: `coe_fixingSubgroupEquiv_apply` and
    `_symm_apply`, both `rfl`;
  - CFT_clean `Axioms.lean` L75: `attribute [implicit_reducible] layerIndex`.
- The worker's superset overview `/tmp/lcft-u11-seam.json` has `completed: true, checked: 14,
  ok 5, fail 9, not_captured 0, timed_out 0, partial 0`, as its notes say.

**Checks.**
- Gate: PASS.
- Statement faithfulness: PASS. No statement changed. The three touched declarations still match
  their nodes (`thm:open-subgroup-fixed-field`, `thm:layer-index`, `thm:units-rep-discrete`,
  re-read). The new proofs use no project constant they did not use before, so no `\uses` edge
  is owed.
- Stack: PASS (n/a; `layerIndex` is CFT_clean's).
- Copying: PASS. Mathlib API only.
- Genuineness: PASS. The retirements meet the Track A bar: no constant of the site is in the
  minimised after-row, and the one gained constant is explained. Both retirements are measured,
  and the minimal swap was rightly rejected as a relocation. The kept site's note is accurate
  where reproduced.
- Quality: PASS. The new proof is 8 lines shorter, has no `let`s and no inverse bookkeeping, and
  its two comments say what the steps do. Two nits, not sent back: the optional
  `Function.Surjective` cure, and that `rw [IntermediateField.mem_fixingSubgroup_iff,
  coe_fixingSubgroupEquiv_apply]` qualifies one name and not the other under
  `open IntermediateField`. That mix was in the file already.
- Task protocol: PASS. The edits stay inside the two named proofs. `MulAction.stabilizer_units_eq`
  was not added, because it would have no user, and lcft-u41's text allows either outcome. The
  kept key stays `removable:true`, with no re-classification by the worker. `status: complete` is
  right: the deliverable allows a kept site with a measured note.
- Debt ledger: updated and committed (this entry, the mirror, the open-items list, Part II ×2,
  Part IV, annotations).

**Annotation audit** (on `0a06af7`, before and after this commit's `annotations.json` edit):
18 soft sites under 13 keys, no unannotated site, no orphan key, 3 `removable:false` keys
covering 4 sites, no strict site. The edit appends the reviewer's confirmation to the
`isDiscrete_unitsRep` note and gives the key a `needs` entry for the unfiled carrier fix. No key
is added, deleted or re-classified. `SUMMARY.md` is byte-identical after regeneration (notes and
`needs` do not feed it).

**Lessons** (folded into Part II).
- A named lemma at the site is necessary, not sufficient. The local swap to
  `coe_fixingSubgroupEquiv_symm_apply` removed the marker and left the row identical, because
  sibling steps crossed the same unfolding. Write the elements as images of the forward map and
  identify them once.
- Use a definition's equation lemma for a `change` that unfolds an `implicit_reducible` def: it
  is not a seam, and the row does not move.
- When a ledger says a lemma "would make it a one-liner", check that the goal contains the
  lemma's left-hand side. Here it did not: the claim stood in Part IV and two notes since lcft-13,
  and the first measurement refuted it.

**Debt added:** none. **Removed:** 2 soft sites under 2 keys
(`Foundations.Layers::change::layerIndex_eq_finrank`, `…::isGalois_fixedField_of_normal`).
**Net delta vs `main@3be5401`:** strict 0 → 0, soft 20 → 18 (Layers 3 → 1); keys 15 → 13.
Unscanned: one Mathlib-def NOT-A-PI (`Function.Surjective`) replaces one of the same kind
(`Function.Injective`) in `isGalois_fixedField_of_normal`; neither is counted. **Frontier:**
0 → 0 (sorry-free). `annotations.json`: 2 keys deleted (worker), 1 note extended (worker and
reviewer), 1 `needs` added (reviewer).

### 2026-11-01 — task lcft-u14-soft-invariant-map-unramified (review of `f18cfc0`; verdict approve)

**Scope.** `origin/main` is `b3b2dbf` (lcft-u20); `origin/main...HEAD` is `cd61bea..f18cfc0`,
four worker commits:
- `bfb68e0` (on `3be5401`) changes three files:
  - `InvariantMap/Unramified.lean` (+1/−4), the proof body of
    `groupCohomology.map_id_zsmul_apply` only (L239–243 → L239–240);
  - `annotations.json` (−6): the key
    `InvariantMap.Unramified::change::_root_.groupCohomology.map_id_zsmul_apply` deleted;
  - `SUMMARY.md`, regenerated: soft 20 → 19, the `InvariantMap.Unramified` row gone.
- `c6af4d1`: the worker's merge of `main@cd61bea` (lcft-u11), `SUMMARY.md` regenerated (18 → 17).
- `4548d93` and `f18cfc0`: the task notes, `status: complete`; the second records a
  `git merge-tree` check against `b3b2dbf` (conflict-free).

No signature, docstring, blueprint, baseline or script change, and no new declaration (the sweep
count stays 924). The new line has 86 characters. The worker did not edit this file.

**Gate.** Re-run in full on `f18cfc0`: `LOCAL-CFT GATE PASS`, exit 0.
- Build green, 5168 jobs. All 103 build warnings are in `CFT/`; the other two `warning:` lines
  are lake's known "mathlib: repository has local changes".
- Census 0 ≤ baseline 0. The dashboard is fresh and agrees; `SUMMARY.md` is byte-identical after
  regeneration (the tree was clean after the gate). The aggregator is OK.
- `AXIOM SWEEP PASS — 924 project decls scanned, 0 use sorryAx`. Anchoring and naming OK; 0
  own-module notices.

**Independent measurements.** One Lean job at a time: the probes ran before and after the gate,
not during it. The scratch is a `/tmp` copy of the built branch (sources, `.lake/build`,
`.lake/config`, the shared packages symlinked, no git metadata) with two modules that import
`InvariantMap.Unramified`; nothing from it is committed.
- *Rows* (`seamprobe.probe()`, minimised, `captured: true`, `default-ok`):
  - the old proof, re-declared as `…_before`: FAIL, needs = `HomologicalComplex.homologyFunctor`,
    `groupCohomology`, `groupCohomology.cochainsFunctor`, error `ARG z : ↑(groupCohomology A i) ≠
    ↑((homologyFunctor … i).obj ((cochainsFunctor ℤ G).obj A))`. This is the lcft-u0 revision 1
    row exactly;
  - the new proof, in the tree and re-declared: FAIL, needs = `groupCohomology.functor`, error
    `ARG (functor ℤ G i).map (n • 𝟙 A) : (functor ℤ G i).obj A ⟶ … ≠ (groupCohomology A i).Hom …`;
  - a `simp only` variant of the new proof (same lemmas, then `rfl`): the same single need.
- *Top-level judgement* (plain probe importing the root): `isDefEq (← inferType v) ci.type` is
  true at `.reducible`, `.implicit` and `.default` for the old and the new proof.
- *The worker's alternative (b), rebuilt.* The helper `map_id_zsmul := (functor ℤ G n).map_zsmul`
  and its `simp` user both get `OK` rows, but the helper's top-level judgement is false at
  `.reducible` and `.implicit` and true only at `.default`. The worker's reading stands: a
  relocation that seamcheck cannot see (Part II, *Soft debt*, the lcft-u14 bullet).
- *The worker's other claims, reproduced.* Alternative (a), `ModuleCat.hom_zsmul` after the
  rewrite, fails, and Lean notes that the target "is not type-correct under the `implicit`
  transparency level". `simp [← groupCohomology.functor_map, Functor.map_zsmul]` stops at
  `(n • 𝟙 ((functor ℤ G i).obj A)).hom z = n • z`. Under `open CategoryTheory` the short
  `Functor.map_id` is the root monad law, and the rewrite fails.
- *The instance.* Mathlib at the pin has no `(groupCohomology.functor k G n).Additive` (a `grep`
  of `Mathlib/`; `Functoriality.lean` L542–544 has only `PreservesZeroMorphisms`, under the
  flag). `#synth (groupCohomology.functor ℤ (Multiplicative (ZMod 3)) 2).Additive` returns
  CFT_clean's `TateCohomology.groupCohomologyFunctor_additive 2` from the root import
  (`ChangeOfGroup.lean` L68–73; no `set_option` anywhere in that file). The new proof term has
  57 constants: none declared under `LocalClassFieldTheory`, and one CFT_clean constant, this
  instance. Its own row (`seamprobe.probe()` of the CFT_clean module, read-only; CFT_clean's
  tree unchanged): FAIL, `captured`, `default-ok`, needs = `groupCohomology`,
  `groupCohomology.functor`, `groupCohomology.cochainsFunctor`, as the worker measured.
- `#print axioms` of `map_id_zsmul_apply`, of its users `invUnramified_galoisUnitsMap` and
  `normResidueMulEquiv_unramified` (`Reciprocity.lean` L540, a user the notes do not name), and
  of the CFT_clean instance: `[propext, Classical.choice, Quot.sound]`.
- *Superset overview* (`seamcheck.py --repo . --jobs 1 --cache none --upstream superset`, 113 s,
  after-state only): `completed: true, checked: 11, ok 2, fail 9, not_captured 0, timed_out 0,
  partial 0`, as in the worker's after-run; the `map_id_zsmul_apply` superset row has 22
  constants.
- *`\uses` walk on the merged tree.* lcft-u20's `scripts/blueprint_uses_walk.py`, with
  `content.tex` and the three comment-only `.lean` changes of `b3b2dbf`, this branch's
  `Unramified.lean`, on the branch build: `BLUEPRINT USES WALK PASS`, exit 0. The default walk
  has 6 pairs (0 real, 6 aux-cache artifacts, as at lcft-u20), `--deep` has 8 (0 real). No node
  anchors `TateCohomology.groupCohomologyFunctor_additive`, so no edge is owed.

**Checks.**
- Gate: PASS.
- Statement faithfulness: PASS. No statement changed. `map_id_zsmul_apply` is still one of the
  six `\lean{}` names of `thm:inv-unramified-map` (re-read), a helper of its proof.
- Stack: PASS (n/a; the finite-layer Mathlib cohomology of the node, as before).
- Copying: PASS. Mathlib and CFT_clean API only.
- Genuineness: PASS. The retirement meets the Track A bar: none of the three constants of the
  `change` is in the minimised after-row, and the one gained constant is explained (and
  inherent; Part II). The top-level judgement is clean. The alternative that the checker passes
  was rightly rejected.
- Quality: PASS. Two lines instead of five, with no restated type; the qualified
  `CategoryTheory.Functor.map_id` is needed (measured). The docstring and the anchor comment are
  unchanged.
- Task protocol: PASS. The edit stays inside the named proof, with no new declaration and no
  marker. Not adding the instance departs from the description's "Add one", on the
  description's own premise ("Check that Mathlib at the pin has no … instance"): it exists one
  level up, in CFT_clean, and is in scope, so a copy would be a second instance of the same
  class and duplicate API. The reviewer agrees. The key was deleted, as the description says
  for a retirement, and `status: complete` is right.
- Debt ledger: updated and committed (this entry, the mirror, the settled paragraph, the
  open-items list, Part II).

**Cross-task notes.**
- *lcft-u41 (M13).* Its task text points at "the annotation note" of this key. The key is
  deleted, so that content now lives here and in Part II. The instance to upstream already
  exists as CFT_clean's `TateCohomology.groupCohomologyFunctor_additive` (`{k G : Type u}`,
  `[CommRing k] [Group G]`, flag-free). M13 is then: upstream that instance next to Mathlib's
  `PreservesZeroMorphisms` one. Once it lands, `map_id_zsmul_apply` depends on Mathlib alone
  again. Today it depends on CFT_clean through this instance; the old proof was Mathlib-only.
  So in lcft-u41's helper sweep, a dependency probe now reports a CFT_clean dependency for
  `map_id_zsmul_apply`: classify it with M13 (Mathlib-ready once M13 lands), not as a CFT_clean
  helper. CFT_clean has the morphism-level `ℕ` sibling `ContinuousCohomology.map_id_nsmul`
  (`ContCohomology/FiniteLayerCoeffTrace.lean` L346, through the same instance); a
  morphism-level `map_id_zsmul`/`map_id_nsmul` beside M13 would serve both.
- *lcft-u37.* The `_root_.`-spelled key is gone, so nothing is left to re-spell for this
  declaration.
- *Placement.* On `main`, the lcft-u20 entry sits above the lcft-u11 entry. This entry sits
  below it, so the two insertions are separated by unchanged lines (merge measured clean with
  `git merge-tree` after this commit).

**Annotation audit** (on `f18cfc0`; the reviewer edits no key): 17 soft sites under 12 keys, no
unannotated site, no orphan key, 3 `removable:false` keys covering 4 sites, no strict site. No
remaining note refers to the deleted key. `SUMMARY.md` is byte-identical after regeneration.

**Lessons** (folded into Part II).
- Before adding an instance, `#synth` it in the target module: CFT_clean may already provide
  it. The lcft-u0 description and its reviewer's measurement checked Mathlib only, and a
  scratch `instance` compiles even when one is in scope, so both missed
  `TateCohomology.groupCohomologyFunctor_additive`.
- A `@[simps]` functor's `_map` lemma, read backwards, folds an `abbrev` composite into one
  functor. The crossing left is the `obj` field, which every elementwise goal pays.
- Seamcheck does not check the top-level `value : type` judgement. Probe it separately when a
  proof is a bare term.

**Debt added:** none. **Removed:** 1 soft site under 1 key
(`InvariantMap.Unramified::change::_root_.groupCohomology.map_id_zsmul_apply`). **Net delta vs
`main@b3b2dbf`** (debt as at `cd61bea`): strict 0 → 0, soft 18 → 17 (InvariantMap.Unramified
1 → 0); keys 13 → 12. Unscanned: in `map_id_zsmul_apply`, one Mathlib-def crossing
(`groupCohomology.functor`, one `@[simps]` projection) replaces three
(`HomologicalComplex.homologyFunctor`, `groupCohomology`, `groupCohomology.cochainsFunctor`);
none is counted. **Frontier:** 0 → 0 (sorry-free). `annotations.json`: 1 key deleted (worker), 0
notes changed.

### 2026-11-01 — task lcft-u16-soft-unramified-basic (review of `b52c814`; verdict approve)

**Scope.** `origin/main` is `b65f9a6` (lcft-u14). The branch forks at `3be5401`, so
`origin/main...HEAD` is `3be5401..b52c814`, two worker commits:
- `09e05bc` changes three files:
  - `Unramified/Basic.lean` (+13/−8): the `Nat.le_induction` step of `hf'` in
    `IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete` (L199–201 → L204–205); the
    closing block of `LocalField.frobenius_restrict` (`set τ … with hτ` at L701, L721–726 →
    L725–731); and `LocalField.coe_smul_integer` (L60–63), an `rfl` lemma beside
    `integerMulSemiringAction`, with a docstring and the instance's `-- blueprint:` comment;
  - `annotations.json` (+2/−11): the `exists_pow…` key deleted; the `frobenius_restrict` note
    extended append-only and its `needs` replaced by a question to the reviewer, with `removable`
    and `cause` untouched;
  - `SUMMARY.md`, regenerated: soft 20 → 19, Unramified.Basic 2 → 1.
- `b52c814`: the task notes and `status: complete`; the description is untouched.

No signature, blueprint, baseline or script change. The one new declaration is sorry-free and
unanchored (a helper needs no `\lean{}`), so the sweep count is 925. Every added line has at most
98 characters. The `IsAdicComplete` copy that lcft-u32 owns (`Unramified/Basic.lean` L241 on
`3be5401`; L245 on the branch, L246 on the merged tree) is untouched. The worker did not edit this
file.

**Gate.** Re-run in full on `b52c814`: `LOCAL-CFT GATE PASS`, exit 0.
- Build green, 5168 jobs. All 103 build warnings are in `CFT/`; the other two `warning:` lines
  are lake's known "mathlib: repository has local changes".
- Census 0 ≤ baseline 0. The dashboard is fresh and agrees; the tree was clean after the gate
  (`SUMMARY.md` byte-identical after regeneration). The aggregator is OK.
- `AXIOM SWEEP PASS — 925 project decls scanned, 0 use sorryAx` (924 and `coe_smul_integer`).
  Anchoring and naming OK; 0 own-module notices.

**Independent measurements.** One Lean job at a time: the probes ran after the gate's single
sweep process had started, never beside another `lake` start-up. The scratch is a `/tmp` copy of
the built branch (`git archive`, `.lake/build` and `.lake/config` copied, the shared packages
symlinked, no git metadata) with one extra module that imports `Unramified.Basic` and re-declares
the old proofs, the worker's alternatives and the isolated closers under fresh names. Nothing from
it is committed.
- *Rows* (`seamprobe.probe()`, minimised; every FAIL row `captured: true`, `default-ok`):
  - site 1, in the tree: FAIL, needs = `Nat.rawCast`. The old proof re-declared: the same. The
    worker's control (site retired and the `h3` `ring` replaced by `exact (sub_add_sub_cancel _ _
    _).symm`): `OK`;
  - `frobenius_restrict`, the old proof re-declared: FAIL, 18 needs, the lcft-u0 revision 1
    before-row exactly. In the tree (and re-declared): FAIL, 9 needs (`MulEquiv.refl`,
    `RingEquiv.refl`, `IsLocalRing.ResidueField`, `Function.Bijective`, `AlgHom.IsArithFrobAt`,
    `Function.Injective`, `AlgEquiv.refl`, `Equiv.refl`, `Function.Surjective`), all from the
    before-row and none of the site's 9;
  - the closers isolated as lemmas (hypothesis `h`, conclusion the goal): the old one FAILs with
    exactly the site's 9 (`MonoidHom.mk'`, `AlgEquiv.restrictNormalHom`,
    `AlgEquiv.restrictScalarsHom`, `MulSemiringAction.toAlgAut`, `…toAlgEquiv`, `…toRingEquiv`,
    `…toAlgHom`, `DistribMulAction.toAddEquiv`, `DistribSMul.toAddMonoidHom`); the new one is
    `OK`; the new one with the hand-written `Eq.subst (motive := (· ∈ 𝓂[N])) (Subtype.ext
    ?_).symm h` in place of `convert` is `OK`;
  - the worker's alternatives as full theorems: (a), the recorded `Eq.subst` form with the old
    `.symm` closer, 21 needs (the 18, plus `AlgEquiv.toAlgHom`, `AlgEquiv.restrictNormal`,
    `AlgEquiv.restrictScalars`); (b), the applied lemmas (with `toAlgHom_apply`) in one `simp
    only`, 22 needs. Both equal the worker's isolated 12 and 13 plus the 9 from outside the site;
  - `coe_smul_integer`: `OK`.
- *Why (b) crosses* (plain probe, `getUsedConstants` of the stored values). The in-tree term
  contains `AlgEquiv.restrictNormalHom.eq_1`, `MonoidHom.mk'_apply`,
  `AlgEquiv.restrictScalarsHom_apply`, `AlgEquiv.restrictScalars_apply` and
  `MulSemiringAction.toAlgHom_apply`. (b)'s term lacks the three `rfl` ones (`eq_1`,
  `restrictScalarsHom_apply`, `restrictScalars_apply`). Neither term contains `coe_smul_integer`:
  `simp only` applies it as a dsimp step as well, and it costs nothing, because its defeq sits at
  instance transparency (next item).
- *Top-level judgement* (plain probe, `isDefEq (← inferType v) ci.type`): `frobenius_restrict`
  and `exists_pow…` are true at `.reducible`, `.instances`, `.implicit` and `.default`.
  `coe_smul_integer` is false at `.reducible` and true from `.instances` up: it unfolds its own
  instance's `smul` field, as an `rfl` API lemma should. The negative control (`u16f 3 = 3 :=
  rfl` for a plain `def u16f (n : ℕ) : ℕ := n`) is true only at `.default`.
- `#print axioms` of the three touched declarations: `[propext, Classical.choice, Quot.sound]`.
- *Superset overview* (`seamcheck.py --repo . --jobs 1 --cache none --upstream superset`, 8 s):
  `completed: true, checked: 34`, 17 OK / 17 FAIL, 0 not captured, 0 HB-timeout, no script
  error, `needs_ours` empty. `frobenius_restrict`'s superset row has 64 constants, none of the
  site's 9. This is the worker's run.
- *`@[simp]` on `coe_smul_integer`*, the worker's "one-word follow-up" (second `/tmp` copy):
  `lake build` rebuilds `Unramified.Basic`, the 11 modules downstream of it and the root, all
  green, with 0 warnings in our modules. The attribute is build-safe at `b52c814`.
- *`\uses` walk.* lcft-u20's `scripts/blueprint_uses_walk.py` and `content.tex` from `b65f9a6`,
  on the branch build: `BLUEPRINT USES WALK PASS`, exit 0. The default walk has 6 pairs (0 real),
  `--deep` 8 (0 real), as at lcft-u20 and lcft-u14. `coe_smul_integer` is not in
  `frobenius_restrict`'s term, and its node `thm:integer-isInvariant` is reachable from
  `thm:unramified-compositum` through `def:frobenius` anyway. No edge is owed.
- *lcft-15's recipe, measured* (Part II, the correction to the lcft-15 bullet):
  `galoisUnitsMap_comp`, untouched, is FAIL, `captured`, `default-ok`, 24 needs, and they contain
  all 13 constants of (b)'s signature.

**Checks.**
- Gate: PASS.
- Statement faithfulness: PASS. No statement changed. `frobenius_restrict` still states the
  second half of `thm:unramified-compositum` (re-read), and `exists_pow…` is an unanchored helper
  of `thm:unramified-splitting-field`. The new `coe_smul_integer` states what the instance
  defines.
- Stack: PASS (n/a; no cohomology is touched).
- Copying: PASS. Mathlib API only; the new lemma has the shape of Mathlib's
  `integralClosure.coe_smul`.
- Genuineness: PASS. Site 1 meets the Track A bar: a named lemma, and the row's one constant
  belongs to an untouched step. Site 2 is kept honestly: the new closer crosses none of the
  site's constants, and the rejected alternatives are relocations. The three declarations are
  axiom-clean, and their top-level judgements are clean.
- Quality: PASS. Site 1 is one line shorter and has no `ring`; site 2 has the same length and a
  comment. Nits, not sent back:
  - `coe_smul_integer` is not `@[simp]`, while Mathlib's precedent is. The attribute is
    build-safe (above); the worker left it off on purpose, to keep the simp sets of the
    concurrent Track A tasks fixed.
  - Its proof fits on the statement line (86 characters).
  - `rw [AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply]` unfolds a Mathlib definition by its
    equation lemma, as Mathlib's own `restrictNormalHom_comp` does, for want of a general
    `_apply` lemma (Part II).
- Task protocol: PASS. The edits stay in the two named proofs, plus a helper beside the instance
  it is about. The `Eq.subst` form was not applied, as instructed, and `removable` was left to
  the reviewer. `status: complete` is right: the deliverable allows a kept site.
- Debt ledger: updated and committed (this entry, the mirror, the settled paragraph, the
  open-items list, Part II ×2, `annotations.json`).

**Re-classification (reviewer decision).** `Unramified.Basic::convert::frobenius_restrict` is now
`removable:false, cause:idiomatic`. The evidence is the isolated rows. The `convert` crosses
nothing: its isolated closer is `OK`, and so is the same closer under `Eq.subst`. It reduces a
membership to the element equality, which named lemmas close, and the only convert-free honest
form is twice as long. That is the bar the `InvariantMap.Order` closers met at lcft-52. The site
stays counted (the scanner counts soft sites whatever their annotation), so `SUMMARY.md` does not
change.

**Merge note.** `git merge-tree --write-tree origin/main HEAD` auto-merges every Lean, JSON and
blueprint file (before and after this commit; the merged `annotations.json` has 11 keys, with
this review's re-classification). The conflicts are textual:
- `SUMMARY.md` (19 against 17): regenerate it. The merged tree's `SUMMARY.md` says soft 16 in 7
  files.
- `TechDebt.md`, seven regions (after this commit). This file is written on top of
  `main@b65f9a6`'s ledger, and every line it drops from that ledger is one this review replaces
  (the old mirror paragraph and soft row, the open-items lines updated above). So take this
  file whole, as long as `main`'s ledger is still `b65f9a6`'s; otherwise keep both sides'
  additions. Without a merge of `main` into the branch, which a reviewer does not do, no ledger
  edit avoids this: `main` re-synced the same mirror lines at lcft-u11 and lcft-u14.

**Cross-task notes.**
- *lcft-u30.* `LocalField.coe_smul_integer` is a new public declaration since lcft-u0's
  inventory of 924. Audit its name (Mathlib puts `integralClosure.coe_smul` in the subobject's
  namespace) and its missing `@[simp]` with the rest.
- *lcft-u37.* The deleted key was `_root_`-spelled, so no key is left to re-spell for
  `exists_pow…`; the declaration keeps its `_root_` prefix for lcft-u37.
- *lcft-u12, lcft-u15, lcft-u17.* To retire a site through `rfl` lemmas, use `rw`, not `simp
  only` (Part II, the lcft-u16 bullet). A `simp only` with them passes the build and fails the
  row.
- *lcft-u42/lcft-u44.* Part IV candidate, unnumbered: `AlgEquiv.restrictNormalHom_apply` for a
  normal `E` with `[Algebra E K₁]`, not only for `E : IntermediateField F K₁`. It would replace
  `rw [AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply]` here and in `galoisUnitsMap_comp`.

**Annotation audit** (the generator's `RE_CHANGE` + `nearest_decl` + `load_annotations`). On
`b52c814`: 19 soft sites under 14 keys, no unannotated site, no orphan key, 3 `removable:false`
keys covering 4 sites, no strict site. On the merged tree `5f9bb34`: 16 under 11, no unannotated
site, no orphan key. This commit edits one key: `frobenius_restrict` gets `removable:false`,
`cause:idiomatic` and the reviewer's verdict appended to its note, and loses its `needs`. After
it, 4 `removable:false` keys cover 5 sites. `SUMMARY.md` is byte-identical after regeneration.

**Lessons** (folded into Part II).
- Use `rw`, not `simp only`, for `rfl` lemmas (CFT_clean §20, first measured here). With the same
  lemma set, `simp only` gives 22 needs and `rw` 9; isolated, 13 against `OK`. An `rfl` lemma at
  instance transparency is the exception.
- Isolate a soft `convert` before judging it. Here the crossing was the closing `exact`, and the
  `convert` itself was innocent.
- A Part II recipe is a hypothesis until its row is taken. lcft-15's `simp only` set, recommended
  here since the lcft-15 review, carries the 13 constants.

**Debt added:** none (one new sorry-free `rfl` lemma, no marker). **Removed:** 1 soft site under 1
key (`Unramified.Basic::convert::_root_.IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete`).
**Re-classified:** 1 key (`Unramified.Basic::convert::frobenius_restrict`, removable →
`removable:false, cause:idiomatic`; still counted). **Net delta** vs the branch base `3be5401`:
strict 0 → 0, soft 20 → 19 (Unramified.Basic 2 → 1), keys 15 → 14. On the merged tree vs
`main@b65f9a6`: soft 17 → 16, keys 12 → 11, idiomatic 4 sites under 3 keys → 5 under 4.
Unscanned: in `frobenius_restrict`, 9 Mathlib-def crossings retired and none gained; none is
counted. **Frontier:** 0 → 0 (sorry-free). `annotations.json`: 1 key deleted and 1 note extended
(worker); 1 key re-classified (reviewer).

---

### 2026-11-01 — task lcft-u31-unused-arguments (review of `86e3734`; verdict approve)

*Placement.* The branch starts at `3be5401`. Since then `main` (`b65f9a6`) has taken lcft-u20,
lcft-u11 and lcft-u14, whose entries sit above the rule that closes Part III. This entry sits
below that rule, so unchanged lines separate the two insertions and the merge is clean (lcft-u20
lesson; `git merge-tree` re-checked on the ledger commit). On `main` it reads after lcft-u14.

**Scope.** `origin/main...HEAD` is `3be5401..86e3734`, two worker commits:
- `fd8c4aa` deletes four instance binders and changes nothing else:
  - `GroupCohomology/Filtration.lean`: `[Finite G]` from
    `groupCohomology.isZero_of_isComplete_filtration`. Its docstring now says "a group" where it
    said "a finite group", and two short lines are rejoined.
  - `InvariantMap/Basic.lean`: `[FiniteDimensional K L]` from `LocalField.invOfRangeEq`,
    `LocalField.coe_invOfRangeEq_apply` and `LocalField.unramifiedCompositum`.
- `86e3734`: the task notes, `status: complete`.

No proof, call site, blueprint, dashboard, baseline or annotation file changed, and the sweep
count stays 924.

**Gate.** Re-run in full on `86e3734`: `LOCAL-CFT GATE PASS`.
- Build green, 5168 jobs; all 103 build warnings are in `CFT/`.
- Census 0 ≤ 0. `SUMMARY.md` is byte-identical after regeneration; the aggregator is OK.
- `AXIOM SWEEP PASS — 924 project decls scanned, 0 use sorryAx`. Anchoring and naming OK; 0
  own-module notices.
- The shared packages checkout shows only the known 89 deleted non-Lean Mathlib files.

**Independent measurements** (plain probes under `/tmp/rev-u31`, `lake env lean`, run after the
gate's build):
- *Deliverable.* `#lint in LocalClassFieldTheory` ends "Found 0 errors in 434 declarations (plus
  490 automatically generated ones) in LocalClassFieldTheory with 15 linters", then "All linting
  checks passed!". With `docBlameThm explicitVarsOfIff` added: 32 errors with 17 linters (4 + 28,
  informational, for lcft-u30), as the worker recorded.
- *Negative control.* The three old signatures, re-declared in a probe namespace, make
  `#lint only unusedArguments` report exactly the task's three findings: "argument 9:
  [FiniteDimensional K L]" twice and "argument 5: [Finite G]".
- *Same term.* With `[FiniteDimensional K L]` in context, the old `unramifiedCompositum` and the
  old `invOfRangeEq` are `rfl`-equal to the new ones.
- *Signatures* (`#check @`). The four declarations no longer take the dropped binders. Of the six
  `unramifiedCompositum.*` instances only `finiteDimensional` takes `[FiniteDimensional K L]`,
  from the block's `variable`, and it uses it. `isGalois` takes `[IsGalois K L]` and nothing
  more. `inv` keeps `[FiniteDimensional K L]`.
- *Users and axioms.* A scan of every project constant's type and value finds 12 users besides
  the four: `inv`, `inv_eq_invUnramified_of_inf_eq`, `inv_inf`, `inv_res`,
  `range_galoisUnitsMap_unramifiedCompositum`, the six instances, and
  `groupCohomology.tateTrivial_of_isComplete_filtration`. That is the worker's list. All 16 show
  `[propext, Classical.choice, Quot.sound]`. A first scan without `allowOpaque := true` found
  9 users and no theorem body: the Part II trap (*Auditing a node's `\uses{}`*), hit once more.
- *Merge.* `git merge-tree` of `86e3734` onto `main@b65f9a6` is clean, and the merged tree differs
  from `main` by exactly this diff. `main`'s own changes in `InvariantMap/Basic.lean` are two
  comment lines (lcft-u20). The merged callers pass the instances implicitly. The merged tree's
  `SUMMARY.md` is byte-identical to `main`'s.

**Checks.**
- Gate: PASS.
- Statement faithfulness: PASS. Each change drops an unused Prop instance, so it generalises the
  declaration and weakens nothing.
  - `thm:complete-filtration` says "for a finite group". The Lean theorem now holds for every
    group, and the node's statement is a special case. The successive approximation never uses
    finiteness: cochains are arbitrary functions and the limits are taken pointwise.
  - `def:inv` claims no finiteness for `invOfRangeEq` or `unramifiedCompositum`, and `inv` keeps
    the `[FiniteDimensional K L]` that the node states. In `invOfRangeEq`, `L / K` is finite
    anyway, as `L` embeds in the finite `N`.
  - No body gains a project constant, so no `\uses` edge is owed.
- Stack: PASS (n/a; no cohomology group changed).
- Copying: PASS (n/a).
- Genuineness: PASS. No proof changed. The generalised theorem keeps its proof, which compiles
  without the instance.
- Quality: PASS. This applies the "most general assumptions" rule (CFT_clean Part I §1.8),
  with no `omit`, `@[nolint]` or `variable` edit, and every added line is at most 98
  characters. The fourth declaration, `coe_invOfRangeEq_apply`, is the lint cascade: the
  deliverable needs it, and the notes disclose it. One nit, not sent back: `[IsGalois K L]`
  could move up onto the shortened first line of `invOfRangeEq` and `coe_invOfRangeEq_apply`.
- Task protocol: PASS. The edits stay in the named declarations, plus the cascade. There is no
  call-site edit, as none passes the instances explicitly, and no ledger, lakefile or packages
  edit.
- Debt ledger: updated and committed (this entry, and Part II, *Mathlib naming & linters*).

**Hand-off (lcft-u36).** The module docstring of `GroupCohomology/Filtration.lean` still says
"Let `G` be a finite group". That is Serre's setting and still true, but narrower than the
theorem now. The worker left it, rightly: module docstrings belong to lcft-u36, whose rewrite can
say "a group". The lcft-u36 review should check it.

**Mirror.** Not edited (lcft-u20 lesson: the branch changes no count).
- The branch's `SUMMARY.md` (soft 20 in 8 files) matches the mirror as synced at `8ccb064`, row
  by row.
- The merged tree's `SUMMARY.md` (soft 17 in 7 files) matches the mirror as the lcft-u14 review
  re-synced it on `main`.
- Site↔key audit (the generator's `RE_CHANGE`, `nearest_decl` and `load_annotations`): 20 soft
  sites under 15 keys on the branch, 17 under 12 on the merged tree. In both there is no
  unannotated site, no orphan key and no strict site, and 3 `removable:false` keys cover 4 sites.
- CFT_clean's ledger is unchanged since the last sync (`9e25e90e9`, mtime 2026-10-30 09:37).
  Its Part I §1.8 and Part II §12 are the discipline this task applies.

**Lessons** (Part II, *Mathlib naming & linters*):
- `#lint` is not in the gate. Run it from a plain probe before upstreaming, with a negative
  control.
- Fix a dead binder by deleting it, then re-lint: an `_apply` lemma inherits its `def`'s binder.
- A theorem includes an instance section variable automatically; a `def` or `instance` includes
  it only if it uses it.

**Debt added:** none. **Removed:** none (scanned). Unscanned: 4 unused instance binders removed,
the three findings plus their cascade (`#lint`: 3 errors → 0). **Net delta vs `main@3be5401`:**
strict 0 → 0, soft 20 → 20 (17 → 17 on the merged tree). **Frontier:** 0 → 0 (sorry-free).
`annotations.json`: unchanged (no key added, deleted or re-noted).

### 2026-11-01 — task lcft-u10-soft-foundations-basic (review of `53a6eb0`; verdict approve)

**Scope.** `origin/main...HEAD` is `3be5401..53a6eb0`, two worker commits:
- `6ace31c` changes three files:
  - `Foundations/Basic.lean` (+1/−2), a proof body only: the `map_smul'` field of `f` in
    `LocalField.moduleFinite_integer` (L540–544). The `change` line is deleted and
    `Subring.coe_mul` is appended to the `simp only` above it (the line has 59 characters);
  - `annotations.json` (−8): the key `…Foundations.Basic::change::moduleFinite_integer` deleted;
  - `SUMMARY.md`, regenerated: soft 20 → 19, files 8 → 7, the `Foundations.Basic` row gone.
- `53a6eb0`: the task notes, `status: complete`.

No signature, blueprint, baseline or script change; no new declaration (the sweep count stays
924). `main` is now `cd61bea` (lcft-u11, merged after this branch forked). Its
`Foundations/Basic.lean` is identical to `3be5401`'s, so the merged `Basic.lean` is this
branch's (`git merge-tree`: only `SUMMARY.md` conflicts before this commit; see the mirror for
the expected merged counts).

**Gate.** Re-run in full on `53a6eb0`: `LOCAL-CFT GATE PASS`.
- Build green, 5168 jobs. All 103 build warnings are in `CFT/`; the other two `warning:` lines
  are lake's known "mathlib: repository has local changes".
- Census 0 ≤ baseline 0. The dashboard is fresh and agrees; `SUMMARY.md` is byte-identical after
  regeneration (the worktree stays clean). The aggregator is OK.
- `AXIOM SWEEP PASS — 924 project decls scanned, 0 use sorryAx`. Anchoring and naming OK; 0
  own-module notices.

**Independent measurements.** One Lean job at a time, alongside the gate's axiom sweep (started
first, so no two `lake` start-ups of this review raced). The probes ran as the Track A snippet
runs them; the scratch compiles used the lakefile's options. The before-tree is a `git archive`
export of `main@3be5401` to `/tmp/u10rev-main`, with the shared packages symlinked and only
`Foundations.Basic` built (3081 jobs, no git metadata touched).
- *Minimised rows* (`seamprobe.probe()`, whole `needs` printed with `captured`/`default`):
  - before (`3be5401`): FAIL, `captured`, `default-ok`, needs `Finsupp.onFinset`,
    `Finsupp.zipWith`, `Function.Injective`, `Finsupp.mapRange`;
  - after (`53a6eb0`): the same row, constant for constant and in the same order. The head error
    is in the untouched `map_add'` field (`congrFun' (congrArg DFunLike.coe (map_add b.repr ↑x
    ↑y)) i`), before and after.
  None of the constants the `change` unfolded is in either row, so the retirement meets the Track
  A bar: no constant of the site is left, and nothing is gained.
- *Superset overview* (`seamcheck.py --repo . --jobs 1 --cache none --upstream superset`) on both
  trees: `completed: true, checked: 29, ok 15, fail 14, not_captured 3, timed_out false, partial
  false`. The fail set is the same, and every row's `needs` is unchanged. The only difference is
  `moduleFinite_integer`'s `weak_markers`, `["change"]` → `[]` (`fail_weak_only` 1 → 0). Its
  23-constant superset row is the same before and after.
- *The stored term* (a plain probe importing the built module, on both trees): `kind: theorem`,
  no auxiliary declaration under the name, and the same 198 used constants before and after.
  Neither `Subring.coe_mul` nor `MulMemClass.coe_mul` occurs in the after-term. `#print axioms`
  is `[propext, Classical.choice, Quot.sound]` on both.
- *Scratch variants* under `/tmp/u10rev/scratch` (never committed): deleting the `change` with no
  lemma fails (`ring` leaves `… = ↑(r * ⟨c * (b.repr ↑x) i, ⋯⟩)`). `simp?` in place of the
  `change` answers `simp only [Subring.coe_mul]`. The `MulMemClass.coe_mul` variant and a copy of
  the branch's file both compile with no message.
- The Mathlib facts the notes cite were checked at the pin. `Subring.coe_mul` is `@[simp,
  norm_cast]` and `rfl` (`Mathlib/Algebra/Ring/Subring/Defs.lean` L340–342).
  `MulMemClass.coe_mul` is `simp low`, with the comment "lower priority so later simp lemmas are
  used first" (`Mathlib/Algebra/Group/Subsemigroup/Defs.lean` L268–270). `Valuation.integer` is
  a `Subring R` (`Mathlib/RingTheory/Valuation/Integers.lean` L32).
- *Site↔key audit* (the generator's `RE_CHANGE` + `nearest_decl` + `load_annotations`): 19 soft
  sites under 14 keys in 7 files on the branch (20 under 15 in 8 on `3be5401`), no unannotated
  site, no orphan key, 3 `removable:false` keys covering 4 sites, no strict marker. On the
  dry-run merged tree with `cd61bea`: 17 under 12 in 7, Layers 1, Basic gone, also clean.

**Checks.**
- Gate: PASS.
- Statement faithfulness: PASS. No statement changed. `moduleFinite_integer` is still
  `Module.Finite 𝒪[K] 𝒪[L]`, listed in `thm:ef-eq-n` (re-read: the first bullet of its proof,
  "𝒪_L is a finite 𝒪_K-module … No separability is needed"). The proof uses no project constant
  it did not use before (`Subring.coe_mul` is Mathlib and is not in the term), so no `\uses`
  edge is owed.
- Stack: PASS (n/a; no cohomology).
- Copying: PASS. A Mathlib lemma only.
- Genuineness: PASS. A named-lemma retirement of a load-bearing `change`, with before- and
  after-rows that match and contain no constant of the site. The worker's notes are accurate
  wherever the reviewer reproduced them: every row, the overview, the constant sets, the
  `simp?` answer, the failing bare deletion, both lemma variants, and the Mathlib facts. The
  `with_reducible` pre-filter was not reproduced; it is not evidence and none was claimed.
- Quality: PASS. The diff is the minimal one (1 line in, 2 out). It uses the
  structure-specific simp-normal lemma, which is what `simp?` and Mathlib's priorities choose.
  The mid-proof `simp only` keeps an explicit list before a closing `ring`. No new marker of
  any kind, and no line over 100 characters.
- Task protocol: PASS. The edit stays inside the named proof; the shared-file rule is kept (the
  lcft-u32 `IsAdicComplete` declarations are untouched). The deliverable is met (soft 20 → 19,
  key deleted, axiom-clean), so `status: complete` is right. The merge note in the task notes is
  accurate (reproduced).
- Debt ledger: updated and committed (this entry, the mirror, the settled paragraph, the
  open-items list, the item bullet, Part II).

**Annotation audit.** The branch's `annotations.json` has 14 keys, all live. The reviewer makes
no `annotations.json` edit: the retired key is gone, and no note elsewhere names it (grep). The
`needs` entry of the deleted key ("lcft-u10: apply the verified simp only … and retire the key")
is discharged. `SUMMARY.md` is byte-identical after regeneration.

**Lessons** (folded into Part II, *Soft debt: `change` that does nothing, and `change` that
unfolds an instance*).
- A `change` that only unfolds the coercion of a subring operation is retired by the subobject's
  own `coe_…` simp lemma. Use `simp?` on the goal to pick it; the `MulMemClass` generic lemma is
  low priority by design.
- An `rfl` simp lemma leaves no trace in the proof term. Here the term's constants were identical
  before and after, so only the minimised row could show that nothing moved. When the
  `change`'s constants are absent from the before-row, expect this: an instance-level unfolding,
  whose honest retirement is the named lemma plus an after-row that gains nothing.
- Check that a `change` is load-bearing before choosing its fix: if a bare deletion had
  compiled, the deletion would have been the simplification.

**Debt added:** none. **Removed:** 1 soft site under 1 key
(`Foundations.Basic::change::moduleFinite_integer`). **Net delta vs `main@3be5401`:** strict
0 → 0, soft 20 → 19 (Foundations.Basic 1 → 0); keys 15 → 14. Unscanned: none added, none
removed. **Frontier:** 0 → 0 (sorry-free). `annotations.json`: 1 key deleted (worker), no
reviewer edit.

### 2026-11-02 — task lcft-u10-soft-foundations-basic, revision 1 (post-merge re-review of `c846381`; verdict approve)

*Placement.* This entry and the lcft-u10 review entry above it sit between the lcft-u31 and
lcft-u13 entries. On the branch the lcft-u10 review entry was appended at the end of Part III,
where `main@30ba227` has since appended the lcft-u43 entry. On `c846381`,
`git merge-tree --write-tree origin/main HEAD` conflicts in this file, in that one hunk only.
Here, unchanged lines separate the two insertions and the merge is clean (re-checked on the
ledger commit). The moved entry's text is unchanged.

**Scope.** The orchestrator's merge of `7787e4e` (the reviewer's ledger commit on `53a6eb0`)
into `main` failed on conflicts in this file and in `SUMMARY.md` (discussion turn 3). The worker
merged `main@7dc5689` into `7787e4e` at `08d347b` and added the notes commit `c846381`; the task
work was not redone. `origin/main...HEAD` is `7dc5689..c846381`; `main` is now `30ba227`
(lcft-u43, which changed only this file and its task file). Against the merge base, five files
changed: `Foundations/Basic.lean` (+1/−2), `annotations.json` (−8), `SUMMARY.md` (regenerated),
this file and the task file.
- *Lean and annotations.* The change lines of `7dc5689..HEAD` in `LocalClassFieldTheory/` and
  `annotations.json` are those of `3be5401..53a6eb0`, line for line. `annotations.json` is
  `main`'s file minus the `moduleFinite_integer` block: 10 keys, same order, the rest
  byte-identical. Against `main@30ba227`, outside this file and `tasks/`, only these three files
  differ (no blueprint, script, baseline or lakefile change).
- *This file.* The reviewer replayed the merge with `git merge-file` (base `3be5401`, ours
  `7787e4e`, theirs `7dc5689`): four conflict regions, as the notes say (the mirror header, the
  soft row, the open-items list, the note on the sites outside `InvariantMap.Order`). Outside
  them the merged file is the automatic merge except for one of the two cross-reference fixes
  the notes report (the other is inside the open-items region). Inside them both sides are
  kept, with the header and the counts re-written for the merged tree, and every count checks
  out against the live tree: 15 soft sites under 10 keys (16/11 until lcft-u10, 17/12 until
  lcft-u13, 18/13 until lcft-u14, 20/15 until lcft-u11), 11 under 7 outside
  `InvariantMap.Order`.

**Gate**, re-run in full on `c846381`: `LOCAL-CFT GATE PASS`, exit 0. Build green, 5168 jobs;
103 build warnings, all in `CFT/` (the two other `warning:` lines are lake's "mathlib:
repository has local changes"). Census 0 ≤ baseline 0; dashboard fresh and agreeing,
`SUMMARY.md` byte-identical after regeneration; aggregator OK; `AXIOM SWEEP PASS — 925 project
decls scanned, 0 use sorryAx`; anchoring and naming lint OK; 0 own-module notices.

**Re-checked on the merged tree** (scratch under `/tmp/lcft-u10-rev2`, never committed). The
scratch files ran under `lean` with a captured `LEAN_PATH`, so none started `lake` beside the
gate's own calls (Part II, *Parallel `lake env` runs can fail before Lean starts*, the lcft-u43
sub-bullet).
- *Seam row.* `seamprobe.render()` for `moduleFinite_integer`, run without the lakefile options
  (as `lake env lean` runs it; the template needs auto-bound implicits): FAIL, `captured`,
  `default-ok`, `min`, `s0` 23, needs `Finsupp.onFinset`, `Finsupp.zipWith`,
  `Function.Injective`, `Finsupp.mapRange`, `needs_ours` empty, head error in the untouched
  `map_add'` field. This is the before-row, the after-row and the worker's merged-tree row. No
  constant of the `change` is in it, so the retirement stands.
- *Stored term.* A `theorem` with 198 used constants, as at `53a6eb0`. Neither
  `Subring.coe_mul` nor `MulMemClass.coe_mul` is among them, and there is no auxiliary
  declaration under the name. `#print axioms`: `[propext, Classical.choice, Quot.sound]`; the
  probe's negative control (a `sorry` theorem) reports `sorryAx`.
- *The lcft-u13 lesson* (Part II, *A `simp only` of `:= rfl` lemmas is a `change` in
  disguise*). The notes test the retirement against it, and their tags reproduce
  (`Lean.defeqAttr.hasTag`): `Subring.coe_mul`, `MulMemClass.coe_mul`, `Finsupp.smul_apply`,
  `smul_eq_mul`, `RingHom.id_apply` and `Pi.smul_apply` are `@[defeq]`;
  `Valuation.HasExtension.val_smul` and `map_smul` are not. So the call emits a proof, and the
  `Subring.coe_mul` step enters it as a cast. The lesson's test is the after-row, and the row
  holds no constant of the `change` (it never did: the coercion unfolds at instance
  transparency, below `.implicit`). The reviewer agrees that `-implicitDefEqProofs` is not
  needed here.
- *Site↔key audit* (the generator's `RE_CHANGE` + `nearest_decl` + `load_annotations`): 15 soft
  sites under 10 keys in 6 files (Foundations.Layers 1, GroupCohomology.Galois 2,
  InvariantMap.Order 4, UnitsCohomology.Basic 5, Unramified.Basic 2,
  Unramified.MaximalUnramified 1), no unannotated site, no orphan key, 3 `removable:false` keys
  covering 4 sites, no strict marker, no `sorry`.
- *Blueprint* (unchanged). `scripts/blueprint_uses_walk.py --deep`: PASS, acyclic, 0 undefined
  labels; reviewer walk 1932 edges, 70 unanchored, 6 pairs (0 real); deep walk 4138 edges, 8
  pairs (0 real). `--decl LocalField.moduleFinite_integer`: one same-node hit and one
  reachable-only hit. These are the notes' figures.
- *Cross-references.* The worker's two fixes are right. Two more references were ambiguous on
  `main` already, and the merge made them more so (three *Settled* paragraphs now sit above the
  retired items): the lcft-u14 item's "Rows: the settled paragraph above" and the lcft-u11
  item's "Rows (above)". Both now cite their paragraph by title. So does the *Settled at the
  lcft-u10 review* paragraph, whose "the paragraph above" meant *Measured at the lcft-u0
  revision 1 re-review*.

**Checks.**
- Gate: PASS.
- Statement faithfulness: PASS. No statement changed: `moduleFinite_integer : Module.Finite
  𝒪[K] 𝒪[L]`, in `thm:ef-eq-n`. The merge brought no change into `Foundations/Basic.lean`,
  which imports only Mathlib.
- Stack: PASS (n/a; no cohomology).
- Copying: PASS (n/a; nothing new).
- Genuineness: PASS. The retirement stands on the merged tree (row, term and axioms above).
- Quality: PASS. The Lean delta is the reviewed one. The merge resolution is careful and
  documented, and nothing either side added is lost.
- Task protocol: PASS. The task was not redone; every figure of the notes that the reviewer
  re-took reproduces; `status: complete` is right.
- Debt ledger: updated and committed: the mirror header (re-synced as the reviewer's), the
  audit-run list, three references, the placement, the rule in Part I §3 item 4, this entry.

**Lessons** (Part I §3 item 4):
- A merge race can recur on the re-review: `main` moved again (lcft-u43) while the worker
  resolved the first one. Run `git merge-tree` against the current `main` before committing
  the ledger.
- Two log entries appended at the end of Part III always conflict. Move the branch's entries
  to sit between two entries that `main` does not touch, and say so in a *Placement* line.

**Debt added:** none. **Removed:** none in this revision (the lcft-u10 retirement is recorded at
`53a6eb0`). **Net delta vs `main@7dc5689`** (equal to `main@30ba227` in Lean, dashboard and
annotations): strict 0 → 0, soft 16 → 15 (Foundations.Basic 1 → 0); keys 11 → 10. Unscanned:
none added, none removed. **Frontier:** 0 → 0 (sorry-free). `annotations.json`: unchanged by
the reviewer (no key added, deleted or re-noted).

### 2026-11-01 — task lcft-u13-soft-invariant-map-order (review of `45ccece`; verdict approve)

**Scope.** `origin/main...HEAD` is `3be5401..45ccece`, two commits:
- `bae8064`: Lean and dashboard;
- `45ccece`: the task notes, status complete.

5 files, +143/−10:
- `GroupCohomology/Filtration.lean`, +8: the new lemma;
- `InvariantMap/Order.lean`, +5/−1: the site;
- `dashboard/SUMMARY.md`: soft 20 → 19, `InvariantMap.Order` 5 → 4;
- `dashboard/annotations.json`, −5: the site's key;
- the task file: notes and status; the description is unchanged.

No blueprint, baseline, script or ledger file changes. No statement changes: the hunk in
`exists_tateTrivial_unitsSubgroup` is inside the `Rep.mkIso` compatibility proof.

**Gate.** Re-run in full on `45ccece`: `LOCAL-CFT GATE PASS`.
- Build green, 5168 jobs. All 103 build warnings are in `CFT/`; the two other `warning:` lines
  are lake's "mathlib: repository has local changes".
- Census 0 ≤ baseline 0. The dashboard is fresh and agrees; `SUMMARY.md` is byte-identical after
  regeneration. The aggregator is OK.
- `AXIOM SWEEP PASS — 925 project decls scanned, 0 use sorryAx` (924 at `8ccb064`, plus the new
  lemma). Anchoring and naming OK; 0 own-module notices.

**Measured.** One Lean job at a time, after the gate. The after-rows were taken on the worktree.
The other variants were taken on a scratch copy of the worktree with its `.lake/build`
(`/tmp/u13rev/tree`): `Order.lean` swapped, then
`lake build LocalClassFieldTheory.InvariantMap.Order`, 8 s each. All rows are minimised probes
(CFT_clean `seamprobe.probe`), with the full `needs`, `captured` and `default` printed.

| `exists_tateTrivial_unitsSubgroup`, the site as | row | needs | `subquotient` |
|---|---|---:|---|
| `change` (`main@3be5401`) | FAIL, captured, default-ok, s0 118, 45 s | 58 | in |
| plain `simp only [the nine lemmas]` (the recorded fix) | FAIL, captured, default-ok, s0 118, 48 s | 58, same list and order | in |
| `simp -implicitDefEqProofs only [the nine lemmas]` (`45ccece`) | FAIL, captured, default-ok, s0 119, 91 s | 28 | out |

- The after-list is a subset of the before-list, and is the worker's list exactly. The 30
  constants that left are the worker's (i), the 32-constant minimised set of the `change`'s own
  cast, minus `Submodule.subtype` and `LinearMap.codRestrict`.
- What-if runs on the worktree (`assume` = the after-row minus one constant; Part II) settle the
  two that stay. Without `Submodule.subtype`, the first failing application is `hx : x ∈
  Submodule.comap V.toSubmodule.subtype … ≠ Additive.toMul ↑x ∈ S s`. Without
  `LinearMap.codRestrict`, it is `fun σ x hx => hSσ s σ ↑x hx`. Both are the field of the
  definition of `F`, as the worker said. The crossing at the site is gone, not moved.
- `Subrepresentation.subquotient_apply_mk` (Filtration): `OK`, 3 s.
- The stored proof, inspected from a plain `import` by an `Expr` walk:
  - Before: the one `id` whose type mentions `subquotient` is the `change`'s cast of the goal,
    an equation on the `Rep.V` carrier.
  - After: the only such `id` is the hint `@id (α = β) h` inside simp's `Eq.mpr`. Its type
    mentions `subquotient` because α is the old goal. Exactly one `Eq.mpr` carries
    `subquotient_apply_mk`, and its proof names all nine lemmas of the call. All nine are
    `@[defeq]` (`defeqAttr.hasTag`), as the worker said.
  - `#print` shows `@[defeq] theorem Subrepresentation.subquotient_apply_mk`.
    `defeqAttr.hasTag` is true. The sides are defeq at `.default` and not at `.implicit`.
- `#print axioms` on the new lemma and on `exists_tateTrivial_unitsSubgroup`:
  `[propext, Classical.choice, Quot.sound]`. Batteries' `simpNF` on the lemma: OK.
  `simp only [Subrepresentation.subquotient_apply_mk]` closes its own statement.
- The mechanism, read in the v4.35 sources: `Elab/MutualDef.lean` tags `:= rfl` with
  `view.markDefEq`; `DefEqAttrib.lean`'s `validateDefEqAttr` is lenient (`.default`/`.all`);
  `Simp/Rewrite.lean`'s `useImplicitDefEqProof` drops the proof of a `rfl` theorem when
  `implicitDefEqProofs` is set. Mathlib has 5 uses of the option at the pin.
- Not re-run: the whole-module superset overview (the worker's run reports `completed: true`,
  `checked: 46` for `InvariantMap.Order` and `checked: 6` for `GroupCohomology.Filtration`), the
  `by rfl` and all-`rw` alternatives, and item 3 (`subquotientEquivOfSurjective`).

**Checks.**
- Gate: PASS.
- Statement faithfulness: PASS.
  - `exists_tateTrivial_unitsSubgroup`'s statement and node are untouched.
  - The new lemma is the `_apply` lemma of `Subrepresentation.subquotient`: the subquotient
    action on the class of `y ∈ F₁` is the class of the action on `y`. It is sorry-free, so it
    needs no anchor. Its `-- blueprint: thm:complete-filtration` comment matches its neighbours.
    The tree now has 371 such lines, and this is the 17th that sits on a helper its node does not
    list (input for lcft-u30's comment policy, as recorded at lcft-u0).
  - The proof of `thm:exists-tateTrivial-units-subgroup` already `\uses` `thm:complete-filtration`,
    the home of `subquotient`, so no edge is missing.
- Stack: PASS (n/a; no cohomology statement changes).
- Copying: PASS (n/a). The lemma has the shape of Mathlib's `Subrepresentation.quotient_apply_mk`.
- Proof genuineness: PASS. Both declarations are axiom-clean. The retirement is a removal by the
  task's bar, on the rows above.
- Quality: PASS.
  - The option is commented at the site and is Mathlib's own form: `HeightOneSpectrum.lean` L272
    has the same `simp -implicitDefEqProofs only […]`.
  - It is a mid-proof `simp only` with an explicit list. The linter reports no unused argument,
    and the old target is left exactly.
  - The new lemma has a docstring, and its explicit binders follow `subquotient` and Mathlib's
    `quotient_apply_mk`. Its `@[simp]` fires and lints clean.
  - Info, not sent back:
    (a) The notes say "no `id` cast mentioning `subquotient` is left". That is imprecise: the
    `Eq.mpr` hint `@id (α = β) h` mentions it. What went is the `change`'s cast of the goal, and
    the row agrees.
    (b) "Its only user is exists_tateTrivial_unitsSubgroup (scan of every constant's value)": such
    a scan cannot see a `@[defeq]` lemma used by `simp`/`dsimp` with implicit proofs. The
    reviewer checked differently. `subquotient` terms reach goals only in `Filtration`,
    `UnitsCohomology.Basic` and `Order`, and no `simp` call there meets a `subquotient … (mk y)`
    redex. The build is green.
    (c) The site's comment says what the option does, not why. It could name the reason in a few
    words ("so the stored term crosses `subquotient` only through `subquotient_apply_mk`").
    Optional.
- Task file: `status: complete` is right.
- Debt ledger: updated and committed (this entry, the mirror, Part II, Part IV, annotations).

**Recorded from the measurements** (Part II, *Soft debt*; Part IV):
- On v4.35, a `simp only` of `:= rfl` lemmas is definitional. It leaves the same cast as a
  `change`, so the lcft-u0 verdict "genuine named-lemma replacement" on the recorded plain
  `simp only` was wrong as it stood. `-implicitDefEqProofs` is the cure. `dsimp` replacements
  are relocations by construction. A value scan misses `@[defeq]` simp uses.
- The `assume` what-if tells whether a constant of the site's set that stays in the after-row
  belongs to another step.
- Three more seams on project definitions in a minimised row: `normalBasisLattice`,
  `NormalBasisLatticeBound` and `normalBasisUnits`, in `exists_tateTrivial_unitsSubgroup`. The
  first is located at `hSanti`, with the cure `mem_normalBasisUnits.1`. They are unscanned and
  not filed.
- Part IV: `subquotient_apply_mk` has landed. Its open remainder is the constructor
  `subquotientEquivOfSurjective` (for lcft-u15).

**Annotation audit** (on `45ccece`, before and after this commit's `annotations.json` edit):
- 19 soft sites under 14 keys, no unannotated site, no orphan key, 3 `removable:false` keys
  covering 4 sites, no strict site.
- The edit appends a dated note to the key
  `UnitsCohomology.Basic::change::IsUnramified.unitsFiltrationGradedSuccIso` (item 3; the `simp`
  trap). The reviewer adds, deletes and re-classifies no key; the worker deleted the retired
  key.
- `SUMMARY.md` is byte-identical after regeneration: notes do not feed it.
- CFT_clean's ledger is unchanged since the last sync (commit `9e25e90e9`, mtime 2026-10-30
  09:37). Its *`@[defeq]` vs `@[backward_defeq]`* bullet and M43 are the background of the new
  Part II bullet. It does not record the `implicitDefEqProofs` trap.

**Lessons.**
- A `simp only` replacement of a `change` needs its row like any other: if all its lemmas are
  `@[defeq]`, it is the `change` again.
- "Reviewer-verified" at `1ec9460` and "genuine" at lcft-u0 were judged by the text of the fix.
  The row would have shown the relocation. Read the row before rating a fix.
- To check what a minimised row's leftover constant belongs to, withhold it and read `err`.

**Debt added:** none. No strict marker was added; the simp option is not scanned and is not
debt (Part II). **Removed:** 1 soft site,
`LocalClassFieldTheory.InvariantMap.Order::change::exists_tateTrivial_unitsSubgroup`, and its key.
**Net delta vs `main@3be5401`:** strict 0 → 0, soft 20 → 19. Unscanned: three project-definition
seams measured and recorded, not counted. **Frontier:** 0 → 0 (sorry-free). `annotations.json`:
1 note extended, 0 keys added by the reviewer, 1 deleted by the worker.

### 2026-11-02 — task lcft-u13-soft-invariant-map-order, revision 1 (post-merge re-review of `72267ee`; verdict approve)

**Scope.** The orchestrator's merge of the approved branch `6b8b237` into `main` failed on textual
conflicts in this file and `dashboard/SUMMARY.md`: `main` had taken lcft-u11, lcft-u20, lcft-u14
and lcft-u31 (`4ecc80b`). The worker merged `main@4ecc80b` into the branch (`4a05e90`) and added
a notes commit (`72267ee`: the task file's revision notes, and the date of the mirror header).
`origin/main` is `4ecc80b`, which is also the merge base. `origin/main...HEAD` has 6 files:
`GroupCohomology/Filtration.lean` +8, `InvariantMap/Order.lean` +5/−1, `SUMMARY.md`,
`annotations.json`, the task file and this ledger. No blueprint, baseline or script change.

**Merge verification.**
- Lean: the branch's delta vs `main` equals its delta at `45ccece` vs `3be5401` (the `+`/`−` lines
  diffed). So the reviewed contribution is unchanged. `main` did not touch `Order.lean`. In
  `Filtration.lean`, lcft-u31 dropped `[Finite G]` from `isZero_of_isComplete_filtration` (now
  L142), disjoint from the new lemma (L39–45). The proof of `exists_tateTrivial_unitsSubgroup`
  reaches that theorem only by name, through `tateTrivial_of_isComplete_filtration`
  (`UnitsCohomology/Basic.lean`, which `main` did not touch), so its stored term is unchanged.
- `annotations.json`: the delta vs `main` equals the branch's delta at `6b8b237` vs `3be5401`
  (the retired key deleted; the lcft-u13 reviewer's dated note on
  `unitsFiltrationGradedSuccIso`). Valid JSON.
- `SUMMARY.md`: regenerated by the worker; byte-identical after the gate's regeneration.
- This file: `git merge-file` on the base `3be5401` reproduces the five conflict regions the
  worker named. A line-multiset check against both parents shows that, of the lines either side
  added, only these were dropped: the two superseded mirror headers, soft rows and open-items
  headers, and the branch's two-line tail of the lcft-u13 retired item, re-flowed to end
  "(17 → 16 on the merge of `main@4ecc80b`)". That is 29 lines from the branch and 28 from
  `main`. The worker's own lines are exactly those replacements. One base line kept by both
  parents is re-wrapped, not lost. Part II and Part III keep both sides' blocks in full, in the
  order the worker stated.
- Two positional references did not survive the merge. In the *Seams on this repo's own
  definitions* bullet, "(the previous bullet)" meant the bullet *A constant of the site's set
  that stays in the after-row* (the `assume` what-if) on the branch. After the merge, lcft-u11's
  and lcft-u14's bullets sit between the two, so it pointed at lcft-u14's `abbrev` bullet. The
  lcft-u13 retired item's "the first two bullets after the oracle" was already off by one on
  the branch: lcft-u0 revision 1's *Measure the constant* bullet comes first. The worker's line
  check cannot see either. Both now cite titles (this commit).

**Gate.** Re-run in full on `72267ee`: `LOCAL-CFT GATE PASS`.
- Build green, 5168 jobs. 105 `warning:` lines: 103 in `CFT/`, plus lake's two "mathlib:
  repository has local changes".
- Census 0 ≤ baseline 0. The dashboard is fresh and agrees, and the tree was clean after the
  gate. Aggregator OK.
- `AXIOM SWEEP PASS — 925 project decls scanned, 0 use sorryAx`, the same count as at
  `45ccece`: `main`'s four tasks added no declaration. Anchoring and naming OK; 0 own-module
  notices.

**Independent measurements** (on `72267ee`, after the gate, one Lean job at a time):
- `LocalField.exists_tateTrivial_unitsSubgroup` (`seamprobe.probe()`, minimised): FAIL,
  `captured: true`, `default-ok`, s0 119, 92 s, 28 needs. The list and its order match the
  `45ccece` after-row exactly, `Subrepresentation.subquotient` absent, and the err head is the
  same (`SetLike.instMembership` at the carrier `↑(integerUnitsRep K L)` against
  `Additive 𝒪[L]ˣ`). The retirement stands on the merged tree.
- `Subrepresentation.subquotient_apply_mk`: `OK`, 3 s.
- `scripts/blueprint_uses_walk.py --deep` (lcft-u20's walk, which arrived with this merge):
  `BLUEPRINT USES WALK PASS`, exit 0; acyclic, 0 undefined labels. Reviewer walk: 1932 edges,
  70 unanchored, 6 pairs (0 real, 6 aux-cache artifacts). Deep walk: 4138 edges, 8 pairs
  (0 real). These are the worker's figures. `--decl LocalField.exists_tateTrivial_unitsSubgroup`
  (from the dump): `Subrepresentation.subquotient` is a `direct` edge to
  `thm:complete-filtration`, and `subquotient_apply_mk` is the one new `unanchored` hit, a
  sorry-free helper that needs no anchor.
- `subquotient` still occurs only in `Filtration`, `UnitsCohomology.Basic` and `Order`, none of
  which `main` changed, so the earlier check that no other `simp` call meets the new lemma's
  pattern still holds.
- Not re-run: the `assume` what-ifs, the alternatives, the superset overview and item 3. The
  minimised row is unchanged and so is every input of those runs.

**Checks.**
- Gate: PASS.
- Statement faithfulness: PASS. No statement changed. `content.tex` equals `main`'s, and
  `thm:complete-filtration` and `thm:exists-tateTrivial-units-subgroup` were re-read on it.
  The new lemma is the `_apply` lemma of `subquotient`. (The node text of
  `thm:complete-filtration` still says "for a finite group", while lcft-u31's Lean statement no
  longer assumes `[Finite G]`. That is a generalisation that `main` already carries, not this
  branch's.)
- Stack: PASS (n/a). Copying: PASS (n/a).
- Proof genuineness: PASS. Both declarations are axiom-clean (the sweep), and the minimised
  row is reproduced on the merged tree.
- Quality: PASS. The code is unchanged since `45ccece`, and its info points stand (optional:
  the site comment could say why, not only what).
- Task file: `status: complete` is right. The revision notes are accurate: every figure was
  reproduced, and their TechDebt account matches the line check above. The positional
  references are a ledger matter, fixed here.
- Debt ledger: updated and committed. This commit re-syncs the mirror header as the reviewer's,
  adds `72267ee` to the audit runs, fixes the two positional references, adds the rule to
  Part I §3 item 4, and adds this entry.

**Annotation audit** (on `72267ee`; the reviewer edits no key): 16 soft sites under 11 keys, no
unannotated site, no orphan key, 3 `removable:false` keys covering 4 sites, no strict site.

**Lessons** (Part I §3 item 4):
- Cite a Part II bullet by its title. A merge interleaves both sides' bullets, and a positional
  reference then points at a bullet it never meant.
- A worker's line-multiset check shows that no line was lost. It does not show that a
  cross-reference still points where it did. On a post-merge pass, `grep` the merged hunks for
  `previous|above|below|first two` and re-read each hit.

**Debt added:** none. **Removed:** none in this revision (the lcft-u13 retirement is recorded at
`45ccece`). **Net delta vs `main@4ecc80b`:** strict 0 → 0, soft 17 → 16 (InvariantMap.Order
5 → 4); keys 12 → 11. **Frontier:** 0 → 0 (sorry-free). `annotations.json`: unchanged by the
reviewer (no key added, deleted or re-noted).

---

### 2026-11-02 — task lcft-u43-proposals-field-theory (review of `9e3fea5`; verdict approve)

*Placement.* The branch starts at `3be5401`. Since then `main` (`4ecc80b`) has taken lcft-u20,
lcft-u11, lcft-u14 and lcft-u31. As at lcft-u31, this entry sits below the rule that closes
Part III on the branch, so unchanged lines separate it from `main`'s insertion (`git merge-tree
--write-tree origin/main HEAD` re-checked on the ledger commit). On `main` it reads after
lcft-u31.

**Scope.** `origin/main...HEAD` is `3be5401..9e3fea5`, three worker commits: `561358c` (Part IV
M10–M12 rewritten, task notes), `14b1f3a` (the optional `TopologicalAbelianization` item measured
against its consumers, explicit `n` in `exists_isGalois_forall_exists_pow_eq`; notes) and
`9e3fea5` (notes). Files: `TechDebt.md` +277/−36, one hunk inside M10–M12 (the M12 heading
gains "and the equality"), and the task file. No Lean, blueprint, dashboard, baseline, script,
mirror-table or annotation change, and no other entry touched. Every Status stays "Not opened".
Every added line has at most 100 characters, and the task file parses.

**Gate**, re-run on `9e3fea5`: `LOCAL-CFT GATE PASS`, exit 0. 5168 jobs (cached); the 103 build
warnings are all in `CFT/` (the two other `warning:` lines are lake's "mathlib: repository has
local changes"). Census 0 ≤ baseline 0; dashboard regenerated byte-identical; aggregator OK;
`AXIOM SWEEP PASS — 924 project decls scanned, 0 use sorryAx`; anchoring and naming lint OK; 0
own-module notices.

**Re-checked by the reviewer** (the worker's scratch files under `/tmp/lcft-u43`, run with its
`lean.sh`, whose `-D` flags are the four lakefile options plus `autoImplicit=false`; the
reviewer's own probes under `/tmp/lcft-u43-review`):
- *Verified bullets.* Re-compiled M10 `pr1`, `pr2full`, `pr3full` and `cor_full`; the M11 draft,
  `pr1`–`pr3`, `pr3opt` and both prerequisites; `M12`, `M12d`; and the M12 retirement copy
  `symbol_m12`. All exit 0 with no warning, and every `#print axioms` is whitelist-only
  (`map_zmodCast`: `[propext, Quot.sound]`). `M12iff` gives only "declaration uses `sorry`" (it
  is not proposed). Each entry's statements match the compiled ones, and each PR's imports match
  its Target bullet. The earlier drafts `M10/pr2.lean` and `cor.lean` hold `sorry` and are cited
  nowhere.
- *Measured numbers.* Closures 3675 / 3676 / 4200 reproduced. Neither `EnoughRootsOfUnity` nor
  `Galois.Infinite` is in the target's closure, and `Hilbert90`'s does not contain
  `KummerExtension`.
- *Not already in Mathlib.* Re-grepped at the pin, adding two files the entries do not cite:
  `FieldTheory/KummerPolynomial.lean` (irreducibility of `X ^ p - C a` only) and
  `FieldTheory/PrimeField.lean` (`Subfield.bot_eq_of_zmod_algebra`, `botEquivZMod`). Neither
  overlaps. There is no `f (ZMod.cast i) = ZMod.cast i` lemma under any name, and no
  `Nat.card (G →* …)` count besides `card_monoidHom_of_hasEnoughRootsOfUnity`.
- *Mathematics.* The pairing holds for every finite Galois `L / K` (`H¹(G, μₙ) = Hom(G, μₙ)`
  by Hilbert 90), so dropping the old "abelian of exponent dividing `n`" is right. The `n = 0`
  case of the M12 inequality and the iff are right too. The `CharP` out-parameter failure was
  reproduced with its trace (Part II, *The Artin–Schreier step*).
- *Retirements.* The 24-declaration inventory, the call sites, the four renamed `\lean{}`
  entries and the seven blueprint labels exist as stated. `ArtinSchreierSymbol.lean` is the only
  other module that uses `ArtinSchreier.lean`, and none of the 12 names it uses is renamed. The
  M12 import retirement was also checked downstream (Part II, *A `public import` also changes
  downstream modules*). `Reciprocity.lean` uses `CyclotomicField` and `IsCyclotomicExtension`
  from `Mathlib.NumberTheory.Cyclotomic.Basic`, which the dropped import re-exports. A `module`
  probe with `Reciprocity`'s other imports elaborates them through `FormationModule`, and a
  control without `FormationModule` does not. So the import does go.
- *Shared tree.* The shared Mathlib build directory has no `KummerExtension.*`, and `git status`
  there shows only its pre-existing deletions of non-Lean files.

**For lcft-u44 and the PR author** (info only, no change requested):
- M10 PR 2's draft has three public lemmas that its Statement bullet does not name:
  `apply_div_self_pow_eq_one`, `algebraMap_kummerChar_apply` and
  `algebraMap_kummerHomFun_apply`.
- `ker_kummerHom` holds for every Galois `L / K` (`InfiniteGalois.mem_range_algebraMap_iff_fixed`,
  `FieldTheory/Galois/Infinite.lean` L111). Its `[FiniteDimensional K L]` is the price of the
  target's imports, which the entry could say.
- `map_zmodCast`: Mathlib's existing name token for `ZMod.cast` is `zmod_cast`
  (`Prod.fst_zmod_cast`, `ZMod.intCast_zmod_cast`), so a Mathlib reviewer may ask for that
  spelling. PR 1 adds it, but its first use is in PR 2.

**Lessons** (Part II):
- `CharP`'s characteristic is an `outParam`: under `[CharP K p]` alone, `CharP K⟮β⟯ p` is not
  found, so state values with `ZMod.cast` (*The Artin–Schreier step*).
- Run scratch files with `lean` and a captured `LEAN_PATH`, not `lake env`, and build a missing
  Mathlib olean into a symlink copy of the tree (*Parallel `lake env` runs*).
- A retired `public import` is certified only once its importers still elaborate; here the
  check went through a `module` probe with a control.

**Debt added:** none. **Removed:** none (scanned or unscanned). **Net delta vs `main@3be5401`:**
strict 0 → 0, soft 20 → 20 (17 → 17 on the merged tree). **Frontier:** 0 → 0 (sorry-free).
`annotations.json`: unchanged. The mirror table is not edited: it agrees with the branch's
`SUMMARY.md` (20 sites in 8 files), and `main`'s copy agrees with `main`'s `SUMMARY.md` (17 in
7), which the merged tree keeps. CFT_clean's ledger is unchanged since the last sync
(`9e25e90e9`, mtime 2026-10-30 09:37).

---

# Part IV — Mathlib TODOs

*The Mathlib changes this repo wants: the exact change, where it goes, what it retires here. Curate
— update an entry when its PR opens or lands. Empty at bootstrap. The strongest candidates are the
root-cause fixes behind our hardest `removable:false` annotations (§I.6): a reducible accessor, a
missing nine-lemma, a degree-general API — a change that removes a *class* of our flags and helps
other Mathlib users, not a PR of one of our theorems.*

### M1 — a named rank-one / normed structure for `IsNonarchimedeanLocalField` *(proposed)*

- **Change.** In `Mathlib/NumberTheory/LocalField/Basic.lean`, add
  `noncomputable def IsNonarchimedeanLocalField.rankOne : (Valued.v (R := K)).RankOne` (or a
  reducible `def toNontriviallyNormedField`), plus a lemma `norm_le_norm_iff_vle :
  ‖a‖ ≤ ‖b‖ ↔ a ≤ᵥ b`. Mathlib's file already writes this `letI` block three times.
- **Retires here.** The duplicated setup in `exists_spectralNorm_of_finite`,
  `isNonarchimedeanLocalField_of_finite` and (since lcft-12) `exists_mul_repr_mem_integer`
  (`Foundations/Basic.lean`), and every later
  spectral-norm or normed-space use (e.g. node-1 ramification, node-3 completeness arguments).
  *Candidate since lcft-95 (not measured):* with `K` normed and `L` carrying the spectral norm,
  continuity of `N_{L/K}` is continuity of `det ∘ lmul` on a finite-dimensional space. That would
  replace the companion-matrix argument (`exists_norm_one_add_mul_eq`) and the hand-made
  continuity at `1` in `continuous_units_map_norm` (`Existence/NormSubgroup.lean`).
- **Status.** Not opened. Spotted in the lcft-11 review.

### M2 — `spectralNorm_pow_finrank` *(proposed)*

- **Change.** Move `spectralNorm_pow_finrank` (`‖x‖_sp ^ [L:K] = ‖N_{L/K} x‖` over a complete
  ultrametric `K`) into `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`, next to
  `spectralNorm_eq_norm_coeff_zero_rpow`.
- **Retires here.** The root-namespace helper in `Foundations/Basic.lean`.
- **Status.** Not opened.

### M3 — `ValuativeRel.vle_one_of_eval_eq_zero` (the integer ring is integrally closed) *(proposed)*

- **Change.** Move it into `Mathlib/RingTheory/Valuation/ValuativeRel/Basic.lean`. It is
  stated for the relation, so it could also be stated as
  `IsIntegrallyClosedIn 𝒪[L] L`-style API.
- **Retires here.** The helper in `Foundations/Basic.lean`.
- **Status.** Not opened.

### M4 — `groupCohomology.isIso_map_of_mulEquiv` / `mapIso` for a bijective `Rep` hom *(proposed)*

- **Change.** Add the following to `Mathlib/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean`,
  next to `groupCohomology.mapIso`. For `e : G ≃* H` and `φ : Rep.res e A ⟶ B` with
  `Function.Bijective φ.hom`, conclude `IsIso (groupCohomology.map e.toMonoidHom φ n)`. A variant of
  `mapIso` could take `(e, φ)` directly in the `map e φ` orientation, so that its `.hom` is
  syntactically `map e.toMonoidHom φ n` rather than `map e.symm.symm …`.
- **Retires here.** The local lemma `groupCohomology.isIso_map_of_mulEquiv` (lcft-16), which
  would be deleted in favour of the Mathlib one. Its soft `convert` no longer depends on this
  upstream change: it is removable locally by `exact` (see the dashboard mirror's open items).
- **Status.** Not opened. Spotted in the lcft-16 review.

- **`IsGalois.normalBasis_equivFun_smul`** (lcft-33; currently in
  `LocalClassFieldTheory/GroupCohomology/Galois.lean`). The statement:
  `(normalBasis K L).equivFun (σ • x) τ = (normalBasis K L).equivFun x (σ⁻¹ * τ)`. It belongs in
  `Mathlib/FieldTheory/Galois/NormalBasis.lean`, next to `IsGalois.normalBasis_apply`. Mathlib
  has the normal basis but no lemma about its coordinates under the Galois action, and this is
  the missing step to "`L` is coinduced as a `Gal(L/K)`-module". *Retires here:* the local
  helper; nothing else. Status: not yet proposed.
- **`MulAction.stabilizer_units_eq`** (lcft-13). The statement: for a `MulDistribMulAction G M`,
  the stabiliser of `u : Mˣ` equals the stabiliser of `(u : M)`. It belongs in
  `Mathlib/Algebra/Group/Units/Action.lean` (or next to `Units.mulDistribMulActionRight`).
  *Retires here:* ~~the soft `convert` in `Foundations.Layers::isDiscrete_unitsRep`, which becomes
  a one-line `rw`~~ **nothing by itself** (corrected at the lcft-u11 review, `0a06af7`). lcft-u11
  measured that the goal contains no `MulAction.stabilizer`, so there is no one-line `rw`. The
  `MulDistribMulAction` form (through `Units.mulDistribMulActionRight`) does not match the
  `AlgEquiv` action on `Aˣ` (`smul := Units.map f`). A hypothesis form `[MulAction G M]
  [MulAction G Mˣ] (h : ∀ g u, ((g • u : Mˣ) : M) = g • (u : M))` is the general statement
  (its own row OK), but it leaves the `convert`'s carrier crossing (Part II, *`Additive`/`Rep`
  carriers*). File facts for lcft-u41 (M14): `Mathlib/Algebra/Group/Units/Action.lean` does not
  exist at the pin; `Units.mulDistribMulActionRight` is in `Mathlib/Algebra/Group/Action/Units.lean`
  (L150). The lemma was not added to this repository, because it would have no user. Status: not
  yet proposed.

### M5 — `exists_pow_mul_le_one` *(proposed; lcft-52; renumbered from a duplicate "M4" at the `868f841` review)*

- **Change.** In `Mathlib/Algebra/Order/GroupWithZero/…` (or `Mathlib/GroupTheory/ArchimedeanDensely.lean`),
  next to `exists_pow_lt₀`, add: in a `MulArchimedean` `LinearOrderedCommGroupWithZero`, if
  `r < 1` then `∃ k, ∀ m ≥ k, γ * r ^ m ≤ 1`.
- **Retires here.** The root-namespace helper in `InvariantMap/Order.lean`. It is used twice in
  `LocalField.exists_normalBasisLatticeBound`.
- **Status.** Not opened. Spotted in the lcft-52 review.

### M6 — Teichmüller lifts for `X ^ N - X` over an adically complete local ring *(proposed; lcft-21; renumbered from a duplicate "M5" at the lcft-52 × lcft-21 merge)*

- **Change.** In `Mathlib/RingTheory/Henselian.lean` (or a new
  `Mathlib/RingTheory/Teichmuller.lean`), add
  `IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete` (with `N ∈ 𝔪`, every `a` with
  `a^N ≡ a` lifts to a unique root of `X^N - X`) and the uniqueness half. The uniqueness half is
  just `eq_of_eval_eq_zero_of_not_isUnit_sub` with the derivative-unit side condition discharged.
  `Ideal.smodEq_pow_smul_top_iff` (`x ≡ y [SMOD I^n • ⊤] ↔ x - y ∈ I^n`) belongs next to
  `SModEq.sub_mem`.
- **Retires here.** The five root-namespace helpers in `Unramified/Basic.lean`
  (`isUnit_add_of_mem_maximalIdeal`, `isUnit_natCast_mul_pow_sub_one`,
  `eq_of_pow_eq_self_of_sub_mem`, `pow_sub_pow_mem_pow_succ`,
  `exists_pow_eq_self_sub_mem_of_isAdicComplete`) and `Ideal.smodEq_pow_smul_top_iff`.
  Even before upstreaming, a prebuilt `Henselian.olean` lets the first three collapse onto Mathlib.
  (The shared tree has had one since 2026-11-01, see the lcft-21 unscanned item; importing the
  module re-routes `IsLocalRing` of fields downstream, Part II.)
- **Status.** Not opened. Spotted in the lcft-21 review.

### Repo-internal follow-up (not Mathlib): one lemma for `IsAdicComplete 𝓂[K] 𝒪[K]` *(lcft-36 review)*

- **Change.** In `Foundations/Basic.lean`, add
  `theorem LocalField.isAdicComplete_maximalIdeal : IsAdicComplete 𝓂[K] 𝒪[K]`. Its proof is the
  two-line `let := IsTopologicalAddGroup.rightUniformSpace K` /
  `have := isUniformAddGroup_of_addCommGroup (G := K)` then `inferInstance`. It could be a scoped
  instance if a global one loops.
- **Retires here.** The six in-proof copies of that idiom (`Foundations.Basic`,
  `InvariantMap.Order`, `Unramified.Basic`, `UnitsCohomology.Basic::exists_forall_sub_mem_unitsFiltration`,
  since lcft-95 `Existence.Kummer::exists_forall_exists_pow_eq`, and since lcft-96
  `Existence.ArtinSchreierCounting::exists_pow_sub_eq_of_valuation_lt_one`).
  The reviewer measured the lcft-36 copy as load-bearing: `IsPrecomplete 𝓂[L] ↥𝒪[L]` fails without it.
  The lcft-95 copy is load-bearing too (measured at `dfa57af`): without its two lines,
  `IsAdicComplete 𝓂[K] ↥𝒪[K]` fails to synthesize at L298. At `4c7a877` the two lines are
  L273–274 (the revision's docstring moved them down two lines).
  The lcft-96 copy (L280–281 at `43f5195`) is load-bearing as well: a scratch copy without the two
  lines fails to synthesize `IsAdicComplete 𝓂[K] ↥𝒪[K]` at the `exists_eq_add_mul_eval` call
  (L289). At `c8e4ca8` the two lines are L262–263: the revision's deletions moved them up 18
  lines, and the proof is otherwise unchanged.
- **Upstream angle.** Mathlib could ship this for `IsNonarchimedeanLocalField` directly (the
  uniform structure is canonical), so that it becomes an instance.

### Repo-internal follow-up (not Mathlib): `Subrepresentation.subquotient_apply_mk`

- **Change.** In `GroupCohomology/Filtration.lean`, beside `Subrepresentation.subquotient`, add
  `@[simp] lemma subquotient_apply_mk (g) (y : F₁.toSubmodule) : F₁.subquotient F₂ g
  (Submodule.Quotient.mk y) = Submodule.Quotient.mk (F₁.toRepresentation g y) := rfl`.
- **Retires here.** The local `hsq` in the reviewer-verified fix for
  `InvariantMap.Order::change::exists_tateTrivial_unitsSubgroup`, and the same step in every later
  graded-piece isomorphism (lcft-35/36-style filtrations).
- **Status: landed** in lcft-u13 (`bae8064`; reviewer-confirmed at `45ccece`) as
  `@[simp] theorem Subrepresentation.subquotient_apply_mk (F₁ F₂ : Subrepresentation ρ) (g : G)
  (y : F₁.toSubmodule) : … := rfl`, with a docstring. It is `@[defeq]`, its `simpNF` lint is
  clean, `simp only [subquotient_apply_mk]` closes its own statement, and its seam row is `OK`.
  The `hsq` was never added. The `InvariantMap.Order` site is retired, through
  `simp -implicitDefEqProofs only`. Without that option the lemma leaves no trace in the stored
  term (Part II, *Soft debt*).
- **Still open: the constructor `Subrepresentation.subquotientEquivOfSurjective`**
  (`UnitsCohomology/Basic.lean` L310, lcft-35). Worker-measured at lcft-u13 (item 3 of its
  notes); the reviewer did not reproduce it.
  - Its equivariance step `exact hequiv g x`, after `Submodule.linearMap_qext`, crosses
    `subquotient` by unification, which the scanner does not count. The auxiliary `_proof_2`
    fails the strict check with 29 needs, `Subrepresentation.subquotient`,
    `Submodule.quotEquivOfEq`, `LinearMap.quotKerEquivOfSurjective` and `Submodule.mkQ` among
    them.
  - `simp -implicitDefEqProofs only [LinearMap.comp_apply, Submodule.mkQ_apply,
    Subrepresentation.subquotient_apply_mk, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]` before the `exact`
    leaves 3 needs: `LinearMap.ker`, `Set.singleton` and `Submodule.subtype`. All three come from
    the separate `by ext x; exact (hker x).symm` step, a membership crossing of its own. Plain
    `simp only` leaves 31.
  - The three soft sites of `IsUnramified.unitsFiltrationGradedSuccIso` sit in the proofs of the
    constructor's hypotheses (they restate `unitsFiltrationGradedSuccHom … x` and the
    `integerUnitsRep` action on elements of `F₁`). They are not subquotient terms, so the lemma
    does not touch them.
  - For lcft-u15, which owns the file. It is unscanned and has no key of its own; the note of the
    `unitsFiltrationGradedSuccIso` key points here.

### Repo-internal follow-up (not Mathlib): drop the redundant `IsScalarTower K F_U F_V` restatements *(lcft-72 post-merge review)*

- **Change.** Delete each `have`/`haveI : IsScalarTower K (fixedField U) (fixedField V) :=
  .of_algebraMap_eq fun _ => rfl` that follows a `let`/`letI := fixedFieldAlgebra K h`. Mathlib's
  `IsScalarTower.of_algHom` instance supplies it (see the Part II note on fixed-field scalar
  towers).
- **Sites measured redundant.** The reviewer removed each line on its own in a scratch copy of its
  file, compiled with the lakefile options, and got no errors and no warnings.
  - *Tactic-level (proof-only changes):*
    - `Foundations/Layers.lean` L164 (`isGalois_fixedField_of_normal`), L290
      (`layerIndex_eq_finrank`) and L315 (`layerIndex_ne_zero`);
    - `Reciprocity.lean` L487 (`brauerLayerInv_inflationMap`). It was L274 when measured at
      `0a4130c`, and lcft-92 inserted lines above it. All six sites were re-located by `grep`
      on `19be492`; the other five lines are unchanged.
  - *Statement-level:* `InvariantMap/Basic.lean` L852 and L855
    (`exists_galoisUnitsMap_fixedField_inf_eq`). These are `haveI`s in the theorem type, so
    removing them changes the instance term in the statement. Re-check downstream users.
  - Each line was measured only by itself and only against its own file. Run the full gate after
    removing several at once.
- **Retires here.** Six dead lines across three modules. The seventh, lcft-72 site
  (`Compatibility.lean`, then L297, `layerInv_res`) was retired in lcft-72 revision 3 `c20a79c`.
  The reviewer confirmed it at `19be492`.
- **Status.** Open. It is cross-module (these are other tasks' proved declarations), so it is a
  follow-up task and not an lcft-72 fix.

### M7 — `Polynomial.separable_X_pow_sub_X_of_isUnit` *(proposed; lcft-23; renumbered from a duplicate "M6" at the lcft-52 × lcft-23 merge)*

- **Change.** In `Mathlib/FieldTheory/Finite/Basic.lean` (next to `galois_poly_separable`), add
  the characteristic-free statement: over any commutative ring `R`, if `1 < N` and `(N : R) - 1`
  is a unit, then `X ^ N - X` is separable, with the explicit Bezout witness. `galois_poly_separable`
  (`CharP K p`, `p ∣ q`) is then a corollary.
- **Retires here.** `Polynomial.separable_X_pow_sub_X_of_isUnit` (`Unramified/MaximalUnramified.lean`),
  and it simplifies `LocalField.separable_X_pow_card_pow_sub_X`.
- **Status.** Not opened. Spotted in the lcft-23 review.

### M8 — `ValuativeExtension.trans` / `ValuativeExtension.refl` (instance) *(proposed; lcft-58)*

- **Change.** In `Mathlib/RingTheory/Valuation/ValuativeRel/Basic.lean` (`namespace
  ValuativeExtension`), add `instance refl : ValuativeExtension A A` and
  `theorem trans [IsScalarTower A B C] [ValuativeExtension A B] [ValuativeExtension B C] :
  ValuativeExtension A C`. Each proof is a short `IsScalarTower.algebraMap_apply` + `vle_iff_vle`
  rewrite. State them at the class's own generality (`CommSemiring A`, `CommSemiring B`,
  `Semiring C`), not for fields.
- **Retires here.** `_root_.ValuativeExtension.{trans,refl}` (`InvariantMap/Basic.lean`). Smaller
  candidates from the same diff: `IntermediateField.{sup_fieldRange_eq_top, isGalois_sup_fieldRange,
  finiteDimensional_sup_fieldRange}` (`Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean`).
- **Status.** Not opened. Spotted in the lcft-58 review.

### M9 — `IsAdicComplete.exists_eq_add_mul_eval` (fixed points of `y ↦ t + c h(y)`, `c ∈ I`) *(proposed; lcft-95)*

- **Change.** In `Mathlib/RingTheory/AdicCompletion/Basic.lean` (or beside
  `IsAdicComplete.henselianRing` in `Mathlib/RingTheory/Henselian.lean`), add: if `R` is
  `I`-adically complete, `h : R[X]`, `t : R` and `c ∈ I`, then `∃ y, y = t + c * h.eval y`. Add
  the uniqueness half too (`IsHausdorff` plus the same Lipschitz bound). It is a Hensel lemma
  with no monic polynomial and no unit derivative. It covers the rescaled equations that simple
  Hensel misses, e.g. `xⁿ = u` when the residue characteristic divides `n` (Part II).
- **Retires here.** `IsAdicComplete.exists_eq_add_mul_eval` (`Existence/Kummer.lean`). The
  Teichmüller iteration of M6 is the same argument for one specific `h`.
- **Status.** Not opened. Spotted in the lcft-95 review.

### M10 — multi-generator Kummer theory *(proposed; lcft-95)*

- **Target.** `Mathlib/FieldTheory/KummerExtension.lean` (exists at the pin; it covers only
  `K⟮ⁿ√a⟯`), at the end, after `isCyclic_tfae`. The nearest neighbour is the one-generator pairing
  `autEquivRootsOfUnity`. Three PRs, in this order:
  1. *existence*, no extra import;
  2. *the Kummer map and its kernel*, extra import
     `Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity` for `HasEnoughRootsOfUnity` (one module:
     the import closure goes from 3675 to 3676 modules). The file states its one-generator results
     with `hζ : (primitiveRoots n K).Nonempty`, which is equivalent for a field; that form needs no
     import;
  3. *surjectivity and the pairing*, no further import. Surjectivity is Hilbert 90 for a character,
     proved by Dedekind independence (`linearIndependent_monoidHom` is in the closure). Using
     Mathlib's cocycle form, `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`,
     instead would import `…/GroupCohomology/Hilbert90.lean`: 524 more modules (3676 → 4200; no
     import cycle).
- **Statement.** PR 1, for `{K : Type u} [Field K]`:
  ```lean
  theorem Polynomial.separable_prod_X_pow_sub_C {n : ℕ} (hn : (n : K) ≠ 0) {s : Finset K}
      (hs : 0 ∉ s) : (∏ a ∈ s, (X ^ n - C a)).Separable
  theorem isGalois_of_isSplittingField_prod_X_pow_sub_C {L : Type*} [Field L] [Algebra K L]
      {n : ℕ} (hn : (n : K) ≠ 0) {s : Finset K} (hs : 0 ∉ s)
      [IsSplittingField K L (∏ a ∈ s, (X ^ n - C a))] : IsGalois K L
  theorem exists_pow_eq_algebraMap_of_isSplittingField_prod_X_pow_sub_C {L : Type*} [Field L]
      [Algebra K L] {n : ℕ} (hn : n ≠ 0) {s : Finset K}
      [IsSplittingField K L (∏ a ∈ s, (X ^ n - C a))] {a : K} (ha : a ∈ s) :
      ∃ α : L, α ^ n = algebraMap K L a
  /-- **Kummer extensions.** If `n ≠ 0` in `K` and `Kˣ / Kˣⁿ` is finite, there is a finite Galois
  extension `L / K` in which every element of `K` has an `n`-th root. -/
  theorem exists_isGalois_forall_exists_pow_eq (n : ℕ) (hn : (n : K) ≠ 0)
      [(powMonoidHom n : Kˣ →* Kˣ).range.FiniteIndex] :
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
        ∀ a : K, ∃ α : L, α ^ n = algebraMap K L a
  ```
  PRs 2–3, for `{K L : Type*} [Field K] [Field L] [Algebra K L] (n : ℕ) [NeZero n]
  [HasEnoughRootsOfUnity K n]`. Below, `T` stands for `Kˣ ∩ Lˣⁿ`; the source writes it out as
  `(powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L : K →* L))`.
  ```lean
  -- PR 2
  theorem exists_algebraMap_eq_of_pow_eq_one {x : L} (hx : x ^ n = 1) :
      ∃ c : K, algebraMap K L c = x
  theorem apply_div_self_eq_of_pow_eq {α β : L} (hα : α ≠ 0) (h : β ^ n = α ^ n)
      (σ : Gal(L/K)) : σ β / β = σ α / α
  noncomputable def kummerChar (α : Lˣ) {a : K} (ha : (α : L) ^ n = algebraMap K L a) :
      Gal(L/K) →* rootsOfUnity n K
  noncomputable def kummerHom : T →* (Gal(L/K) →* rootsOfUnity n K)
  theorem algebraMap_kummerHom_apply (a : T) {α : L}
      (hα : α ^ n = algebraMap K L ((a : Kˣ) : K)) (σ : Gal(L/K)) :
      algebraMap K L ((kummerHom n a σ : Kˣ) : K) = σ α / α
  theorem ker_kummerHom [FiniteDimensional K L] [IsGalois K L] :
      (kummerHom (K := K) (L := L) n).ker = (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf T
  -- PR 3
  theorem exists_apply_eq_algebraMap_mul [FiniteDimensional K L] (χ : Gal(L/K) →* Kˣ) :
      ∃ β : Lˣ, ∀ σ : Gal(L/K), σ (β : L) = algebraMap K L (χ σ : K) * β
  theorem kummerHom_surjective [FiniteDimensional K L] [IsGalois K L] :
      Function.Surjective (kummerHom (K := K) (L := L) n)
  /-- **Kummer theory.** For `L / K` finite Galois and `K` with enough `n`-th roots of unity,
  `(Kˣ ∩ Lˣⁿ) / Kˣⁿ ≃* Hom(Gal(L/K), μₙ(K))`. -/
  noncomputable def kummerEquiv [FiniteDimensional K L] [IsGalois K L] :
      T ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf T ≃* (Gal(L/K) →* rootsOfUnity n K)
  ```
  `kummerHom` is defined through the auxiliary `kummerHomFun` (a chosen root) and
  `exists_pow_eq_of_mem_comap`. The pairing holds for every finite Galois `L / K`. "`Gal(L/K)`
  abelian of exponent dividing `n`", which this entry used to require, only adds
  `#(T / Kˣⁿ) = [L : K]`. The names are proposals; they sit in the root namespace, as the file's
  `autEquivRootsOfUnity` does.
- **Not already in Mathlib.** A `grep` of `Mathlib/` for `prod_X_pow_sub_C`, `kummerHom`,
  `kummerChar`, `kummerEquiv` and "Kummer pairing" finds nothing. The file covers one generator
  (`autEquivRootsOfUnity`, `isCyclic_tfae`). `RingTheory/DedekindDomain/SelmerGroup.lean` names
  `Kˣ / Kˣⁿ ≅ H¹(K, μₙ)` only in its implementation notes. The nearest declarations are
  `Polynomial.separable_X_pow_sub_C` and Hilbert 90 in cocycle form (above). `exact?`, in a scratch
  file importing the target, finds nothing for `isGalois_of_…`, for
  `exists_isGalois_forall_exists_pow_eq`, or for the injectivity of the pairing in elementary
  form. On `separable_prod_X_pow_sub_C` it times out (`whnf`, 200000 heartbeats).
- **Verified.** The scratch files import the target plus the import listed for each PR. The target
  was built into a `/tmp` overlay, because the shared tree has no `KummerExtension.olean`. Every
  PR 1–3 declaration is proved, with axioms `[propext, Classical.choice, Quot.sound]` and no
  warning.
  - PR 1 is the repository's proof, ported as it is, except that `s : Finset Kˣ` becomes
    `s : Finset K` with `0 ∉ s`, and its separability and root blocks become the lemmas
    `separable_prod_X_pow_sub_C` and
    `exists_pow_eq_algebraMap_of_isSplittingField_prod_X_pow_sub_C`.
  - PR 2 ports the repository's Kummer character (`κ` and the injectivity step of
    `ker_le_range_powMonoidHom`), with the values moved into `μₙ(K)` by
    `rootsOfUnityEquivOfPrimitiveRoots`.
  - PR 3 is new.
  - The repository's counting form, re-proved from `kummerHom` and `ker_kummerHom` (plus
    `Mathlib.GroupTheory.FiniteAbelian.Duality`), is axiom-clean, and its proof drops from 102 to
    61 lines.
  - A dependency probe from the root: both repository declarations reach only `Init`,
    `Batteries` and `Mathlib`.
- **Retires here.** In `Existence/Kummer.lean`:
  - `exists_isGalois_forall_exists_pow_eq` (root namespace) is deleted. The Mathlib theorem has
    the same name and shape (explicit `n`), and `K : Type u` covers the caller's `K : Type`
    (`Reciprocity.lean`, `containsNormSubgroup_range_powMonoidHom_of_hasEnoughRootsOfUnity`,
    unchanged; its call shape was checked in the scratch file). The module's import
    `Mathlib.FieldTheory.SplittingField.Construction`, used only by that theorem, gives way to
    `Mathlib.FieldTheory.KummerExtension` (for `kummerHom`).
  - `IsGalois.ker_le_range_powMonoidHom` stays, as a corollary of `ker_kummerHom`. Its form (any
    surjection `r`) is specific to reciprocity, not a Mathlib statement. Its proof loses `κ` and
    the injectivity block; the counting tail stays.
  - In the blueprint, `thm:kummer-extension` then cites the Mathlib theorem, and the proof of
    `thm:kummer-counting` cites the pairing.
- **Depends on / blocks.** No other entry. PR 2 does not need PR 1, and PR 3 needs PR 2; the
  repository change needs PRs 1–2. M11 answers the same file's Artin–Schreier TODO, independently.
- **Status.** Not opened.

### M11 — Artin–Schreier theory *(proposed; lcft-96)*

- **Target.** A new file, `Mathlib/FieldTheory/ArtinSchreier.lean`. Its imports grow with each
  PR, and every one was measured as needed (dropping it breaks the scratch file):
  - PR 1: `Mathlib.FieldTheory.Finite.Basic` and `Mathlib.FieldTheory.SplittingField.Construction`;
  - PR 2: `Mathlib.FieldTheory.Galois.Basic` replaces the latter, and
    `Mathlib.RingTheory.Norm.Basic` and `Mathlib.Algebra.CharP.IntermediateField` are added;
  - PR 3: `Mathlib.FieldTheory.Galois.Infinite` (which then implies `…Galois.Basic`) and
    `Mathlib.FieldTheory.IsSepClosed` are added, and
    `Mathlib.Topology.Algebra.Group.TopologicalAbelianization` for the optional item below. PR 3
    may go in a file of its own if reviewers want PRs 1–2 light.

  PR 1 also adds one lemma to each of two existing files, beside a neighbour:
  `Subfield.sub_mem_bot_iff_pow_sub_eq` beside `Subfield.mem_bot_iff_pow_eq_self` in
  `Mathlib/FieldTheory/Finite/Basic.lean`, and `map_zmodCast` beside `ZMod.ringHom_map_cast` in
  `Mathlib/Data/ZMod/Basic.lean`.
- **Statement.** Variables `{K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]`, already
  the repository's. The module `Existence/ArtinSchreier.lean` has 24 declarations; a probe lists 25
  constants, the extra one being the generated `artinSchreierRoot.congr_simp`. 22 of the 24 use
  only Mathlib.
  - *Prerequisites* (both renamed):
    ```lean
    @[simp] theorem map_zmodCast {R S F : Type*} [NonAssocRing R] [NonAssocRing S]
        [FunLike F R S] [RingHomClass F R S] (f : F) {n : ℕ} (i : ZMod n) :
        f (i.cast : R) = (i.cast : S)
    theorem Subfield.sub_mem_bot_iff_pow_sub_eq (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
        [CharP F p] {x y : F} : x - y ∈ (⊥ : Subfield F) ↔ x ^ p - x = y ^ p - y
    ```
    `map_zmodCast` replaces the root-namespace `map_zmodCastHom`, named like `map_natCast` and
    `map_intCast`. It needs no `CharP` and is in simp-normal form (`ZMod.castHom_apply` is
    `@[simp]`); the repository statement is `map_zmodCast f i`, up to that `rfl`.
  - *Name check of `CharP.exists_castHom_eq_sub_of_pow_sub_eq`.* Mathlib has no
    `CharP.*castHom*` declaration. Its `ZMod.castHom` lemmas live in `ZMod` (`castHom_apply`,
    `castHom_injective`, `fieldRange_castHom_eq_bot`), and it states prime-field membership with
    `⊥ : Subfield F` (`Subfield.mem_bot_iff_pow_eq_self`, `mem_bot_iff_intCast`). So the lemma
    becomes the iff above, and its existential is the term
    `(ZMod.fieldRange_castHom_eq_bot p).ge ((Subfield.sub_mem_bot_iff_pow_sub_eq _ p).2 h)`. Its two
    field-level uses (irreducibility, the splitting field) become `bot_le`, with no `ZMod` at
    all.
  - *PR 1, the polynomial facts* (names unchanged): `Polynomial.separable_X_pow_sub_X_sub_C` (needs
    only `[CharP K p]`), `monic_…`, `natDegree_…`, `splits_…` and `irreducible_X_pow_sub_X_sub_C`.
  - *PR 2, the extension.* The binders are `{E} [Field E] [Algebra K E] {β : E} {a : K}
    (hβ : β ^ p - β = algebraMap K E a)`, plus `(ha : ∀ b : K, b ^ p - b ≠ a)` where marked *(ha)*.
    - Unchanged: `IntermediateField.isSplittingField_adjoin_simple_of_pow_sub_eq`, `isGalois_…`,
      `finiteDimensional_…` and `norm_adjoin_simple_gen_of_pow_sub_eq` *(ha)*.
    - New: `minpoly.eq_X_pow_sub_X_sub_C` *(ha)* (factored out of the norm proof),
      `IntermediateField.finrank_adjoin_simple_of_pow_sub_eq` *(ha)*, and the cyclic Galois group,
      the analogue of `autEquivZmod`:
    ```lean
    noncomputable def IntermediateField.autEquivZModOfPowSubEq (hβ) (ha) :
        Gal(K⟮β⟯/K) ≃* Multiplicative (ZMod p)
    theorem IntermediateField.cast_autEquivZModOfPowSubEq_apply (hβ) (ha) (σ : Gal(K⟮β⟯/K)) :
        ((Multiplicative.toAdd (autEquivZModOfPowSubEq p hβ ha σ)).cast : K⟮β⟯) =
          σ (AdjoinSimple.gen K β) - AdjoinSimple.gen K β
    theorem IntermediateField.isCyclic_of_pow_sub_eq (hβ) (ha) : IsCyclic Gal(K⟮β⟯/K)
    ```
    (with the auxiliary `exists_cast_eq_apply_gen_sub_of_pow_sub_eq`). A statement that mentions
    `ZMod.castHom (dvd_refl p) K⟮β⟯` does not elaborate under `[CharP K p]` alone. Instance search
    solves `CharP`'s characteristic as an out-parameter and commits to its first answer,
    `CharP K⟮β⟯ (ringChar E)` (through `IntermediateField.charP'` and `ringChar.charP`), so
    `IntermediateField.charP` is never tried (`trace.Meta.synthInstance`). That is why PR 2
    states its values with `ZMod.cast`.
  - *PR 3, the character on `Gal(Kˢᵉᵖ/K)`.* Names and statements unchanged:
    `SeparableClosure.exists_pow_sub_eq`, `artinSchreierRoot`, `artinSchreierRoot_pow_sub`,
    `artinSchreierChar`, `artinSchreierChar_apply_eq_one_iff`, `artinSchreierChar_add`,
    `artinSchreierChar_eq_one_iff`, `fixingSubgroup_le_ker_artinSchreierChar` and
    `isOpen_ker_artinSchreierChar`. Restated with `ZMod.cast`:
    `exists_castHom_eq_apply_artinSchreierRoot_sub` becomes
    `exists_cast_eq_apply_artinSchreierRoot_sub`, and `castHom_artinSchreierChar` becomes
    `cast_artinSchreierChar_apply`. Neither is used outside the module. The character stays on
    `SeparableClosure`. Mathlib's `Field.absoluteGaloisGroup` is `Gal(K̄/K)`, and for an imperfect
    `K` its fixed field is the perfect closure, not `K`; `artinSchreierChar_eq_one_iff` uses
    `InfiniteGalois.fixedField_bot`.
  - *Not a Mathlib proposal.* `SeparableClosure.artinSchreierCharAb` and its `_mk` are typed on
    CFT_clean's `ContinuousCohomology.profiniteAbelianization`. They are the only two of the 24
    that reach `CFT` constants (`profiniteAbelianization`, `commutatorClosure`,
    `instNormalCommutatorClosure`), and they stay here as the bridge.

    Optional in PR 3: the same `QuotientGroup.lift`, typed on Mathlib's
    `TopologicalAbelianization Gal(Kˢᵉᵖ/K)`. That type is `rfl`-equal to CFT_clean's at default
    transparency, but not under `with_reducible_and_instances`, because `commutatorClosure` is an
    `@[implicit_reducible] def`. Measured on the repository: the body of `artinSchreierSymbol`
    accepts the retyped character, and `rfl` proves the two symbols equal. Its consumers do not
    accept it as they stand. In a scratch copy of `Existence/ArtinSchreierSymbol.lean`,
    `artinSchreierSymbol_eq_one_iff` stops elaborating: `χ.ker` does not coerce to
    `Set (profiniteAbelianization …)`, and with that ascription retyped, `closure_minimal`
    rejects it next.
  - *Also fits (the lcft-96 review's optional (d)).* `LocalField.artinSchreierRange` and
    `mem_artinSchreierRange` (`Existence/ArtinSchreierCounting.lean`) are `℘(K)` for any field of
    characteristic `p`, and the probe finds only Mathlib in them. They could join PR 1; not
    drafted.
- **Not already in Mathlib.** A `grep` of `Mathlib/` for
  `ArtinSchreier|Artin-Schreier|Artin–Schreier|X_pow_sub_X_sub_C|X ^ p - X - C` finds only the
  TODO in `KummerExtension.lean` (docstring, L54). `Mathlib/Data/ZMod/` has no `RingHomClass`
  lemma; `ZMod.ringHom_map_cast` is about maps into `ZMod n`.

  `exact?`, in a scratch file importing PR 3's five modules, finds nothing for the separability,
  the irreducibility, `IsGalois`, the norm, the degree, the `IsCyclic` statement, or
  `Subfield.sub_mem_bot_iff_pow_sub_eq`. On `map_zmodCast` it times out (`isDefEq`, 200000
  heartbeats), and `simp` makes no progress.
- **Verified.** A scratch draft of the whole file compiles: the repository's proofs adapted to the
  names above, and the new declarations proved. It is axiom-clean
  (`[propext, Classical.choice, Quot.sound]`; `map_zmodCast` has `[propext, Quot.sound]`) and
  gives no warning.
  - The draft was split into one scratch file per PR, each with exactly its PR's imports (PR 3
    with and without the optional item), and all compile.
  - Each prerequisite compiles against its target module alone.
  - A dependency probe from the root: the 22 Mathlib-only declarations reach only `Init`,
    `Mathlib` and constants of the module itself.
- **Retires here.** `Existence/ArtinSchreier.lean` shrinks to `artinSchreierCharAb` and its `_mk`,
  and its imports shrink to match. The optional item retires those two only if their consumers
  are retyped (above). The module's callers, in `Existence/ArtinSchreierSymbol.lean`, use only
  names that do not change. In the blueprint, the `\lean{}` lists of
  `thm:artin-schreier-irreducible`, `thm:artin-schreier-extension`, `def:artin-schreier-character`
  and `thm:artin-schreier-character` then cite Mathlib, with the four renamed entries.
- **Depends on / blocks.** PR 1 → PR 2 (`autEquivZModOfPowSubEq` uses `map_zmodCast`) → PR 3.
  Independent of M10 and M12.
- **Status.** Not opened.

### M12 — `CommGroup.card_monoidHom_multiplicative_zmod_le` and the equality *(proposed; lcft-96)*

- **Target.** `Mathlib/GroupTheory/FiniteAbelian/Duality.lean` (exists at the pin), beside
  `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`. No extra import. The instance goes into
  `Mathlib/RingTheory/RootsOfUnity/EnoughRootsOfUnity.lean`, beside
  `instance : HasEnoughRootsOfUnity M 1`. One PR.
- **Statement.**
  ```lean
  /-- `ℤ/n`, written multiplicatively, has enough `n`-th roots of unity. -/
  instance ZMod.hasEnoughRootsOfUnity_multiplicative (n : ℕ) [NeZero n] :
      HasEnoughRootsOfUnity (Multiplicative (ZMod n)) n
  /-- A finite commutative group whose exponent divides `n ≠ 0` has exactly `Nat.card G`
  homomorphisms to `ℤ/n`. -/
  theorem CommGroup.card_monoidHom_multiplicative_zmod_of_exponent_dvd (G : Type*) [CommGroup G]
      [Finite G] {n : ℕ} [NeZero n] (h : Monoid.exponent G ∣ n) :
      Nat.card (G →* Multiplicative (ZMod n)) = Nat.card G
  /-- A finite commutative group `G` has at most `Nat.card G` homomorphisms to `ℤ/n`. -/
  theorem CommGroup.card_monoidHom_multiplicative_zmod_le (G : Type*) [CommGroup G] [Finite G]
      (n : ℕ) : Nat.card (G →* Multiplicative (ZMod n)) ≤ Nat.card G
  ```
  - *The equality is proposed.* It is the neighbour applied to `M = Multiplicative (ZMod n)`,
    through the instance and `MulEquiv.monoidHomCongrRight toUnits`.
  - The inequality follows by factoring through `G ⧸ Gⁿ`, whose exponent divides `n`. Its
    `[NeZero n]` is dropped, because for `n = 0` the only homomorphism `G →* Multiplicative ℤ` is
    `1`.
  - The iff, `= ↔ Monoid.exponent G ∣ n` for `n ≠ 0`, is true but not proposed, for want of a
    user.
  - The proof needs no field. The repository's proof embeds `ℤ/n` into `(ℚˢᵉᵖ)ˣ`, which needs
    `Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed`, and `Duality.lean` does not import it.
- **Not already in Mathlib.** No `ZMod`-valued dual is packaged.
  - `AddChar.card_eq` (`Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean` L102) is for `ℂ`
    and `AddChar.card_addChar_le` (`…/Orthogonality.lean` L82) for an `RCLike` target. The
    neighbour is for `Mˣ`, with `M` having enough roots of unity.
  - No `Module.Dual (ZMod n)` statement exists. For `n` prime its ingredients do exist
    (`AddCommGroup.zmodModule`, `AddMonoidHom.toZModLinearMapEquiv`, `Subspace.dual_finrank_eq`),
    but there is no count. `ZMod.lift` is about maps out of `ZMod n`.
  - A `grep` for `→* Multiplicative (ZMod` finds only
    `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod` and `CoxeterSystem.lengthParity`,
    and one for `HasEnoughRootsOfUnity (Multiplicative` finds nothing.
  - `exact?` (importing the target) finds nothing for the three statements.
- **Verified.** A scratch file importing only the target proves all three, axiom-clean
  (`[propext, Classical.choice, Quot.sound]`), with no warning. The instance also compiles against
  `EnoughRootsOfUnity.lean` alone. A dependency probe from the root: the repository lemma reaches
  only `Init` and `Mathlib`. The new proof replaces the repository's rather than porting it.
- **Retires here.** `Existence/ArtinSchreierSymbol.lean` loses three things:
  - `CommGroup.card_monoidHom_multiplicative_zmod_le`;
  - the `have : NeZero p` at its only call site, in
    `containsNormSubgroup_of_index_eq_charP_of_denseRange`;
  - the module's `public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed`.

  Measured in a scratch copy of the module with the Mathlib lemmas: it compiles without the import
  and without the `have`. Without the import, the repository's own proof fails to find
  `HasEnoughRootsOfUnity (SeparableClosure ℚ) n`. In the blueprint, `thm:card-monoidHom-zmod`
  then cites Mathlib.
- **Depends on / blocks.** None.
- **Status.** Not opened.

### Repo-internal follow-up (not Mathlib): compile the PDF blueprint in the gate *(lcft-80 review)*

- **Change.** Add a step to `scripts/local-cft-gate.sh` after step (4):
  - copy `blueprint/src` *as a subdirectory* of a `mktemp -d` directory `$T`
    (`cp -r blueprint/src "$T"`, giving `$T/src`), so the build output never touches the tree;
  - run `latexmk -pdf -interaction=nonstopmode -halt-on-error print.tex` in `$T/src`;
  - fail on a non-zero exit, or on any `undefined` line in the final `$T/print/print.log` other
    than `LaTeX Font Warning: Font shape …`. The log is **not** beside `print.tex`:
    `blueprint/src/latexmkrc` sets `$out_dir = '../print'`. A copy whose files sit directly in
    `$T` therefore writes to `$(dirname "$T")/print`, which every such run shares. (At the
    lcft-90 re-review of `ff2b416`, a copy at `/tmp/lcft90r3/bp-head` wrote
    `/tmp/lcft90r3/print/print.pdf`.)
  - print a notice and skip the step when `latexmk` is not on `PATH`.

  Both builds measured at the lcft-80 review took about a second together.
- **Why.** No gate step reads the `.tex` as TeX. `blueprint_anchor.py` matches `\lean{}` names
  textually, so an undefined macro, or a `\uses{}`/`\ref` to a missing label, passes the gate.
  lcft-52's `\Tr_{L/K}` (`content.tex` L1272–1274, `17a71f6`) left `main`'s PDF build broken for
  39 merges, until lcft-80 added the macro.
- **Retires here.** The manual reviewer step added to Part I §3.
- **Status.** Open. The gate script is outside the reviewer's write scope, so this needs an
  infrastructure task.

### Repo-internal follow-up (not Mathlib): one home for the Galois-correspondence and bridge helpers *(lcft-90 review)*

- **Change.** Move four helpers to `Foundations/Layers.lean`:
  - `SeparableClosure.exists_openNormalSubgroup_coe_eq` and `SeparableClosure.fixedField_inf`
    (now `_root_`-prefixed in `InvariantMap/Basic.lean`, anchored in `thm:brauer-split`), placed
    beside `finiteDimensional_fixedField` and `isGalois_fixedField` and re-anchored in
    `thm:open-subgroup-fixed-field`;
  - lcft-90's `SeparableClosure.coe_layerNorm_quotientUnitsHom` and `mem_normImage_unitsRep_iff`
    (now in `Reciprocity.lean`, anchored in `thm:local-reciprocity-ker`), placed beside
    `quotientUnitsHom` and `bijective_quotientUnitsHom` and re-anchored in `thm:layer-coeff-iso`.

  `Layers.lean` already imports CFT_clean's `ClassFormations`, so `layerNorm` and `normImage` are
  in scope there. Check that Mathlib's `…GroupCohomology.Hilbert90` (which provides
  `norm_ofAlgebraAutOnUnits_eq`) is in its import closure, or add it.
- **Why.** All four are facts about `Gal(Kˢᵉᵖ/K)` and the layer bridge for an arbitrary field,
  not about the Brauer group or reciprocity. An upstream PR would put them with the Krull
  correspondence and the bridge. In their current homes they are hard to find: lcft-90 re-built
  the witness of `exists_openNormalSubgroup_coe_eq` inline (sent back at `c2983f1`, fixed in
  `ff2b416`). The lemma now has three callers, and only one of them (`brauer_split_unramified`)
  is in its own module. The other two, `brauerInv_surjective` and
  `mem_universalNormSubgroup_iff`, are in `Reciprocity.lean`.
- **Retires here.** The two `_root_.` prefixes, and the second `namespace SeparableClosure` block
  in `Reciprocity.lean` together with its duplicate `G_K` local notation.
- **Status.** Open, not requested (re-confirmed at the lcft-90 re-review of `ff2b416`). It is
  cross-node (it moves proved declarations of lcft-93 and lcft-90), and the task protocol puts a
  helper directly above its first user, so it needs its own task.
- *Added at the lcft-96 re-review (`c8e4ca8`).*
  - **New site:** `Existence/ArtinSchreierSymbol.lean` L145–149, in
    `artinSchreierSymbol_apply_eq_one_of_mem_range_norm`. It is an inline copy of the lemma's
    witness, written because the lemma is out of reach there (the mirror's info item).
  - **Two constraints on the move.** Generalise the lemma to `(F : Type*)`, because the Symbol
    section is universe-polymorphic. And put it in a module inside the closure of
    `Existence.ArtinSchreierSymbol`. `Foundations/Layers.lean`, the destination proposed above, is
    *not* in that closure: it imports CFT_clean's `ClassFormations`, and no `Existence.*` module
    imports it. A home that works for both is a small new Krull-correspondence module that imports
    only `Mathlib.FieldTheory.Galois.Infinite` (prebuilt: `Existence/ArtinSchreier.lean` already
    imports it) and is imported by both `Foundations/Layers.lean` and `Existence/ArtinSchreier.lean`.
    Upstream, it belongs in `Mathlib/FieldTheory/Galois/Infinite.lean` beside
    `InfiniteGalois.normal_iff_isGalois`: Mathlib's `FieldTheory/` has no `OpenNormalSubgroup`
    constructor at all at this pin.
  - **It also repairs a `\uses` pair.** Re-anchoring the lemma at `thm:open-subgroup-fixed-field`,
    as proposed above, fixes the pre-existing unreachable pair
    `thm:local-reciprocity-ker → thm:brauer-split`. That pair is carried by this lemma, which
    `mem_universalNormSubgroup_iff` has called since lcft-90 `ff2b416`, and
    `thm:local-reciprocity-ker` already reaches `thm:open-subgroup-fixed-field` (see the `\uses`
    repair follow-up).
- *Update (lcft-u20 review, `e822d01`).* The blueprint half has landed: both lemmas' `\lean{}`
  entries and `-- blueprint:` comments name `thm:open-subgroup-fixed-field`, and the
  `thm:local-reciprocity-ker → thm:brauer-split` pair is gone. What is left for lcft-u34 is the
  Lean move; the comment lines travel with the code. The `\uses` repair follow-up also proposes
  one more re-anchoring for lcft-u34 (`exists_units_fixedField_eq`, to `thm:units-invariants`).

### Repo-internal follow-up (not Mathlib): a base-field unit API for `Kˣ` *(lcft-94 review)*

- **Change.** In `UnitsCohomology/Basic.lean`, beside `uniformizerUnit` and
  `addVal_uniformizerUnit` (anchored at `thm:units-split`), add the base-field versions of facts
  that are now stated only for `L / K` or only inline:
  - `LocalField.unitPart K : Kˣ →* 𝒪[K]ˣ`, `y ↦ y π^{-v_K(y)}` (`π = uniformizerUnit K`), with
    `units_map_unitPart : Units.map 𝒪[K].subtype (unitPart K y) = y * π ^ (-v_K y)` and
    `unitPart_of_addVal_eq_zero : v_K y = 0 → Units.map 𝒪[K].subtype (unitPart K y) = y`;
  - `LocalField.exists_sub_one_notMem_maximalIdeal_pow : u ≠ 1 → ∃ m, (u : 𝒪[K]) - 1 ∉ 𝓂[K] ^ m`
    (Krull);
  - `Subgroup.isOpen_of_forall_valuation_sub_one_lt` for `Kˣ`: a subgroup containing
    `{y | v(y − 1) < γ}` for some `γ ≠ 0` is open.

  *Placement corrected at the lcft-u0 review (`cabbed4`).* This entry used to offer
  `Foundations/Basic.lean`, beside `ker_addVal`, as an alternative home. That module imports no
  project module, so it cannot see `uniformizerUnit` (`UnitsCohomology/Basic.lean`), and
  `ker_addVal`'s node `thm:addVal-surjective-ker` does not reach `thm:units-split`. Only the π-free
  items (Krull, the openness criterion), or a `unitPart` that takes π as a parameter, can sit
  beside `ker_addVal`. The other way round is to move `uniformizerUnit` and
  `addVal_uniformizerUnit` down to `Foundations/Basic.lean` first (names unchanged, re-anchored,
  walk clean).
- **Sites.**
  - `Reciprocity.lean`, in `exists_subgroup_isOpen_finiteIndex_notMem`: `ψ`/`ρ` (L812–828), the
    Krull step (L830–835) and `hopen` (L769–776), at `814fbcc`. They were L812–829, L831–836 and
    L769–776 at `bc942a0`; the revision's golf shortened the branch. At `dfa57af` (lcft-95) all
    three are one line lower (L813–828 for `ψ`/`ρ`, L831–836, L770–777), because lcft-95 adds
    the import line `LocalClassFieldTheory.Existence.Kummer` at L9.
  - `InvariantMap/Order.lean` L555, the `hopen` for `𝒪[L]ˣ`, which is the same argument for the
    units of the integers. The `bc942a0` entry said L556, which is the `refine` line; the `have`
    is at L555. The file is not touched by lcft-94.
  - `UnitsCohomology/Basic.lean`, `eq_zero_of_forall_mem_unitsFiltration`, the same Krull step
    for `𝒪[L]`.
  - *Added at the lcft-95 review (`dfa57af`):* `Existence/Kummer.lean` L317–331 (L319–333 at
    `4c7a877`), in
    `finiteIndex_range_powMonoidHom`. It copies the 13-line `ψ`/`ρ` block above line for line
    (Reciprocity L813–828 at `dfa57af`, minus its two-line `hψ0`). This is the second inline
    copy; a third must extract `unitPart` (see the dashboard mirror's watch item).
  - *Added at the lcft-96 review (`43f5195`):* two pointwise unit-part steps in
    `Existence/ArtinSchreierCounting.lean`, `valuation_eq_zpow_addVal` (L92–96) and
    `index_higherUnitGroup_one_sup_le` (L651–656; L628–633 at `c8e4ca8`, after revision 1's
    deletions). They need `x π^{-m} ∈ 𝒪[K]ˣ` for one `x`, not
    the hom `ρ`, so a `units_map_unitPart`-style lemma retires them. `valuation_eq_zpow_addVal`
    (`v(x) = v(π)^{v_K(x)}`) belongs in the API itself, beside `addVal_uniformizerUnit`: its
    statement mentions `uniformizerUnit K`, so it cannot move beside `ker_addVal` unchanged.
- **Where the difficulty lies.** `IsUnramified.unitsRetraction` cannot be instantiated at
  `L = K`, because `IsUnramified K K` does not synthesize: its algebra is
  `Valuation.HasExtension.instAlgebraInteger`, not reducibly `Algebra.id` (Part II, *Reusing the
  `L / K` units API at `L = K`*). `eq_zero_of_forall_mem_unitsFiltration K K` does instantiate, but
  only through a `Gal(K/K)`-representation. So the base-field API has to come first. If `unitPart` takes the uniformiser as a parameter (`π : Lˣ` with `v_L(π) = 1`), then
  `unitsRetraction` is `unitPart` at `π := algebraMap K L (uniformizerUnit K)`, and `IsUnramified`
  is needed only to prove `v_L(π) = 1`. The relative map must keep `π ∈ K`, because that is what
  makes it `Gal(L/K)`-equivariant.
- **Anchoring** *(measured at lcft-u0 revision 1, `8ccb064`; the reviewer reproduced it with an
  independent textual `\uses` closure of `content.tex`, 135 nodes, acyclic before and after
  lcft-u20's twelve edges).* Anchor a `uniformizerUnit`-using item at `thm:units-split` (or the
  node the walk shows), never at `thm:addVal-surjective-ker`, whose closure is only
  {`def:normalized-valuation`, `def:dvr-addVal`, `def:local-field`}. With lcft-u20's edges, the
  site nodes `thm:open-finite-index-separate`, `thm:pow-subgroup-finite-index`,
  `thm:artin-schreier-counting` and `thm:units-cohomologically-trivial` reach both
  `thm:units-split` and `thm:addVal-surjective-ker`. `thm:exists-tateTrivial-units-subgroup`
  (InvariantMap.Order) reaches neither. So the openness criterion, which both it and
  Reciprocity's `hopen` use, needs one of three things:
  1. an anchor both nodes reach: exactly `def:local-field`, `def:extension-valuation`,
     `thm:extension-valuation-unique`, `thm:finite-ext-local-field`, `def:galois-units-rep`,
     `def:integer-units-rep` and `thm:integer-isInvariant` (the anchor must also reach the anchors
     of what the criterion uses);
  2. an edge from `thm:exists-tateTrivial-units-subgroup` to `thm:units-split` or
     `thm:addVal-surjective-ker`, cycle-free since neither reaches it;
  3. no anchor.
- **Retires here.** The inline constructions at the sites above. The `bc942a0` entry also listed
  the `hu ▸` cast in lcft-94's `v(x) = 0` branch. That cast is already gone: the revision
  `4a19807` substituted `y` with `obtain ⟨u, rfl⟩` (Part II, *Reusing the `L / K` units API at
  `L = K`*).
- **Status.** Filed as `lcft-u35-base-field-unit-api` by lcft-u0 (`cabbed4`). Placement and
  anchors were corrected at revision 1 (`8ccb064`); open. It was not requested before: the
  lcft-94 re-review of `814fbcc` and the lcft-95 re-review of `4c7a877` both re-confirmed that. It
  moves code across proved declarations of lcft-31 (`unitsRetraction`), lcft-36's node
  (`eq_zero_of_forall_mem_unitsFiltration`), lcft-52 (`exists_tateTrivial_unitsSubgroup`) and
  lcft-94, so it needed its own task.

### Repo-internal follow-up (not Mathlib): repair the pre-existing `\uses` edges *(lcft-96 re-review; retired by lcft-u20)*

- **Finding.** The lcft-96 revision's notes reported, "for triage", about two dozen pre-existing
  node pairs where a declaration uses a constant anchored at a node outside its node's `\uses`
  closure. The reviewer re-ran the walk over all 432 `\lean{}` names at `c8e4ca8` (Part II,
  *Auditing a node's `\uses{}`*, *The whole blueprint in one probe*). Edge counts: 582 same-node,
  717 direct, 508 reachable-only, 55 unreachable, and 69 hits on constants that no node anchors.
  The 55 unreachable edges fall into **23 node pairs**. None involves a lcft-96 node (the 13
  Artin–Schreier nodes walk clean: 179 direct, 95 same-node, 0 reachable-only, 0 unreachable).
  The walk finds no cycle and no undefined label, and all 132 nodes are `\leanok`.
- **Six pairs are aux-cache artifacts. No action.** In each, the only carriers are another
  declaration's `_proof_i`, which Lean shares within a module (Part II):
  `def:layer-galois-equiv → thm:units-invariants` and
  `thm:open-subgroup-fixed-field → thm:units-invariants` (`unitsRepInvariantsEquiv._proof_4/5`,
  `unitsRepInvariantsEquivFixedField._proof_7`);
  `def:tate-nakayama-duality`, `def:universal-norm-subgroup` and `thm:brauer-iso` →
  `def:local-reciprocity` (`localReciprocityMap._proof_1/2/5/6`);
  `thm:brauer-iso → def:universal-norm-subgroup` (`universalNormSubgroup._proof_4/8/9`).
- **Three pairs are inverted anchors.** The missing edge would close a cycle, so the helper must
  move:
  - `LocalField.finite_integer_quotient_maximalIdeal` (instance, `Unramified/Basic.lean` L96;
    anchored at `def:frobenius`), used by `thm:gal-residue-bijective`
    (`natCard_residueGal_eq_inertiaDeg`) and `thm:unramified-splitting-field`
    (`IsUnramified.isSplittingField`), both upstream of `def:frobenius`. It is also used, through
    addable edges, by `thm:units-cohomologically-trivial` (`IsUnramified.tateTrivial_integerUnits`)
    and `thm:unramified-of-degree` (`exists_isSplittingField_finrank_eq`). **Re-anchor** at a
    common ancestor of all five users. The latest is `thm:isUnramified-iff`. That one move
    retires all four of its pairs.
  - `SeparableClosure.exists_units_fixedField_eq` (`Foundations/Layers.lean` L105; anchored at
    `thm:layer-coeff-iso`), used by `thm:units-invariants` (`unitsRepInvariantsEquivFixedField`),
    which `thm:layer-coeff-iso` reaches. **Re-anchor** at `def:units-rep` or `thm:krull-galois`
    (the latest common ancestors).
- **Fourteen pairs are addable missing edges.** Two of them,
  `thm:units-cohomologically-trivial → def:frobenius` and
  `thm:unramified-of-degree → def:frobenius`, are carried by
  `finite_integer_quotient_maximalIdeal` and go away with its re-anchoring above. For the other
  12, add the target to the source's statement `\uses` when the carrier occurs in a
  statement-level declaration, and to its proof `\uses` otherwise:

  | source node | target node | carrier (used by) |
  |---|---|---|
  | `def:integer-units-rep` | `thm:integer-isInvariant` | `integerMulSemiringAction` (`integerUnitsRep`) |
  | `def:units-filtration` | `thm:integer-isInvariant` | `integerMulSemiringAction` (`unitsFiltration`, `smul_mem_maximalIdeal_pow`) |
  | `thm:herbrand-units` | `thm:integer-isInvariant` | `integerMulSemiringAction` (`herbrandG_units`, `herbrandGDefined_and_herbrandG_eq_one_integerUnits`) |
  | `thm:valuation-ses` | `thm:integer-isInvariant` | `integerMulSemiringAction` (`unitsShortComplex`, `addVal_algEquiv`, `dvrAddVal_smul`) |
  | `def:inv` | `thm:gal-max-unramified` | `unramifiedOfDegree_zero` (`isGalois_unramifiedOfDegree_of_isAlgClosed`) |
  | `thm:brauer-iso` | `thm:gal-max-unramified` | `isGalois_unramifiedOfDegree` (`brauerInv_surjective`) |
  | `thm:brauer-split` | `thm:gal-max-unramified` | `isGalois_unramifiedOfDegree` (`brauer_split_unramified`) |
  | `thm:brauer-split` | `def:inv` | `IntermediateField.sup_fieldRange_eq_top` (`exists_galoisUnitsMap_fixedField_inf_eq`) |
  | `thm:brauer-split` | `thm:layer-coeff-iso-inf-res` | `ModuleCat.hom_apply_eq_of_inv_comp_eq` (`quotientCohH2UnitsIso_inflationMap`) |
  | `thm:local-reciprocity-ker` | `thm:brauer-split` | `SeparableClosure.exists_openNormalSubgroup_coe_eq` (`mem_universalNormSubgroup_iff`) |
  | `thm:units-cohomologically-trivial` | `thm:exists-tateTrivial-units-subgroup` | `groupCohomology.tateTrivial_of_isComplete_filtration` (`IsUnramified.tateTrivial_integerUnits`) |
  | `thm:units-filtration-graded` | `thm:complete-filtration` | `Subrepresentation.subquotient`, `…subquotientRep` (`unitsFiltrationGradedSuccIso`, `…ZeroIso`) |

  Accounting: 17 declaration-level pairs = 3 inverted + 14 addable. The two re-anchorings retire
  the 3 inverted pairs and 2 addable ones, which leaves these 12 rows. Two shortcuts:
  - the `exists_openNormalSubgroup_coe_eq` row is also retired by the re-anchoring in the *one
    home for the Galois-correspondence helpers* follow-up;
  - `integerMulSemiringAction` (`Unramified/Basic.lean` L48, the action of `Gal(L/K)` on
    `𝒪[L]`, anchored at `thm:integer-isInvariant`) is used by declarations of 12 nodes, and only
    the four rows above lack the edge. Its own body uses only `algEquiv_vle_iff`, so its anchor is
    sound, and the minimal repair is to add those four edges. The only cycle-free re-anchoring,
    at `thm:finite-ext-local-field`, the latest common ancestor of its 12 users, would be a design
    change, not a repair (measured, not recommended).
- **Where the difficulty lies.** Nothing is hard: each fix is a `\uses` edit or a one-name move
  between `\lean{}` lists, followed by a re-run of the probe. But the source nodes belong to 11
  closed tasks (measured from the task descriptions: lcft-13, 21, 22, 23, 30, 35, 36, 53, 58, 90,
  93, all `complete`; no description names `def:integer-units-rep`). The task protocol keeps edits
  local to a task's own declarations. So it needs one infrastructure task that owns
  `content.tex` for the repair and re-runs the whole-blueprint walk as its acceptance check.
  How the misses got through: before lcft-94 no review walked proof terms. The lcft-90 revision
  added a call to `exists_openNormalSubgroup_coe_eq` and judged the step by its mathematics
  (Krull), not by the lemma's anchor (`thm:brauer-split`).
- **Status.** **Retired by lcft-u20** (`e822d01`; reviewer-confirmed at its review). Filed in
  this ledger at the lcft-96 re-review, and as task lcft-u20 by lcft-u0. What landed:
  - the three re-anchorings, each with its `-- blueprint:` comment line:
    (a) `LocalField.finite_integer_quotient_maximalIdeal`, `def:frobenius → thm:isUnramified-iff`
    (a new comment line, `Unramified/Basic.lean` L96);
    (b) `SeparableClosure.exists_units_fixedField_eq`, `thm:layer-coeff-iso → def:units-rep`
    (`Foundations/Layers.lean` L104);
    (c) `SeparableClosure.exists_openNormalSubgroup_coe_eq` and `SeparableClosure.fixedField_inf`,
    `thm:brauer-split → thm:open-subgroup-fixed-field` (`InvariantMap/Basic.lean` L805 and L815;
    the blueprint half of the *one home* follow-up, which also retired the
    `thm:local-reciprocity-ker` row of the table);
  - the other 11 rows of the table above, placed by the statement/proof rule;
  - five more edges that only the deep walk sees (Part II, *The committed walk*):
    `thm:exists-tateTrivial-units-subgroup → thm:additive-trivial` (proof),
    `def:units-rep → def:galois-units-rep`, `def:tate-nakayama-duality → def:brauer-group`,
    `thm:gal-max-unramified → def:galois-group` and `thm:h2-int-hom → def:cyclic-target`
    (statement);
  - the walk itself, `scripts/blueprint_uses_walk.py`.

  Default walk, `c8e4ca8 → e822d01`: same-node 582 → 576, direct 717 → 738, reachable-only
  508 → 518, unreachable 55 → 30 (all in the six artifact pairs), unanchored 69 → 69; pairs
  23 → 6, none real. Deep walk: 30 → 8 pairs, none real (the six, and two into `def:units-rep`
  carried by `unitsRep._proof_1 : IsScalarTower K K K`). Textual graph: 350 → 366 edges, acyclic;
  `\leanok` 209, 147 labels and 432 `\lean{}` names unchanged.
- **Left open, not requested.**
  - *A better home for (b).* `thm:units-invariants` is the reflexive latest common ancestor of the
    helper's two user nodes, and its statement is what the helper proves (Part II, *Where a moved
    helper goes*). The lcft-u20 worker saw it and kept to the task's two names, which was right
    for the task as filed. Measured on `e822d01` (`--from-dump`, the `\lean{}` entry moved from
    `def:units-rep` to `thm:units-invariants`): both walks pass, default 577/737/518/30/69 with
    the six artifact pairs, deep 0 real. The change is that one `\lean{}` entry plus
    `-- blueprint: thm:units-invariants` at `Foundations/Layers.lean` L104. Fold it into the next
    task that edits `content.tex` and `Layers.lean` together: lcft-u34 does both and depends on
    lcft-u20.
  - *Gate wiring* of `python3 scripts/blueprint_uses_walk.py --deep` after the build step (the
    worker's proposal, about 5 s; operator decision). Caveat (the worker's): the artifact rule
    relies on Lean's auxiliary names (`_proof_i`, `_simp_i`, `match_i`). A new shape would show
    as a real pair with its carrier printed, for triage by hand.
  - *The 16 `-- blueprint:` comments on helpers that no `\lean{}` list holds* (5 in
    `InvariantMap/Unramified.lean`, 11 in `Unramified/Basic.lean`): input for lcft-u30 §3.
  - *The artifact pairs* owe no edge.
