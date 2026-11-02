# Upstream readiness: audit against Mathlib conventions

This file is the Track C audit of the upstream-prep phase (task `lcft-u30-mathlib-audit`). The
project's goal is code that could be PR'd into Mathlib by moving files (README, `TechDebt.md`
Part I §2.2). This audit measures how far the tree is from that and writes the plan. It changes no
Lean, blueprint or dashboard file.

Every proposal carries a class:

- **L** — low risk: no headline or chapter-8 declaration, few call sites, no statement change. Each
  L item has an owning fix task (`lcft-u31` … `lcft-u39`).
- **R** — reviewer decision: a headline or public-API name (every name in a chapter-8 `\lean{}`
  list, and `localReciprocityMap`, `formationModule`, `isClassFormation`, `inv`, `invUnramified`,
  `layerInv`, `brauerAddEquiv`, `tateNakayamaDuality`, `normResidueMulEquiv`,
  `universalNormSubgroup`), any statement change (including universe generalisation and dropping
  an unused hypothesis), and any module move. No task is filed.
- **O** — operator decision: authorship, repository-layout policy, and anything that acts on
  another repository (CFT_clean). No task is filed.

Nothing downstream depends on this repository, so **no rename needs a deprecated alias**: a rename
updates every call site, `\lean{}` entry, `-- blueprint:` comment and annotation key in one commit.

**Headline numbers** (all at `main@c0ffefc`, merged into this branch by revision 1, §1): 448
declarations in 21 content modules; 330 depend on Mathlib only, 49 on CFT_clean's profinite/Tate
stack with statements not about local fields, 69 are local-CFT-specific (§2.1); 6 modules have a
CFT_clean-free import closure. `#lint`: 0 errors (lcft-u31 removed the 3 `unusedArguments`
errors of `cd61bea`). 38 `_root_`-prefixed and 13 root-level declarations; 1 `@[simp]`
attribute; 65 `omit … in` (35 in one file). Every file has the same copyright and `Authors:`
line, `Local Class Field Theory contributors` (O). Proposals: §9.

## 1. Method

- **Commit audited.** `main` at `c0ffefc`, merged into this branch by revision 1 (merge commits
  `bf87991` for `main@ef5afae`, `d5249b4` for `main@a33fbcf`, `ff561fb` for `main@4a3f242`,
  `83a3714` for `main@02d66dd`, `05680ca` for `main@44e1951` and `6266c40` for `main@c0ffefc`;
  the branch's Lean, blueprint and dashboard files are `c0ffefc`'s). The first version measured
  `cd61bea`, the parent of `e60061a`, which added this file. That audit started at `3be5401`
  (`c37a384` plus task files and ledger commits; the diff of `*.lean` and `blueprint/` between
  them is empty, so lcft-u0's measurements are comparable), and lcft-u11 then merged. Between
  `cd61bea` and `c0ffefc` fifteen tasks landed: lcft-u13, lcft-u14, lcft-u20, lcft-u31,
  lcft-u43, lcft-u10, lcft-u32, lcft-u12, lcft-u33, lcft-u40, lcft-u42, lcft-u17, lcft-u41,
  lcft-u16 and lcft-u15. Every probe below was re-run on the merged tree at each merge, and every
  number and line in this file is at `c0ffefc` unless it says otherwise. Toolchain
  `leanprover/lean4:v4.35.0`, Mathlib `b5d0cc06`, CFT_clean checkout `/tmp/reshape-proof` at
  `fe0e77a1b`.
- **Changes since `cd61bea`** (measured; everything not listed here re-measured the same):
  - 434 → 448 declarations, all 14 new ones (a): lcft-u13's
    `Subrepresentation.subquotient_apply_mk` (`@[simp]`, a `rfl` lemma), lcft-u32's instance
    `LocalField.isAdicComplete_maximalIdeal`, lcft-u12's five `rfl` lemmas in
    `GroupCohomology.Galois` (four `Rep.FiniteCyclicGroup.*_apply` and
    `Rep.ofMulDistribMulAction_ρ_apply_toAdditive_symm`, the 13th root-level declaration),
    lcft-u16's `rfl` lemma `LocalField.coe_smul_integer` (§4.4, §6), and lcft-u15's six in
    `UnitsCohomology.Basic`: `LocalField.coe_toMul_integerUnitsRep_ρ_apply`,
    `coe_toMul_integerUnitsRep_norm` and `IsUnramified.unitsFiltrationGradedSuccHom_apply`, and
    three `_root_` helpers, the `def` `Rep.ofAlgebraAutAddEquiv`,
    `Rep.ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm` and
    `Subrepresentation.coe_toRepresentation_apply` (§2.3, §5.3). Auto-declarations 490 → 488
    (lcft-u12) → 490 (lcft-u15), so the axiom sweep covers 938.
  - One class change: `groupCohomology.map_id_zsmul_apply` (a) → (b). lcft-u14's proof goes
    through CFT_clean's `Additive` instance for `groupCohomology.functor` (§2.3, M13).
  - `#lint`: 3 → 0 errors. lcft-u31 dropped the unused `[Finite G]` / `[FiniteDimensional K L]`
    of `isZero_of_isComplete_filtration`, `invOfRangeEq`, `coe_invOfRangeEq_apply` and
    `unramifiedCompositum` (§8).
  - `@[simp]` 0 → 1, instances 17 → 18, `-- blueprint:` lines 370 → 380, `\lean{}` names
    433 → 435 (368 → 370 project), universe-polymorphic declarations 66 → 76, `variable` lines
    73 → 74. lcft-u20 re-anchored 4 `\lean{}` names without changing the counts.
  - lcft-u33 deleted 21 redundant `IsScalarTower K F_U F_V` lines from two statements
    (`SeparableClosure.quotientCohH2UnitsIso_inflationMap`,
    `LocalField.exists_galoisUnitsMap_fixedField_inf_eq`) and six proofs; lcft-u17 rewrote one
    step of `exists_isSplittingField_finrank_eq` (3 lines longer); lcft-u16 rewrote a step each of
    `IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete` and `LocalField.frobenius_restrict`.
    P1 then reads the same constants, kinds and classes for every declaration; only lines moved.
    lcft-u15 rewrote the proofs of `IsUnramified.unitsFiltrationGradedSuccIso` (through its new
    helpers) and `IsUnramified.norm_units_surjective` (now also through `coe_smul_integer` and
    CFT_clean's `TateCohomology.tateCohomologyResTopIso`): P1 reads new constants for these two,
    and the same kinds and classes for every declaration.
  - Part IV: lcft-u40, lcft-u41 and lcft-u42 rewrote M1–M9 and wrote M13–M17. The
    cross-references of §2.3 and the move list of §2.5 follow the entries at `c0ffefc` (the
    numbered ones unchanged since `02d66dd`): an entry now covers 43 (a) declarations (44
    before), and the move list has 51 targets (44 before; the entries' files for M3, M6, M7, M11
    and M16). M4 now covers `map_bijective_of_bijective`; M6 keeps
    `isUnit_natCast_mul_pow_sub_one` here, and M10 keeps `ker_le_range_powMonoidHom` (M10 has
    said so since lcft-u43, as has M11 its two targets in existing files; the first revision
    missed both). The lcft-u15 review added two unnumbered candidates for three of lcft-u15's
    helpers; the move list follows their files, as it does the lcft-u12 review's (§2.3, §2.5).
  - Soft sites 18 → 6 and annotation keys 13 → 5 (lcft-u10, lcft-u13, lcft-u14, lcft-u12,
    lcft-u17, lcft-u16, lcft-u15). lcft-u16 kept `frobenius_restrict`'s site, re-classified
    idiomatic.
  - Lines moved in 13 files: `Foundations/Basic`, `Foundations/Layers`,
    `GroupCohomology/Filtration`, `GroupCohomology/Galois`, `InvariantMap/Basic`,
    `InvariantMap/Order`, `InvariantMap/Unramified`, `UnitsCohomology/Basic`, `Unramified/Basic`,
    `Unramified/MaximalUnramified`, `Existence/ArtinSchreierCounting`, `Existence/Kummer` and
    `Reciprocity`.
  - Rows P1 (lcft-u31), P2 (lcft-u32) and P3 (lcft-u33) of §9 are done.
- **Build.** `lake build` on the merged tree: `Build completed successfully (5168 jobs)`. The six
  merges rebuilt 17 modules (the 10 that changed between `cd61bea` and `ef5afae`, two of them
  without moving a line, and 7 dependents), then 12 (`GroupCohomology.Galois` and its 11
  dependents), then 5 and the root module (the three files lcft-u33 edited, and `Compatibility`
  and `FormationModule`, downstream of `InvariantMap.Basic`'s two statements), then 1
  (`Unramified.MaximalUnramified`), then 12 and the root module (`Unramified.Basic` and its 11
  dependents), then 10 and the root module (`UnitsCohomology.Basic` and its 9 dependents). This
  task changes no Lean.
- **How probes were run.** Every probe is a plain scratch file under `/tmp/u30/` (no `module`
  header, so that theorem bodies are visible, TechDebt Part II *Auditing a node's `\uses{}`*),
  `import LocalClassFieldTheory` and `import Batteries.Tactic.Lint`, compiled with `lean` directly
  under `LEAN_PATH=$(lake env printenv LEAN_PATH)` with `-DrelaxedAutoImplicit=false` and
  `-DmaxSynthPendingDepth=3` (the lakefile options; the lint runs also with
  `-Dweak.linter.mathlibStandardSet=true`). Calling `lean` instead of `lake env lean` avoids
  concurrent lake start-ups racing on `.git/config` in the shared `.lake/packages` (lcft-u0
  revision 1 notes). Nothing under `/tmp/u30/` is committed.
- **"Declaration".** A constant of a `LocalClassFieldTheory.*` module that is not
  `Lean.Environment.isAutoDecl` (Batteries; the notion `#lint` counts): **448**, of which 446 are
  written with a declaration keyword and 2 are the `local notation "G_K"` syntax definitions
  (`Foundations/Layers.lean` L44, `Reciprocity.lean` L101). `#lint` reports the same 448 "plus
  490 automatically generated ones"; the gate's axiom sweep covers 938 = 448 + 490.
- **Probes and scripts** (each section says which one it uses):
  - **P1, dependency split** (`deps.lean`, 61 s): for every declaration, the project and CFT_clean
    constants of its type and of its value, from `env.checked` with
    `value? (allowOpaque := true)`, recursing into project auto-declarations (`_proof_i`,
    `match_i`, `eq_i`), under `withoutExporting`; also kind, result sort, line, and whether the
    type mentions `IsNonarchimedeanLocalField`. A Python pass (`analyze.py`) closes the CFT_clean
    dependency transitively through project constants (§2.1).
  - **P2, universes and clashes** (`probe2.lean`, 54 s): universe parameters and `Type`-binders of
    every declaration; every proper suffix of a declaration name that is also a constant outside
    the project.
  - **P3, dot notation** (`probe3.lean`, 54 s): explicit binders whose type is a project predicate
    (`IsUnramified`, `ContainsNormSubgroup`, `KillsLayerNorms`, `NormalBasisLatticeBound`).
  - **P4, cohomology in statements** (`probe4.lean`, 56 s): whether a statement mentions
    `groupCohomology`, a `groupCohomology.*` or a CFT_clean constant (§7.4).
  - **P5, name resolution** (`clash.lean`, `clash2.lean`; revision 1 adds `r1/clash3.lean`,
    `r1/clash4.lean`, `r1/clash5.lean`, `r1/protected.lean`; 3 s each): the short names
    `frobenius` and `inv_inf` used inside `namespace LocalField` and under `open LocalField` (at
    the root), each by application with an expected type, `exact`, `rw`, `simp only`, `simp`, `@`
    and `#check`; the same uses without `open` as controls; and a scratch namespace whose
    same-named def and theorem are `protected` (§4.1).
  - **Linters** (`lint.lean`, `lint2.lean`, 6 s each): `#lint in LocalClassFieldTheory` and
    `#lint docBlameThm explicitVarsOfIff in LocalClassFieldTheory` (§8).
  - **Text scans** (Python, `structure.py`, `sigs.py`, `blueprint.py`, `callsites.py`, `gen_s2.py`,
    `gen_md.py`): `namespace`/`section`/`end` nesting, `open`, `variable`, `include`, `omit`,
    `_root_` and root-level declarations, declaration headers, `content.tex` nodes (135 nodes,
    435 `\lean{}` names, 370 of them project declarations), call sites, the per-module lists of
    §2.3 and the move list of §2.5; plus `grep` for headers, docstring sections, project-specific
    text, `@[simp]`, line lengths and the text-based style checks (§3, §6). Revision 1 adds
    `r1/labels.py` (blueprint labels by pattern in every comment and docstring, §3.5), a
    name-word scan of the Mathlib, CFT_clean and project sources (the `inf` counts of §4.1;
    `run9/infwords.py`: a declaration header is a line that starts, after optional `@[…]`
    attributes and the modifiers `private`, `protected`, `noncomputable`, `nonrec`, `partial`,
    `unsafe`, `scoped`, with one of `theorem`, `lemma`, `def`, `abbrev`, `instance`, `structure`,
    `class`, `inductive`, `alias`, `opaque`, `irreducible_def` and then the name; a hit is a name
    with the word `inf` once split at `.` and `_`), `r1/anchors.py` (`-- blueprint:`
    coverage, §3.5, and declaration lengths, §7.3), `r1/univ.py` (the universe counts of §7.4,
    the first version's method, reproduced on `cd61bea`) and the revised generators
    `r1/gen_s2.py`, `r1/gen_md.py` (§2.3, §2.5). After the fifth merge: `run8/namecheck.py`
    re-runs §4.1's mechanical name check from P1's statement constants (the same 12 on
    `02d66dd`, `44e1951` and `c0ffefc`), and `r2/coesmul.lean` (a P5-style scratch, 3 s)
    `#check`s the names of §4.4's `coe_smul_integer` item. After the sixth, `r1/gen_s2.py` also
    sends the three helpers of the lcft-u15 review's candidates to those candidates' files (§2.5).
  - **Gate.** `bash scripts/local-cft-gate.sh` on the unchanged tree (`LOCAL-CFT GATE PASS`), on
    the commit that adds this file, and on revision 1's final commit (task notes).
- **Mathlib and CFT_clean paths** cited below were checked to exist at the pins, unless marked
  *(new file)*.

## 2. Module layout map

### 2.1 How the split was measured

P1 gives, for every declaration `d`, the CFT_clean constants it uses directly and the project
constants it uses. Write `cft(d)` for the CFT_clean constants reached from `d` through project
constants (transitive closure). Then:

- **(a) Mathlib only:** `cft(d)` is empty. An upstream candidate for Mathlib. Its project
  dependencies are themselves (a), so the (a) declarations form a dependency-closed set.
- **(b) CFT_clean stack:** `cft(d)` is non-empty and the statement of `d` does not mention
  `IsNonarchimedeanLocalField`. General profinite/Tate-cohomology or Galois-cohomology facts: they
  can land only with (or in) CFT_clean.
- **(c) local-CFT-specific:** `cft(d)` is non-empty and the statement mentions
  `IsNonarchimedeanLocalField`.

Totals: **(a) 330, (b) 49, (c) 69** (448). Of the (a) declarations, 186 mention
`IsNonarchimedeanLocalField` in their statement and 144 do not (valued fields, general algebra,
group cohomology). 47 of the (b) and 58 of the (c) declarations use a CFT_clean constant
directly; the other 13 only through project constants. 27 (b)/(c) declarations have a statement
that mentions no CFT_clean constant, directly or through a project constant (§2.4).

**Import closures.** Six modules import no CFT_clean module, even transitively:
`Foundations.Basic`, `Foundations.GaloisUnitsMap`, `GroupCohomology.Filtration`,
`Unramified.Basic`, `Unramified.MaximalUnramified`, `Existence.NormSubgroup` (129 declarations,
all (a)). The other 201 (a) declarations sit in modules that do. The CFT_clean import enters
through `Foundations.Layers` (`ClassFormations`), `GroupCohomology.Galois` (`Triviality`),
`GroupCohomology.OrderBound` (`TateCohomology`), `InvariantMap.Order` (`HerbrandG`),
`Existence.ArtinSchreier` (`ContCohomology.Abelianization`) and `Reciprocity`
(`FiniteReciprocity`). Measured cross-module dependencies of the (a) declarations (P1): those of
`UnitsCohomology.Basic` use only `Foundations.Basic`, `GroupCohomology.Filtration` and
`Unramified.Basic`; those of `Existence.Kummer` and `Existence.ArtinSchreierCounting` use only (a)
declarations of `Foundations.Basic`, `UnitsCohomology.Basic` and `Existence.Kummer`. So
`UnitsCohomology.Basic`'s only CFT_clean edge is its import of `GroupCohomology.Galois`, used by
its 7 (b)/(c) declarations; splitting those off makes `UnitsCohomology.Basic`, `Existence.Kummer`
and `Existence.ArtinSchreierCounting` (82 declarations) CFT_clean-free.

### 2.2 Per-module summary

| module | decls | (a) | (b) | (c) | CFT-free imports | main destination |
|---|---:|---:|---:|---:|:-:|---|
| `Foundations.Basic` | 36 | 36 | 0 | 0 | yes | `Mathlib/NumberTheory/LocalField/` |
| `Foundations.GaloisUnitsMap` | 3 | 3 | 0 | 0 | yes | `Mathlib/RepresentationTheory/…/GroupCohomology/` |
| `Foundations.Layers` | 25 | 11 | 14 | 0 | no | CFT_clean `NumberTheory/ClassFieldTheory/` |
| `Unramified.Basic` | 37 | 37 | 0 | 0 | yes | `Mathlib/NumberTheory/LocalField/` |
| `Unramified.MaximalUnramified` | 37 | 37 | 0 | 0 | yes | `Mathlib/NumberTheory/LocalField/` |
| `GroupCohomology.Filtration` | 8 | 8 | 0 | 0 | yes | `Mathlib/RepresentationTheory/…/GroupCohomology/` |
| `GroupCohomology.Galois` | 12 | 10 | 2 | 0 | no | `Mathlib/RepresentationTheory/…/GroupCohomology/` |
| `GroupCohomology.OrderBound` | 5 | 2 | 3 | 0 | no | CFT_clean `RepresentationTheory/…/TateCohomology/` |
| `UnitsCohomology.Basic` | 57 | 50 | 3 | 4 | no | `Mathlib/NumberTheory/LocalField/` |
| `InvariantMap.Unramified` | 13 | 5 | 4 | 4 | no | local CFT |
| `InvariantMap.Order` | 50 | 40 | 3 | 7 | no | `Mathlib/NumberTheory/LocalField/` + local CFT |
| `InvariantMap.Basic` | 43 | 22 | 4 | 17 | no | local CFT |
| `Hilbert90` | 1 | 0 | 1 | 0 | no | CFT_clean `NumberTheory/ClassFieldTheory/` |
| `Compatibility` | 7 | 0 | 0 | 7 | no | local CFT |
| `FormationModule` | 2 | 0 | 0 | 2 | no | local CFT |
| `Existence.NormSubgroup` | 8 | 8 | 0 | 0 | yes | `Mathlib/NumberTheory/LocalField/` |
| `Existence.Kummer` | 5 | 5 | 0 | 0 | no | `Mathlib/NumberTheory/LocalField/` + `…/KummerExtension.lean` |
| `Existence.ArtinSchreier` | 24 | 22 | 2 | 0 | no | `Mathlib/FieldTheory/ArtinSchreier.lean` *(new file)* |
| `Existence.ArtinSchreierCounting` | 27 | 27 | 0 | 0 | no | `Mathlib/NumberTheory/LocalField/` |
| `Existence.ArtinSchreierSymbol` | 11 | 1 | 8 | 2 | no | local CFT |
| `Reciprocity` | 37 | 6 | 5 | 26 | no | local CFT |
| **total** | **448** | **330** | **49** | **69** | 6 | |

"Local CFT" means `NumberTheory/ClassFieldTheory/Local/` (§2.5): the eventual home of the local
class formation, beside CFT_clean's `NumberTheory/ClassFieldTheory/{ClassFormations,
FiniteReciprocity}`.

### 2.3 Per-module declaration lists

Each module lists its declarations by class, in source order. For (a), the Part IV entry that
proposes the declaration, or retires it in favour of a Mathlib declaration, is named. The entries
are those at `c0ffefc` (as at `02d66dd`), where M1–M17 are all written: lcft-u40 wrote M16 and
M17 and rewrote M1–M3 and M8, lcft-u41 wrote M13–M15 and rewrote M4, and lcft-u42 rewrote M5–M7
and M9 (M10–M12 are lcft-u43's). M1, M13 and M14 retire no declaration of this repository.
- M13 upstreams the `Additive` instance for `groupCohomology.functor`, which CFT_clean has as
  `TateCohomology.groupCohomologyFunctor_additive`. lcft-u14 used that instance to retire
  `map_id_zsmul_apply`'s `change`, which made the lemma (b) until M13 lands.
- M17 moves Mathlib's `IsAdicComplete 𝓂[K] 𝒪[K]` instance out of its uniform-space section, so
  that it needs no uniform structure; then lcft-u32's instance
  `LocalField.isAdicComplete_maximalIdeal` goes.
- Two (a) declarations that an entry names but keeps here are *No entry yet*:
  `IsLocalRing.isUnit_natCast_mul_pow_sub_one` (M6: "too specific"; it stays for
  `LocalField.nodup_roots_X_pow_sub_X`) and `IsGalois.ker_le_range_powMonoidHom` (M10: its form
  is specific to reciprocity, not a Mathlib statement).

"*No entry yet*" marks the 287 (a) declarations that no numbered entry proposes or retires: the
input for lcft-u44, which numbers new candidates from M18 (the two above excepted, as their entries
decided). Eight of them are already written up as unnumbered Part IV candidates: the lcft-u12
review's five `_apply` lemmas (`GroupCohomology.Galois`), and three lcft-u15 helpers in the
lcft-u15 review's two candidates (`UnitsCohomology.Basic`). After the class lists, *Simplified*
names the (a) declarations that an entry does not propose but whose proof or statement its
*Retires here* bullet shortens (a block, a `have`, a hypothesis or an argument dropped). Paths in
*Destination* are relative to `Mathlib/` (or `CFT/` for `[CFT_clean]`, or `LocalClassFieldTheory/`
for `[local CFT]`); the counts are the move list of §2.5.

#### `Foundations.Basic`: 36 declarations, (a) 36 · (b) 0 · (c) 0, CFT-free imports

Destination: `NumberTheory/LocalField/Extension` (new file) [Mathlib] 21;
`NumberTheory/LocalField/Basic` [Mathlib] 11; `RingTheory/Valuation/Extension` [Mathlib] 2;
`Analysis/Normed/Unbundled/SpectralNorm` [Mathlib] 1; `RingTheory/Valuation/Integral` [Mathlib] 1.

- (a) Mathlib only (36). M2: `spectralNorm_pow_finrank`. M3: `ValuativeRel.vle_one_of_eval_eq_zero`.
  M17 (retires it): `LocalField.isAdicComplete_maximalIdeal`. *No entry yet*:
  `ValuativeExtension.hasExtension_valuation`, `LocalField.dvrAddVal_ne_top` (private),
  `LocalField.exists_div_eq` (private), `LocalField.addVal_sub_addVal_eq`,
  `LocalField.addValFun`, `LocalField.addValFun_div`, `LocalField.addVal`, `LocalField.addVal_div`,
  `LocalField.addVal_integer`, `LocalField.addVal_surjective`, `LocalField.ker_addVal`,
  `LocalField.exists_spectralNorm_of_finite`, `LocalField.valuativeRelOfFinite`,
  `LocalField.vle_valuativeRelOfFinite_iff`, `LocalField.valuativeExtension_valuativeRelOfFinite`,
  `LocalField.valuativeRel_eq_valuativeRelOfFinite`,
  `LocalField.isNonarchimedeanLocalField_of_finite`, `LocalField.algEquiv_vle_iff`,
  `LocalField.ramificationIdx`, `LocalField.inertiaDeg`, `LocalField.IsUnramified`,
  `LocalField.exists_mul_repr_mem_integer`, `LocalField.moduleFinite_integer`,
  `LocalField.ramificationIdx_mul_inertiaDeg`, `LocalField.ramificationIdx_eq_addVal`,
  `LocalField.addVal_algebraMap_integer`, `LocalField.addVal_algebraMap`,
  `LocalField.map_maximalIdeal_eq_pow`, `LocalField.isUnramified_iff_ramificationIdx_eq_one`,
  `LocalField.isUnramified_iff_inertiaDeg_eq_finrank`, `ValuativeExtension.isScalarTower_integer`,
  `LocalField.ramificationIdx_tower`, `LocalField.inertiaDeg_tower`.
  Simplified (not retired) by a numbered entry: `LocalField.exists_spectralNorm_of_finite` (M1),
  `LocalField.isNonarchimedeanLocalField_of_finite` (M1), `LocalField.exists_mul_repr_mem_integer`
  (M1).

#### `Foundations.GaloisUnitsMap`: 3 declarations, (a) 3 · (b) 0 · (c) 0, CFT-free imports

Destination: `RepresentationTheory/Homological/GroupCohomology/Galois` (new file) [Mathlib] 3.

- (a) Mathlib only (3). *No entry yet*: `groupCohomology.galoisRestrictHom`,
  `groupCohomology.galoisUnitsMap`, `groupCohomology.galoisUnitsMap_comp`.

#### `Foundations.Layers`: 25 declarations, (a) 11 · (b) 14 · (c) 0

Destination: `NumberTheory/ClassFieldTheory/GaloisLayers` (new file) [CFT_clean] 14;
`FieldTheory/Galois/Infinite` [Mathlib] 7; `RepresentationTheory/Homological/GroupCohomology/Galois`
(new file) [Mathlib] 2; `RepresentationTheory/Homological/GroupCohomology/Functoriality` [Mathlib]
1; `Algebra/Category/ModuleCat/Basic` [Mathlib] 1.

- (a) Mathlib only (11). M4: `groupCohomology.isIso_map_of_mulEquiv`. *No entry yet*: `G_K` (`local
  notation`), `SeparableClosure.unitsRep`, `SeparableClosure.exists_units_fixedField_eq`,
  `SeparableClosure.finiteDimensional_fixedField`, `SeparableClosure.fixedFieldAlgebra`,
  `SeparableClosure.isGalois_fixedField_of_normal`, `SeparableClosure.layerMulEquiv`,
  `SeparableClosure.isGalois_fixedField`, `SeparableClosure.layerMulEquiv_mk_apply`,
  `ModuleCat.hom_apply_eq_of_inv_comp_eq`.
- (b) CFT_clean stack (14): `SeparableClosure.isDiscrete_unitsRep`,
  `SeparableClosure.unitsRepInvariantsEquiv`, `SeparableClosure.unitsRepInvariantsEquivFixedField`,
  `SeparableClosure.layerCoeffUnitsHom`, `SeparableClosure.layerIndex_eq_finrank`,
  `SeparableClosure.layerIndex_ne_zero`, `SeparableClosure.bijective_layerCoeffUnitsHom`,
  `SeparableClosure.layerCohH2UnitsIso`, `SeparableClosure.layerCohH1UnitsIso`,
  `SeparableClosure.quotientUnitsHom`, `SeparableClosure.bijective_quotientUnitsHom`,
  `SeparableClosure.quotientCohH2UnitsIso`, `SeparableClosure.layerCohH2UnitsIso_inf`,
  `SeparableClosure.layerCohH2UnitsIso_res`.

#### `Unramified.Basic`: 37 declarations, (a) 37 · (b) 0 · (c) 0, CFT-free imports

Destination: `NumberTheory/LocalField/Unramified` (new file) [Mathlib] 32; `RingTheory/Teichmuller`
[Mathlib] 2; `RingTheory/LocalRing/MaximalIdeal/Basic` [Mathlib] 1; `LinearAlgebra/SModEq/Pow`
[Mathlib] 1; `RingTheory/AdicCompletion/Basic` [Mathlib] 1.

- (a) Mathlib only (37). M6: `IsLocalRing.isUnit_add_of_mem_maximalIdeal`,
  `IsLocalRing.eq_of_pow_eq_self_of_sub_mem`, `IsLocalRing.pow_sub_pow_mem_pow_succ`,
  `Ideal.smodEq_pow_smul_top_iff`, `IsLocalRing.exists_pow_eq_self_sub_mem_of_isAdicComplete`.
  *No entry yet*: `LocalField.integerMulSemiringAction`, `LocalField.coe_smul_integer`,
  `LocalField.integer_smulCommClass`, `LocalField.isInvariant_integer`,
  `LocalField.mem_stabilizer_maximalIdeal`, `LocalField.galResidueHom`,
  `LocalField.finite_integer_quotient_maximalIdeal`, `LocalField.frobenius`,
  `LocalField.isArithFrobAt_frobenius`, `IsLocalRing.isUnit_natCast_mul_pow_sub_one` (M6 keeps it
  here), `LocalField.natCast_card_residueField_mem_maximalIdeal`,
  `LocalField.exists_pow_eq_self_sub_mem`, `LocalField.mem_integer_of_pow_eq_self`,
  `LocalField.nodup_roots_X_pow_sub_X`, `LocalField.natCard_residueField_eq_pow_inertiaDeg`,
  `LocalField.IsUnramified.isSplittingField`, `LocalField.isUnramified_of_isSplittingField`,
  `LocalField.IsUnramified.isGalois`, `LocalField.galResidueHom_surjective`,
  `LocalField.natCard_residueGal_eq_inertiaDeg`, `LocalField.IsUnramified.galResidueHom_bijective`,
  `LocalField.galResidueHom_apply_mk`, `LocalField.galResidueHom_apply_of_isArithFrobAt`,
  `LocalField.IsUnramified.eq_frobenius`, `LocalField.galResidueHom_frobenius`,
  `LocalField.IsUnramified.zpowers_frobenius`, `LocalField.IsUnramified.orderOf_frobenius`,
  `LocalField.IsUnramified.isCyclic`, `LocalField.IsUnramified.sup`,
  `LocalField.algebraMap_mem_integer_of_mem_integer`,
  `LocalField.mem_maximalIdeal_of_algebraMap_mem`, `LocalField.frobenius_restrict`.

#### `Unramified.MaximalUnramified`: 37 declarations, (a) 37 · (b) 0 · (c) 0, CFT-free imports

Destination: `NumberTheory/LocalField/MaximalUnramified` (new file) [Mathlib] 36;
`FieldTheory/Separable` [Mathlib] 1.

- (a) Mathlib only (37). M7: `Polynomial.separable_X_pow_sub_X_of_isUnit`. *No entry yet*:
  `LocalField.unramifiedOfDegree`, `LocalField.maximalUnramified`,
  `LocalField.separable_X_pow_card_pow_sub_X`, `LocalField.exists_isSplittingField_finrank_eq`,
  `LocalField.finiteDimensional_unramifiedOfDegree`,
  `LocalField.isSplittingField_unramifiedOfDegree`, `LocalField.finrank_unramifiedOfDegree`,
  `LocalField.isUnramified_unramifiedOfDegree`, `LocalField.eq_unramifiedOfDegree`,
  `LocalField.unramifiedOfDegree_le_iff`, `LocalField.unramifiedOfDegree_zero`,
  `LocalField.isGalois_unramifiedOfDegree`, `LocalField.isGalois_maximalUnramified`,
  `LocalField.directed_unramifiedOfDegree`, `LocalField.frobenius_apply_of_pow_eq_self`,
  `LocalField.frobeniusUnramifiedOfDegreeHom`,
  `LocalField.frobenius_unramifiedOfDegree_apply_of_mem_rootSet`,
  `LocalField.unramifiedOfDegree_algHom_ext`, `LocalField.coe_frobenius_unramifiedOfDegree_apply`,
  `LocalField.frobeniusUnramifiedOfDegreeHom_comp_inclusion`,
  `LocalField.frobeniusMaximalUnramifiedHom`, `LocalField.frobeniusMaximalUnramifiedHom_apply`,
  `LocalField.frobeniusMaximalUnramified`, `LocalField.frobeniusMaximalUnramified_apply`,
  `LocalField.zpow_frobeniusMaximalUnramified_apply`,
  `LocalField.exists_algEquiv_unramifiedOfDegree_restrict`,
  `LocalField.exists_zpow_frobeniusMaximalUnramified_eq`, `LocalField.exists_le_unramifiedOfDegree`,
  `LocalField.dense_zpowers_frobeniusMaximalUnramified`, `LocalField.zHatToGalMaximalUnramified`,
  `LocalField.zHatToGalMaximalUnramified_etaFn`, `LocalField.zHatToGalMaximalUnramified_surjective`,
  `LocalField.zHatToGalMaximalUnramified_injective`, `LocalField.galMaximalUnramifiedEquivZHat`,
  `LocalField.galMaximalUnramifiedEquivZHat_frobenius`,
  `LocalField.frobeniusMaximalUnramified_ne_one`.
  Simplified (not retired) by a numbered entry: `LocalField.separable_X_pow_card_pow_sub_X` (M7).

#### `GroupCohomology.Filtration`: 8 declarations, (a) 8 · (b) 0 · (c) 0, CFT-free imports

Destination: `RepresentationTheory/Homological/GroupCohomology/Filtration` (new file) [Mathlib] 5;
`RepresentationTheory/Subrepresentation` [Mathlib] 3.

- (a) Mathlib only (8). *No entry yet*: `Subrepresentation.subquotient`,
  `Subrepresentation.subquotient_apply_mk`, `Subrepresentation.subquotientRep`,
  `groupCohomology.d_comp_linearMap`,
  `groupCohomology.d_mem_of_forall_mem`, `groupCohomology.isZero_groupCohomology_succ_iff`,
  `groupCohomology.exists_sub_d_mem_of_isZero_subquotient`,
  `groupCohomology.isZero_of_isComplete_filtration`.

#### `GroupCohomology.Galois`: 12 declarations, (a) 10 · (b) 2 · (c) 0

Destination: `RepresentationTheory/Homological/FiniteCyclic` [Mathlib] 4;
`RepresentationTheory/Homological/GroupCohomology/Galois` (new file) [Mathlib] 4;
`RepresentationTheory/Homological/GroupCohomology/Triviality/Galois` (new file) [CFT_clean] 2;
`RepresentationTheory/Rep/Basic` [Mathlib] 1; `FieldTheory/Galois/NormalBasis` [Mathlib] 1.

- (a) Mathlib only (10). M15: `IsGalois.normalBasis_equivFun_smul`. *No entry yet* (the first five
  are the lcft-u12 review's unnumbered Part IV candidate, whose targets the move list follows):
  `Rep.FiniteCyclicGroup.normHomCompSub_f_apply`,
  `Rep.FiniteCyclicGroup.normHomCompSub_g_apply`, `Rep.FiniteCyclicGroup.subCompNormHom_f_apply`,
  `Rep.FiniteCyclicGroup.subCompNormHom_g_apply`,
  `Rep.ofMulDistribMulAction_ρ_apply_toAdditive_symm`, `IsGalois.mem_unitsInvariants_iff`,
  `IsGalois.unitsInvariantsLinearEquiv`, `IsGalois.unitsRepInvariantsIso`,
  `IsGalois.unitsRepInvariantsIso_inflation`.
- (b) CFT_clean stack (2): `FiniteField.tateTrivial_units`, `IsGalois.tateTrivial_ofAlgebraAut`.

#### `GroupCohomology.OrderBound`: 5 declarations, (a) 2 · (b) 3 · (c) 0

Destination: `RepresentationTheory/Homological/TateCohomology/Galois` (new file) [CFT_clean] 5.

- (a) Mathlib only (2). *No entry yet*: `groupCohomology.natCard_dvd_of_exact` (private),
  `groupCohomology.resSubgroupOfIso` (private).
- (b) CFT_clean stack (3): `groupCohomology.H2TrivialIntAddEquiv`,
  `groupCohomology.natCard_H2_dvd_of_isPGroup` (private),
  `groupCohomology.natCard_H2_dvd_of_cyclic_layers`.

#### `UnitsCohomology.Basic`: 57 declarations, (a) 50 · (b) 3 · (c) 4

Destination: `NumberTheory/LocalField/Units` (new file) [Mathlib] 43;
`NumberTheory/ClassFieldTheory/Local/UnitsCohomology` [local CFT] 4;
`RepresentationTheory/Homological/GroupCohomology/Triviality/Galois` (new file) [CFT_clean] 3;
`NumberTheory/LocalField/Basic` [Mathlib] 2; `RepresentationTheory/Subrepresentation` [Mathlib] 2;
`RepresentationTheory/Rep/Basic` [Mathlib] 2; `RingTheory/Ideal/Quotient/Basic` [Mathlib] 1.

- (a) Mathlib only (50). *No entry yet* (`Rep.ofAlgebraAutAddEquiv`,
  `Rep.ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm` and `Subrepresentation.coe_toRepresentation_apply`
  are the subjects of the lcft-u15 review's two unnumbered Part IV candidates, whose files the move
  list follows): `LocalField.integerUnitsRep`, `LocalField.coe_toMul_integerUnitsRep_ρ_apply`,
  `LocalField.coe_toMul_integerUnitsRep_norm`, `LocalField.smul_mem_maximalIdeal_pow`,
  `Ideal.Quotient.units_map_mk_eq_one_iff`, `LocalField.unitsFiltration`,
  `LocalField.dvrAddVal_smul`, `LocalField.addVal_algEquiv`, `LocalField.unitsShortComplex`,
  `LocalField.unitsShortComplex_shortExact`, `LocalField.uniformizerUnit`,
  `LocalField.addVal_uniformizerUnit`, `LocalField.IsUnramified.addVal_uniformizerUnit`,
  `LocalField.units_map_algEquiv_uniformizerUnit`, `LocalField.unitsSplitAux`,
  `LocalField.IsUnramified.unitsSplitAux_mem`, `LocalField.units_map_integer_subtype_injective`,
  `LocalField.IsUnramified.unitsRetraction`, `LocalField.IsUnramified.units_map_unitsRetraction`,
  `LocalField.unitsSplitAux_algEquiv`, `LocalField.IsUnramified.unitsRetraction_algEquiv`,
  `LocalField.addVal_units_map_integer_subtype`, `LocalField.IsUnramified.unitsAddEquivProd`,
  `LocalField.IsUnramified.unitsRepEquivProd`, `LocalField.IsUnramified.unitsRepIsoBiprod`,
  `LocalField.IsUnramified.unitsRepIsoBiprod_hom_snd`,
  `LocalField.IsUnramified.unitsRepIsoBiprod_hom_fst_apply`,
  `Subrepresentation.subquotientEquivOfSurjective`, `LocalField.mem_unitsFiltration_iff`,
  `LocalField.units_map_residue_surjective`, `LocalField.unitsFiltrationResidueHom`,
  `LocalField.IsUnramified.unitsFiltrationGradedZeroIso`, `LocalField.uniformizerInteger`,
  `LocalField.uniformizerInteger_ne_zero`, `LocalField.smul_uniformizerInteger`,
  `LocalField.IsUnramified.maximalIdeal_eq_span_uniformizerInteger`,
  `LocalField.IsUnramified.maximalIdeal_pow_eq_span`,
  `LocalField.IsUnramified.exists_sub_one_eq_uniformizerInteger_pow_mul`,
  `LocalField.IsUnramified.unitsFiltrationGradedSuccFun`,
  `LocalField.IsUnramified.unitsFiltrationGradedSuccFun_eq`,
  `LocalField.IsUnramified.unitsFiltrationGradedSuccHom`, `Rep.ofAlgebraAutAddEquiv`,
  `Rep.ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm`,
  `LocalField.IsUnramified.unitsFiltrationGradedSuccHom_apply`,
  `Subrepresentation.coe_toRepresentation_apply`,
  `LocalField.IsUnramified.unitsFiltrationGradedSuccIso`, `LocalField.unitsFiltration_zero`,
  `LocalField.unitsFiltration_antitone`, `LocalField.eq_zero_of_forall_mem_unitsFiltration`,
  `LocalField.exists_forall_sub_mem_unitsFiltration`.
- (b) CFT_clean stack (3): `groupCohomology.tateTrivial_of_isComplete_filtration`,
  `groupCohomology.TateTrivial.isZero_groupCohomology_res`,
  `groupCohomology.TateTrivial.of_iso_res`.
- (c) local CFT (4): `LocalField.IsUnramified.tateTrivial_integerUnits`,
  `LocalField.IsUnramified.norm_units_surjective`,
  `LocalField.IsUnramified.isIso_map_unitsShortComplex_g`,
  `LocalField.IsUnramified.groupCohomologyUnitsIso`.

#### `InvariantMap.Unramified`: 13 declarations, (a) 5 · (b) 4 · (c) 4

Destination: `NumberTheory/ClassFieldTheory/Local/InvariantMap/Unramified` [local CFT] 8;
`RepresentationTheory/Homological/GroupCohomology/LongExactSequence` [Mathlib] 2;
`RepresentationTheory/Homological/TateCohomology/Galois` (new file) [CFT_clean] 1;
`RepresentationTheory/Homological/GroupCohomology/Functoriality` [Mathlib] 1;
`NumberTheory/LocalField/Unramified` (new file) [Mathlib] 1.

- (a) Mathlib only (5). *No entry yet*: `LocalField.eq_of_apply_generator` (private),
  `LocalField.exists_apply_generator_eq` (private), `groupCohomology.cochainsMapShortComplexHom`,
  `groupCohomology.map_comp_δ`, `LocalField.addVal_units_map_algebraMap_of_isUnramified`.
- (b) CFT_clean stack (4): `LocalField.mem_cyclicTarget_of_nsmul_eq_zero` (private),
  `LocalField.nsmul_eq_zero_of_mem_cyclicTarget` (private),
  `groupCohomology.H2TrivialIntAddEquiv_map`, `groupCohomology.map_id_zsmul_apply` (through
  CFT_clean's `Additive` instance only; M13 makes it Mathlib-only again, so it keeps its Mathlib
  destination, §2.5).
- (c) local CFT (4): `LocalField.IsUnramified.apply_frobenius_mem_cyclicTarget`,
  `LocalField.invUnramified`, `LocalField.coe_invUnramified_apply`,
  `LocalField.invUnramified_galoisUnitsMap`.

#### `InvariantMap.Order`: 50 declarations, (a) 40 · (b) 3 · (c) 7

Destination: `NumberTheory/LocalField/NormalBasis` (new file) [Mathlib] 39;
`NumberTheory/ClassFieldTheory/Local/InvariantMap/Order` [local CFT] 7;
`RepresentationTheory/Homological/GroupCohomology/FiniteCyclic/HerbrandG` [CFT_clean] 3;
`GroupTheory/ArchimedeanDensely` [Mathlib] 1.

- (a) Mathlib only (40). M5: `exists_pow_mul_le_one`. *No entry yet*:
  `LocalField.valuation_algebraMap_le_iff`, `LocalField.algEquiv_vle_self`,
  `LocalField.valuation_algEquiv`, `LocalField.normalBasisLattice`,
  `LocalField.mem_normalBasisLattice_iff`, `LocalField.NormalBasisLatticeBound`,
  `LocalField.valuation_algebraMap_lt_one`, `LocalField.exists_normalBasisLatticeBound`,
  `LocalField.integer_pow_dvd_iff`, `LocalField.normalBasisLatticeCoord`,
  `LocalField.coe_normalBasisLatticeCoord`, `LocalField.normalBasisLatticeCoord_add`,
  `LocalField.normalBasisLatticeCoord_dvd_iff`, `LocalField.normalBasisLatticeCoord_algEquiv`,
  `LocalField.algEquiv_mem_normalBasisLattice`, `LocalField.normalBasisLattice_antitone`,
  `LocalField.symm_mem_normalBasisLattice`, `LocalField.exists_normalBasisLattice_limit`,
  `LocalField.NormalBasisLatticeBound.valuation_le`,
  `LocalField.NormalBasisLatticeBound.mem_of_valuation_le`,
  `LocalField.NormalBasisLatticeBound.mul_mem`,
  `LocalField.NormalBasisLatticeBound.mul_mem_of_valuation_le_one`,
  `LocalField.NormalBasisLatticeBound.valuation_lt_one`,
  `LocalField.NormalBasisLatticeBound.eq_zero`,
  `LocalField.exists_integerUnit_val_eq_of_valuation_eq_one`,
  `LocalField.exists_integerUnit_coe_eq_one_add`, `LocalField.normalBasisUnits`,
  `LocalField.mem_normalBasisUnits`, `LocalField.one_mem_normalBasisUnits`,
  `LocalField.NormalBasisLatticeBound.mul_sub_mem`,
  `LocalField.NormalBasisLatticeBound.mul_mem_normalBasisUnits`,
  `LocalField.integerUnit_mul_inv_val`,
  `LocalField.NormalBasisLatticeBound.inv_mem_normalBasisUnits`,
  `LocalField.algEquiv_mem_normalBasisUnits`,
  `LocalField.NormalBasisLatticeBound.exists_normalBasisUnits_limit`,
  `LocalField.normalBasisLatticeCoord_sub`, `LocalField.normalBasisLatticeCoord_congr`,
  `LocalField.mk_normalBasisLatticeCoord_eq_iff`,
  `LocalField.mk_normalBasisLatticeCoord_eq_zero_iff`.
- (b) CFT_clean stack (3): `groupCohomology.herbrandGDefined_of_finite`,
  `groupCohomology.herbrandGDefined_and_herbrandG_eq_one_of_tateTrivial`,
  `groupCohomology.herbrandGDefined_trivial_int_and_herbrandG_eq_card`.
- (c) local CFT (7): `LocalField.exists_tateTrivial_unitsSubgroup`,
  `LocalField.herbrandGDefined_and_herbrandG_eq_one_integerUnits`,
  `LocalField.herbrandG_integerUnits`, `LocalField.herbrandG_units`,
  `LocalField.natCard_H2_units_of_isCyclic`,
  `LocalField.natCard_H2_quotientToInvariants_units_of_isCyclic`, `LocalField.natCard_H2_units_dvd`.

#### `InvariantMap.Basic`: 43 declarations, (a) 22 · (b) 4 · (c) 17

Destination: `NumberTheory/ClassFieldTheory/Local/InvariantMap/Basic` [local CFT] 17;
`NumberTheory/LocalField/MaximalUnramified` (new file) [Mathlib] 12;
`RepresentationTheory/Homological/TateCohomology/Galois` (new file) [CFT_clean] 3;
`RepresentationTheory/Homological/GroupCohomology/Galois` (new file) [Mathlib] 2;
`RingTheory/Valuation/ValuativeRel/Basic` [Mathlib] 2; `FieldTheory/Galois/Infinite` [Mathlib] 2;
`RepresentationTheory/Homological/GroupCohomology/Functoriality` [Mathlib] 1;
`FieldTheory/IntermediateField/Adjoin/Defs` [Mathlib] 1; `FieldTheory/Galois/Basic` [Mathlib] 1;
`FieldTheory/IntermediateField/Algebraic` [Mathlib] 1; `NumberTheory/ClassFieldTheory/GaloisLayers`
(new file) [CFT_clean] 1.

- (a) Mathlib only (22). M16: `IntermediateField.sup_fieldRange_eq_top`,
  `IntermediateField.isGalois_sup_fieldRange`, `IntermediateField.finiteDimensional_sup_fieldRange`.
  M4: `groupCohomology.map_bijective_of_bijective`. M8: `ValuativeExtension.trans`,
  `ValuativeExtension.refl`. *No entry yet*: `groupCohomology.galoisRestrictHom_self_apply`,
  `groupCohomology.galoisRestrictHom_eq_one_iff`,
  `LocalField.isSplittingField_unramifiedOfDegree_of_isAlgClosed`,
  `LocalField.finrank_unramifiedOfDegree_of_isAlgClosed`,
  `LocalField.isGalois_unramifiedOfDegree_of_isAlgClosed`,
  `LocalField.isUnramified_unramifiedOfDegree_of_isAlgClosed`, `LocalField.unramifiedCompositum`,
  `LocalField.unramifiedCompositum.instAlgebra`,
  `LocalField.unramifiedCompositum.instAlgebraUnramifiedOfDegree`,
  `LocalField.unramifiedCompositum.isScalarTower`,
  `LocalField.unramifiedCompositum.isScalarTower_unramifiedOfDegree`,
  `LocalField.unramifiedCompositum.finiteDimensional`, `LocalField.unramifiedCompositum.isGalois`,
  `SeparableClosure.exists_openNormalSubgroup_coe_eq`, `SeparableClosure.fixedField_inf`,
  `LocalField.isUnramified_of_eq_unramifiedOfDegree`.
- (b) CFT_clean stack (4): `LocalField.injective_galoisUnitsMap_two_and_range_eq_ker` (private),
  `groupCohomology.injective_galoisUnitsMap_two`, `groupCohomology.range_galoisUnitsMap_two_eq_ker`,
  `SeparableClosure.quotientCohH2UnitsIso_inflationMap`.
- (c) local CFT (17): `LocalField.galoisUnitsMap_unramifiedOfDegree_eq_zero`,
  `LocalField.range_inf_unramifiedOfDegree_eq`, `LocalField.invOfRangeEq`,
  `LocalField.coe_invOfRangeEq_apply`, `LocalField.range_galoisUnitsMap_unramifiedCompositum`,
  `LocalField.inv`, `LocalField.invUnramified_eq_of_galoisUnitsMap_eq`,
  `LocalField.inv_eq_invUnramified_of_inf_eq`, `LocalField.inv_eq_invUnramified`,
  `LocalField.natCard_H2_units`, `LocalField.isAddCyclic_H2_units`,
  `LocalField.isClassModule_units`, `LocalField.fundamentalClass`,
  `LocalField.isFundamentalClass_fundamentalClass`,
  `LocalField.exists_galoisUnitsMap_fixedField_inf_eq`, `LocalField.exists_inflationMap_inf_eq`,
  `LocalField.brauer_split_unramified`.

#### `Hilbert90`: 1 declaration, (a) 0 · (b) 1 · (c) 0

Destination: `NumberTheory/ClassFieldTheory/GaloisLayers` (new file) [CFT_clean] 1.

- (b) CFT_clean stack (1): `SeparableClosure.isZero_layerCohH1_unitsRep`.

#### `Compatibility`: 7 declarations, (a) 0 · (b) 0 · (c) 7

Destination: `NumberTheory/ClassFieldTheory/Local/Compatibility` [local CFT] 7.

- (c) local CFT (7): `LocalField.inv_inf`, `LocalField.inv_res_of_inf_eq`, `LocalField.inv_res`,
  `LocalField.layerInv`, `LocalField.coe_layerInv_apply`, `LocalField.layerInv_inf`,
  `LocalField.layerInv_res`.

#### `FormationModule`: 2 declarations, (a) 0 · (b) 0 · (c) 2

Destination: `NumberTheory/ClassFieldTheory/Local/FormationModule` [local CFT] 2.

- (c) local CFT (2): `LocalField.formationModule`, `LocalField.isClassFormation`.

#### `Existence.NormSubgroup`: 8 declarations, (a) 8 · (b) 0 · (c) 0, CFT-free imports

Destination: `NumberTheory/LocalField/NormSubgroup` (new file) [Mathlib] 8.

- (a) Mathlib only (8). *No entry yet*: `LocalField.ContainsNormSubgroup`,
  `LocalField.ContainsNormSubgroup.mono`, `LocalField.ContainsNormSubgroup.top`,
  `LocalField.ContainsNormSubgroup.of_comap_norm`,
  `LocalField.ContainsNormSubgroup.exists_intermediateField`,
  `LocalField.exists_norm_one_add_mul_eq`, `LocalField.continuous_units_map_norm`,
  `LocalField.containsNormSubgroup_of_forall_index_prime`.

#### `Existence.Kummer`: 5 declarations, (a) 5 · (b) 0 · (c) 0

Destination: `NumberTheory/LocalField/Basic` [Mathlib] 2;
`NumberTheory/ClassFieldTheory/Local/Existence` [local CFT] 1; `FieldTheory/KummerExtension`
[Mathlib] 1; `RingTheory/AdicCompletion/Basic` [Mathlib] 1.

- (a) Mathlib only (5). M10: `exists_isGalois_forall_exists_pow_eq`. M9:
  `IsAdicComplete.exists_eq_add_mul_eval`. *No entry yet*: `IsGalois.ker_le_range_powMonoidHom`
  (M10 keeps it here, with its only user, §2.5), `LocalField.exists_forall_exists_pow_eq`,
  `LocalField.finiteIndex_range_powMonoidHom`.
  Simplified (not retired) by a numbered entry: `IsGalois.ker_le_range_powMonoidHom` (M10),
  `LocalField.exists_forall_exists_pow_eq` (M9).

#### `Existence.ArtinSchreier`: 24 declarations, (a) 22 · (b) 2 · (c) 0

Destination: `FieldTheory/ArtinSchreier` (new file) [Mathlib] 20;
`FieldTheory/ArtinSchreier/Abelianization` (new file) [CFT_clean] 2; `Data/ZMod/Basic` [Mathlib] 1;
`FieldTheory/Finite/Basic` [Mathlib] 1.

- (a) Mathlib only (22). M11: `map_zmodCastHom`, `CharP.exists_castHom_eq_sub_of_pow_sub_eq`,
  `Polynomial.separable_X_pow_sub_X_sub_C`, `Polynomial.monic_X_pow_sub_X_sub_C`,
  `Polynomial.natDegree_X_pow_sub_X_sub_C`, `Polynomial.splits_X_pow_sub_X_sub_C`,
  `Polynomial.irreducible_X_pow_sub_X_sub_C`,
  `IntermediateField.isSplittingField_adjoin_simple_of_pow_sub_eq`,
  `IntermediateField.isGalois_adjoin_simple_of_pow_sub_eq`,
  `IntermediateField.finiteDimensional_adjoin_simple_of_pow_sub_eq`,
  `IntermediateField.norm_adjoin_simple_gen_of_pow_sub_eq`, `SeparableClosure.exists_pow_sub_eq`,
  `SeparableClosure.artinSchreierRoot`, `SeparableClosure.artinSchreierRoot_pow_sub`,
  `SeparableClosure.exists_castHom_eq_apply_artinSchreierRoot_sub`,
  `SeparableClosure.artinSchreierChar`, `SeparableClosure.castHom_artinSchreierChar`,
  `SeparableClosure.artinSchreierChar_apply_eq_one_iff`, `SeparableClosure.artinSchreierChar_add`,
  `SeparableClosure.artinSchreierChar_eq_one_iff`,
  `SeparableClosure.fixingSubgroup_le_ker_artinSchreierChar`,
  `SeparableClosure.isOpen_ker_artinSchreierChar`.
- (b) CFT_clean stack (2): `SeparableClosure.artinSchreierCharAb`,
  `SeparableClosure.artinSchreierCharAb_mk`.

#### `Existence.ArtinSchreierCounting`: 27 declarations, (a) 27 · (b) 0 · (c) 0

Destination: `NumberTheory/LocalField/HigherUnitGroup` (new file) [Mathlib] 22;
`NumberTheory/LocalField/Basic` [Mathlib] 5.

- (a) Mathlib only (27). *No entry yet*: `LocalField.artinSchreierRange`,
  `LocalField.mem_artinSchreierRange`, `LocalField.valuation_uniformizerUnit_lt_one`,
  `LocalField.valuation_uniformizerUnit_pos`,
  `LocalField.valuation_lt_one_iff_le_valuation_uniformizerUnit`,
  `LocalField.valuation_eq_zpow_addVal`, `LocalField.one_add_ne_zero_of_valuation_lt_one`,
  `LocalField.higherUnitGroup`, `LocalField.mem_higherUnitGroup_iff`,
  `LocalField.higherUnitGroup_succ_le`, `LocalField.exists_higherUnitGroup_le`,
  `LocalField.poleSubgroup`, `LocalField.mem_poleSubgroup`,
  `LocalField.valuation_pow_mul_le_of_mem_poleSubgroup`, `LocalField.poleSubgroup_le_succ`,
  `LocalField.relIndex_poleSubgroup_succ_ne_zero`,
  `LocalField.exists_pow_sub_eq_of_valuation_lt_one`, `LocalField.charP_residueField`,
  `LocalField.exists_sub_pow_mem_maximalIdeal`,
  `LocalField.le_relIndex_artinSchreierRange_poleSubgroup_zero`,
  `LocalField.artinSchreierRange_inf_poleSubgroup_succ_le`,
  `LocalField.higherUnitGroup_sup_succ_le`, `LocalField.relIndex_higherUnitGroup_sup_le`,
  `LocalField.higherUnitGroup_sup_le_succ`, `LocalField.units_map_mem_higherUnitGroup_one_sup`,
  `LocalField.index_higherUnitGroup_one_sup_le`, `LocalField.index_higherUnitGroup_sup_le`.
  Simplified (not retired) by a numbered entry: `LocalField.exists_pow_sub_eq_of_valuation_lt_one`
  (M9).

#### `Existence.ArtinSchreierSymbol`: 11 declarations, (a) 1 · (b) 8 · (c) 2

Destination: `NumberTheory/ClassFieldTheory/Local/Existence` [local CFT] 10;
`GroupTheory/FiniteAbelian/Duality` [Mathlib] 1.

- (a) Mathlib only (1). M12: `CommGroup.card_monoidHom_multiplicative_zmod_le`.
- (b) CFT_clean stack (8): `LocalField.artinSchreierSymbol`, `LocalField.artinSchreierSymbol_apply`,
  `LocalField.KillsLayerNorms`, `LocalField.artinSchreierSymbol_add`,
  `LocalField.artinSchreierSymbol_eq_one_of_pow_sub_eq`,
  `LocalField.artinSchreierSymbol_eq_one_iff`,
  `LocalField.artinSchreierSymbol_apply_eq_one_of_mem_range_norm`,
  `LocalField.artinSchreierSymbol_apply_self`.
- (c) local CFT (2): `LocalField.artinSchreierSymbol_apply_eq_one_of_valuation_lt_one`,
  `LocalField.containsNormSubgroup_of_index_eq_charP_of_denseRange`.

#### `Reciprocity`: 37 declarations, (a) 6 · (b) 5 · (c) 26

Destination: `NumberTheory/ClassFieldTheory/Local/Reciprocity` [local CFT] 17;
`NumberTheory/ClassFieldTheory/Local/Existence` [local CFT] 9;
`RepresentationTheory/Homological/GroupCohomology/Galois` (new file) [Mathlib] 3;
`NumberTheory/LocalField/NormSubgroup` (new file) [Mathlib] 2;
`NumberTheory/ClassFieldTheory/GaloisLayers` (new file) [CFT_clean] 2;
`NumberTheory/ClassFieldTheory/FiniteReciprocity/Units` (new file) [CFT_clean] 2;
`RepresentationTheory/Homological/TateCohomology/Galois` (new file) [CFT_clean] 1;
`NumberTheory/LocalField/Basic` [Mathlib] 1.

- (a) Mathlib only (6). *No entry yet*: `LocalField.universalNormSubgroup`,
  `LocalField.mem_universalNormSubgroup_iff`, `G_K` (`local notation`),
  `groupCohomology.ofAlgebraAutOnUnits_norm_apply`, `Rep.intHomOfInvariant`,
  `LocalField.exists_subgroup_isOpen_finiteIndex_notMem`.
- (b) CFT_clean stack (5): `SeparableClosure.coe_layerNorm_quotientUnitsHom`,
  `SeparableClosure.mem_normImage_unitsRep_iff`,
  `ClassFieldTheory.finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff`,
  `TateCohomology.eq_of_hOneQModZIsoHom_apply_eq`,
  `ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv`.
- (c) local CFT (26): `LocalField.localReciprocityMap`, `LocalField.localReciprocityMap_apply`,
  `LocalField.denseRange_localReciprocityMap`, `LocalField.localReciprocityMap_eq_one_iff`,
  `LocalField.normResidueMulEquiv`, `LocalField.normResidueMulEquiv_unramified`,
  `LocalField.brauerLayerInv`, `LocalField.brauerLayerInv_apply`,
  `LocalField.brauerLayerInv_inflationMap`, `LocalField.brauerInvCocone`, `LocalField.brauerInv`,
  `LocalField.brauerInv_apply_layer`, `LocalField.brauerInv_injective`,
  `LocalField.brauerInv_surjective`, `LocalField.brauerAddEquiv`,
  `LocalField.brauerAddEquiv_apply_layer`, `LocalField.tateNakayamaDuality`,
  `LocalField.containsNormSubgroup_range_powMonoidHom_of_hasEnoughRootsOfUnity`,
  `LocalField.containsNormSubgroup_range_powMonoidHom`,
  `LocalField.abelianizedProj_localReciprocityMap_eq_one_iff`,
  `LocalField.containsNormSubgroup_of_index_eq_charP`,
  `LocalField.containsNormSubgroup_of_index_prime`, `LocalField.exists_range_units_map_norm_le`,
  `LocalField.exists_range_units_map_norm_le_of_charZero`,
  `LocalField.universalNormSubgroup_eq_bot`, `LocalField.localReciprocityMap_injective`.

### 2.4 (b)/(c) declarations whose statement is Mathlib-only

These 27 statements mention no CFT_clean constant, directly or through a project constant (P1);
only their proofs need CFT_clean. They could be stated upstream before CFT_clean lands, but not
proved by the current route.

- (b) 6, all in group cohomology: `groupCohomology.natCard_H2_dvd_of_cyclic_layers` (and its private
  `natCard_H2_dvd_of_isPGroup`), `groupCohomology.injective_galoisUnitsMap_two`,
  `groupCohomology.range_galoisUnitsMap_two_eq_ker` (and the private
  `LocalField.injective_galoisUnitsMap_two_and_range_eq_ker`): degree-2 inflation–restriction for
  units, proved from CFT_clean's inflation–restriction sequence
  (`TateCohomology.infResComplexHigher_exact`, `infResComplexHigher_mono`; P1). And
  `groupCohomology.map_id_zsmul_apply`, whose proof uses CFT_clean only for the `Additive`
  instance of M13 (§2.3).
- (c) 21. The headline ones: the local existence theorem `LocalField.exists_range_units_map_norm_le`
  (and `_of_charZero`), finite local reciprocity `LocalField.normResidueMulEquiv :
  Kˣ ⧸ N_{L/K}(Lˣ) ≃* Gal(L/K)ᵃᵇ` (a `def`), `LocalField.universalNormSubgroup_eq_bot`,
  `LocalField.natCard_H2_units` (`|H²(Gal(L/K), Lˣ)| = [L : K]`), `LocalField.isAddCyclic_H2_units`,
  `LocalField.IsUnramified.norm_units_surjective`. The others:
  `LocalField.galoisUnitsMap_unramifiedOfDegree_eq_zero`, `range_inf_unramifiedOfDegree_eq`,
  `range_galoisUnitsMap_unramifiedCompositum`, `fundamentalClass`,
  `exists_galoisUnitsMap_fixedField_inf_eq`, `natCard_H2_units_of_isCyclic`,
  `natCard_H2_quotientToInvariants_units_of_isCyclic`, `natCard_H2_units_dvd`,
  `containsNormSubgroup_range_powMonoidHom_of_hasEnoughRootsOfUnity`,
  `containsNormSubgroup_range_powMonoidHom`, `containsNormSubgroup_of_index_eq_charP`,
  `containsNormSubgroup_of_index_prime`, `IsUnramified.isIso_map_unitsShortComplex_g`,
  `IsUnramified.groupCohomologyUnitsIso` (all in `LocalField`).

### 2.5 Target layout and move list

**Proposal (O for the policy, R for each move).** Mirror Mathlib's tree under
`LocalClassFieldTheory/`, as CFT_clean does under `CFT/` (measured there: a CFT_clean file that
extends an existing Mathlib file sits at that file's path, e.g. `CFT/Algebra/Exact/Basic.lean`,
`CFT/Algebra/Homology/ShortComplex/ModuleCat.lean`; new topics get new paths in the matching
directory). Three groups:

1. **(a) → Mathlib:** at the path of the Mathlib file they extend, or a new file in the matching
   directory, so that the upstream PR is a move. One exception: M10 keeps
   `IsGalois.ker_le_range_powMonoidHom` out of Mathlib (its form is specific to reciprocity), so it
   goes with its only user, a (c) declaration, to `Local/Existence`.
2. **(b) → with CFT_clean:** at the path the material would have in CFT_clean's tree
   (`RepresentationTheory/Homological/{GroupCohomology,TateCohomology}/…`,
   `NumberTheory/ClassFieldTheory/…`). Upstreaming them *into* CFT_clean acts on another repository:
   O. Two exceptions:
   - the 8 public (b) declarations of `Existence.ArtinSchreierSymbol` (the Artin–Schreier symbol
     and its lemmas) go to `Local/Existence` with that module's two (c) declarations. Those two
     are their only users outside the 8 (P1); the symbol is a device of the existence proof, not
     CFT_clean material;
   - `groupCohomology.map_id_zsmul_apply` keeps its Mathlib destination
     (`RepresentationTheory/Homological/GroupCohomology/Functoriality`): its only CFT_clean
     constant is the `Additive` instance that M13 upstreams (§2.3).
3. **(c) → local CFT:** `NumberTheory/ClassFieldTheory/Local/…`, the place a local class formation
   would take next to CFT_clean's `NumberTheory/ClassFieldTheory/{ClassFormations,
   FiniteReciprocity}` (and, eventually, Mathlib's).

The move list (every declaration assigned, 448 in total; `r1/gen_s2.py`): a declaration that a
Part IV entry proposes or retires goes to the file where that entry puts its Mathlib form (the
entries at `c0ffefc`, with the unnumbered candidates of the lcft-u12 and lcft-u15 reviews; M6's
`IsLocalRing.pow_sub_pow_mem_pow_succ` is Mathlib's `SModEq.pow_add_one` already, so its row,
`LinearAlgebra/SModEq/Pow`, is a deletion); private helpers and the `G_K` notations go with their
users; every other declaration goes to its module's default for its class. So 16 declarations sit
outside their class's group: the 10 of the three exceptions above, and 6 private helpers that
follow their users (2 (a) of `GroupCohomology.OrderBound` to the CFT_clean `TateCohomology/Galois`
file; 2 (a) and 2 (b) of `InvariantMap.Unramified` to `Local/InvariantMap/Unramified`). By group:
326 declarations go to Mathlib paths, 40 to CFT_clean paths and 82 to local-CFT paths.

| target (proposed path) | group | decls | from (count) |
|---|---|---:|---|
| `Analysis/Normed/Unbundled/SpectralNorm` | Mathlib | 1 | Foundations.Basic (1) |
| `RingTheory/Valuation/ValuativeRel/Basic` | Mathlib | 2 | InvariantMap.Basic (2) |
| `RingTheory/Valuation/Integral` | Mathlib | 1 | Foundations.Basic (1) |
| `RingTheory/Valuation/Extension` | Mathlib | 2 | Foundations.Basic (2) |
| `RingTheory/Ideal/Quotient/Basic` | Mathlib | 1 | UnitsCohomology.Basic (1) |
| `RingTheory/Teichmuller` | Mathlib | 2 | Unramified.Basic (2) |
| `RingTheory/LocalRing/MaximalIdeal/Basic` | Mathlib | 1 | Unramified.Basic (1) |
| `LinearAlgebra/SModEq/Pow` | Mathlib | 1 | Unramified.Basic (1) |
| `RingTheory/AdicCompletion/Basic` | Mathlib | 2 | Existence.Kummer (1), Unramified.Basic (1) |
| `GroupTheory/ArchimedeanDensely` | Mathlib | 1 | InvariantMap.Order (1) |
| `GroupTheory/FiniteAbelian/Duality` | Mathlib | 1 | Existence.ArtinSchreierSymbol (1) |
| `Data/ZMod/Basic` | Mathlib | 1 | Existence.ArtinSchreier (1) |
| `FieldTheory/Finite/Basic` | Mathlib | 1 | Existence.ArtinSchreier (1) |
| `FieldTheory/Separable` | Mathlib | 1 | Unramified.MaximalUnramified (1) |
| `FieldTheory/IntermediateField/Adjoin/Defs` | Mathlib | 1 | InvariantMap.Basic (1) |
| `FieldTheory/IntermediateField/Algebraic` | Mathlib | 1 | InvariantMap.Basic (1) |
| `FieldTheory/Galois/Basic` | Mathlib | 1 | InvariantMap.Basic (1) |
| `FieldTheory/Galois/NormalBasis` | Mathlib | 1 | GroupCohomology.Galois (1) |
| `FieldTheory/Galois/Infinite` | Mathlib | 9 | Foundations.Layers (7), InvariantMap.Basic (2) |
| `FieldTheory/KummerExtension` | Mathlib | 1 | Existence.Kummer (1) |
| `FieldTheory/ArtinSchreier` (new) | Mathlib | 20 | Existence.ArtinSchreier (20) |
| `Algebra/Category/ModuleCat/Basic` | Mathlib | 1 | Foundations.Layers (1) |
| `RepresentationTheory/Rep/Basic` | Mathlib | 3 | GroupCohomology.Galois (1), UnitsCohomology.Basic (2) |
| `RepresentationTheory/Subrepresentation` | Mathlib | 5 | GroupCohomology.Filtration (3), UnitsCohomology.Basic (2) |
| `RepresentationTheory/Homological/FiniteCyclic` | Mathlib | 4 | GroupCohomology.Galois (4) |
| `RepresentationTheory/Homological/GroupCohomology/Filtration` (new) | Mathlib | 5 | GroupCohomology.Filtration (5) |
| `RepresentationTheory/Homological/GroupCohomology/Functoriality` | Mathlib | 3 | Foundations.Layers (1), InvariantMap.Basic (1), InvariantMap.Unramified (1) |
| `RepresentationTheory/Homological/GroupCohomology/LongExactSequence` | Mathlib | 2 | InvariantMap.Unramified (2) |
| `RepresentationTheory/Homological/GroupCohomology/Galois` (new) | Mathlib | 14 | Foundations.GaloisUnitsMap (3), Foundations.Layers (2), GroupCohomology.Galois (4), InvariantMap.Basic (2), Reciprocity (3) |
| `NumberTheory/LocalField/Basic` | Mathlib | 21 | Existence.ArtinSchreierCounting (5), Existence.Kummer (2), Foundations.Basic (11), Reciprocity (1), UnitsCohomology.Basic (2) |
| `NumberTheory/LocalField/Extension` (new) | Mathlib | 21 | Foundations.Basic (21) |
| `NumberTheory/LocalField/Unramified` (new) | Mathlib | 33 | InvariantMap.Unramified (1), Unramified.Basic (32) |
| `NumberTheory/LocalField/MaximalUnramified` (new) | Mathlib | 48 | InvariantMap.Basic (12), Unramified.MaximalUnramified (36) |
| `NumberTheory/LocalField/Units` (new) | Mathlib | 43 | UnitsCohomology.Basic (43) |
| `NumberTheory/LocalField/NormalBasis` (new) | Mathlib | 39 | InvariantMap.Order (39) |
| `NumberTheory/LocalField/NormSubgroup` (new) | Mathlib | 10 | Existence.NormSubgroup (8), Reciprocity (2) |
| `NumberTheory/LocalField/HigherUnitGroup` (new) | Mathlib | 22 | Existence.ArtinSchreierCounting (22) |
| `RepresentationTheory/Homological/GroupCohomology/Triviality/Galois` (new) | CFT_clean | 5 | GroupCohomology.Galois (2), UnitsCohomology.Basic (3) |
| `RepresentationTheory/Homological/GroupCohomology/FiniteCyclic/HerbrandG` | CFT_clean | 3 | InvariantMap.Order (3) |
| `RepresentationTheory/Homological/TateCohomology/Galois` (new) | CFT_clean | 10 | GroupCohomology.OrderBound (5), InvariantMap.Basic (3), InvariantMap.Unramified (1), Reciprocity (1) |
| `NumberTheory/ClassFieldTheory/GaloisLayers` (new) | CFT_clean | 18 | Foundations.Layers (14), Hilbert90 (1), InvariantMap.Basic (1), Reciprocity (2) |
| `NumberTheory/ClassFieldTheory/FiniteReciprocity/Units` (new) | CFT_clean | 2 | Reciprocity (2) |
| `FieldTheory/ArtinSchreier/Abelianization` (new) | CFT_clean | 2 | Existence.ArtinSchreier (2) |
| `NumberTheory/ClassFieldTheory/Local/InvariantMap/Unramified` | local CFT | 8 | InvariantMap.Unramified (8) |
| `NumberTheory/ClassFieldTheory/Local/InvariantMap/Order` | local CFT | 7 | InvariantMap.Order (7) |
| `NumberTheory/ClassFieldTheory/Local/InvariantMap/Basic` | local CFT | 17 | InvariantMap.Basic (17) |
| `NumberTheory/ClassFieldTheory/Local/UnitsCohomology` | local CFT | 4 | UnitsCohomology.Basic (4) |
| `NumberTheory/ClassFieldTheory/Local/Compatibility` | local CFT | 7 | Compatibility (7) |
| `NumberTheory/ClassFieldTheory/Local/FormationModule` | local CFT | 2 | FormationModule (2) |
| `NumberTheory/ClassFieldTheory/Local/Reciprocity` | local CFT | 17 | Reciprocity (17) |
| `NumberTheory/ClassFieldTheory/Local/Existence` | local CFT | 20 | Existence.ArtinSchreierSymbol (10), Existence.Kummer (1), Reciprocity (9) |

Cost of the moves, measured: each module is imported by at most 3 other modules, plus the root;
`dashboard/annotations.json` keys carry the dotted module name (5 keys at `c0ffefc`, 13 at
`cd61bea`; Track A retired most); `TechDebt.md` names a project module file 604 times on the
merged tree, Part III's history included (Python regexes, with `D` =
`(?:Foundations|Unramified|GroupCohomology|UnitsCohomology|InvariantMap|Existence)`: 493 matches
of `\bD/[A-Za-z0-9]+\.lean` and 111 of
`(?<![/\w])(?:Hilbert90|Compatibility|FormationModule|Reciprocity)\.lean`; at `cd61bea` plus the
lcft-u30 ledger commit, 373 + 98 = 471; for comparison, `[A-Za-z0-9]+/[A-Za-z0-9]+\.lean` matches
651 times, Mathlib and CFT_clean paths included);
`content.tex` cites no module path. So the moves are proposed, not filed: the
operator decides the policy, the reviewer each move. A smaller step that keeps the spine layout is
to split only the mixed modules by class (R): `UnitsCohomology/Basic.lean` (50 (a) / 7 (b, c)),
`InvariantMap/Order.lean` (40 / 10), `InvariantMap/Basic.lean` (22 / 21), `Foundations/Layers.lean`
(11 / 14), `Existence/ArtinSchreier.lean` (22 / 2). After the first split, `Existence.Kummer` and
`Existence.ArtinSchreierCounting` are CFT_clean-free too (§2.1).

### 2.6 Decision for lcft-u34: the Krull-correspondence module

**Path: `LocalClassFieldTheory/FieldTheory/Galois/Infinite.lean`, module
`LocalClassFieldTheory.FieldTheory.Galois.Infinite`.** It mirrors its upstream destination
`Mathlib/FieldTheory/Galois/Infinite.lean` exactly (beside `InfiniteGalois.normal_iff_isGalois`),
the CFT_clean convention for a file that extends a Mathlib file, and it is the target of §2.5's
`FieldTheory/Galois/Infinite` row, so it never has to move again. It imports only
`Mathlib.FieldTheory.Galois.Infinite` (already prebuilt: `Existence/ArtinSchreier.lean` imports it).
lcft-u34 moves `SeparableClosure.exists_openNormalSubgroup_coe_eq` and
`SeparableClosure.fixedField_inf` there. The other seven Krull facts of the §2.5 row
(`finiteDimensional_fixedField`, `fixedFieldAlgebra`, `isGalois_fixedField_of_normal`,
`isGalois_fixedField`, `exists_units_fixedField_eq`, `layerMulEquiv`, `layerMulEquiv_mk_apply`, all
in `Foundations/Layers.lean`) are R moves, not part of lcft-u34. If the operator keeps the spine
layout (§2.5), the path still works: it is the first directory of the mirrored tree and no other
module needs to move for it. Its module docstring follows §3.3.

## 3. File headers and module docstrings

### 3.1 Copyright and authors (O)

All 22 files (`LocalClassFieldTheory.lean` and the 21 content modules) open with the same block,
line 2 `Copyright (c) 2026 Local Class Field Theory contributors. All rights reserved.`, line 3 the
Apache 2.0 line, line 4 `Authors: Local Class Field Theory contributors` (`sed -n 2,4p` on every
file). Mathlib requires named authors on the `Authors:` line, and the copyright holder is the
authors. `linter.style.header` accepts the block as it stands (no notice in the build log). Who is
named, per file, is an operator decision (**O1**); the change is three lines per file.

### 3.2 Header order

Every file has the Mathlib module-system order: the copyright block, `module` on line 6, the
`public import` block, then the `/-! … -/` module docstring, then `@[expose] public section`
(21 content modules; left open to the end of the file, as in Mathlib). The root module explains
why the docstring must follow the imports (a `/-! -/` before them makes the `public import` an
"invalid 'import' command" under v4.35's header grammar). `linter.style.header` is in Mathlib's
standard set (`Mathlib/Init.lean`), on via the lakefile, and silent: the gate counts 0
standard-linter notices on our modules. No proposal.

### 3.3 Docstring shape (measured)

Mathlib's shape: `# Title`; summary; `## Main definitions`; `## Main statements`;
`## Implementation notes`; `## References`; `## Tags`. Measured (`grep '^## '` inside each module
docstring): none of the 21 content modules has `## Main definitions`, `## Main statements`,
`## Implementation notes`, `## References` or `## Tags`; three have a `## Main declarations`
section instead (`Foundations.Basic`, `Foundations.Layers`, `Unramified.Basic`); the root module
has no section. Every content module docstring (9 to 23 lines) has a `# Title` and a prose
summary whose first line is a `Blueprint …` line (8 name a chapter, 9 a chapter and its section,
4 only nodes). The only reference in a module docstring is
`GroupCohomology.Filtration`'s "(Serre, *Local Fields*, XII §3)". Owner: **lcft-u36** (L), with the
lists of §3.4 and the policy of §3.5.

### 3.4 Per-module lists (input for lcft-u36)

Main definitions and statements chosen from the blueprint: each node's first `\lean{}` entry, plus
the declarations the current docstring already names, minus auxiliaries. References: the pointers
the blueprint gives (Serre, *Local Fields*: Ch. XII–XIII for the route, XII §3 for complete
filtrations, XI §3 for the normalisation of `inv`, Ch. XIV and XIV §5 for the existence theorem and
the Artin–Schreier counting; Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, for the
route), and nothing else: lcft-u36 must not invent pointers.

- **`LocalClassFieldTheory`** (root). Statements: none of its own; point to the deliverables
  `LocalField.localReciprocityMap`, `LocalField.normResidueMulEquiv`,
  `LocalField.exists_range_units_map_norm_le`, `LocalField.brauerAddEquiv`,
  `LocalField.tateNakayamaDuality`, `LocalField.formationModule`. References: NSW; Serre XII–XIII.
- **`Foundations.Basic`.** Definitions: `LocalField.addVal`, `LocalField.valuativeRelOfFinite`,
  `LocalField.ramificationIdx`, `LocalField.inertiaDeg`, `LocalField.IsUnramified`. Statements:
  `LocalField.addVal_surjective`, `LocalField.ker_addVal`,
  `LocalField.valuativeRel_eq_valuativeRelOfFinite`,
  `LocalField.isNonarchimedeanLocalField_of_finite`, `LocalField.ramificationIdx_mul_inertiaDeg`,
  `LocalField.addVal_algebraMap`, `LocalField.isUnramified_iff_ramificationIdx_eq_one`.
  Implementation notes: the helpers `spectralNorm_pow_finrank`,
  `ValuativeRel.vle_one_of_eval_eq_zero` (Part IV M2, M3), and the instance
  `LocalField.isAdicComplete_maximalIdeal`, a stopgap until M17.
- **`Foundations.GaloisUnitsMap`.** Definitions: `groupCohomology.galoisUnitsMap`,
  `groupCohomology.galoisRestrictHom`. Statements: `groupCohomology.galoisUnitsMap_comp`.
- **`Foundations.Layers`.** Definitions: `SeparableClosure.unitsRep`,
  `SeparableClosure.unitsRepInvariantsEquiv`, `SeparableClosure.layerMulEquiv`,
  `SeparableClosure.layerCohH2UnitsIso`, `SeparableClosure.layerCohH1UnitsIso`,
  `SeparableClosure.quotientCohH2UnitsIso`. Statements: `SeparableClosure.isDiscrete_unitsRep`,
  `SeparableClosure.finiteDimensional_fixedField`, `SeparableClosure.isGalois_fixedField`,
  `SeparableClosure.layerIndex_eq_finrank`, `SeparableClosure.layerCohH2UnitsIso_inf`,
  `SeparableClosure.layerCohH2UnitsIso_res`.
- **`Unramified.Basic`.** Definitions: `LocalField.galResidueHom`, `LocalField.frobenius`.
  Statements: `LocalField.IsUnramified.isSplittingField`,
  `LocalField.isUnramified_of_isSplittingField`, `LocalField.IsUnramified.isGalois`,
  `LocalField.isInvariant_integer`, `LocalField.IsUnramified.galResidueHom_bijective`,
  `LocalField.IsUnramified.zpowers_frobenius`, `LocalField.IsUnramified.orderOf_frobenius`,
  `LocalField.IsUnramified.sup`, `LocalField.frobenius_restrict`. Implementation notes: the
  Teichmüller helpers in `IsLocalRing` (M6).
- **`Unramified.MaximalUnramified`.** Definitions: `LocalField.unramifiedOfDegree`,
  `LocalField.maximalUnramified`, `LocalField.frobeniusMaximalUnramified`,
  `LocalField.galMaximalUnramifiedEquivZHat`. Statements: `LocalField.finrank_unramifiedOfDegree`,
  `LocalField.isUnramified_unramifiedOfDegree`, `LocalField.eq_unramifiedOfDegree`,
  `LocalField.unramifiedOfDegree_le_iff`, `LocalField.isGalois_maximalUnramified`,
  `LocalField.dense_zpowers_frobeniusMaximalUnramified`,
  `LocalField.galMaximalUnramifiedEquivZHat_frobenius`.
- **`GroupCohomology.Filtration`.** Definitions: `Subrepresentation.subquotient`,
  `Subrepresentation.subquotientRep`. Statements: `groupCohomology.isZero_of_isComplete_filtration`.
  References: Serre XII §3.
- **`GroupCohomology.Galois`.** Definitions: `IsGalois.unitsRepInvariantsIso`. Statements:
  `FiniteField.tateTrivial_units`, `IsGalois.tateTrivial_ofAlgebraAut`,
  `IsGalois.normalBasis_equivFun_smul`, `IsGalois.unitsRepInvariantsIso_inflation`.
- **`GroupCohomology.OrderBound`.** Definitions: `groupCohomology.H2TrivialIntAddEquiv`.
  Statements: `groupCohomology.natCard_H2_dvd_of_cyclic_layers`.
- **`UnitsCohomology.Basic`.** Definitions: `LocalField.integerUnitsRep`,
  `LocalField.unitsShortComplex`, `LocalField.unitsFiltration`, `LocalField.uniformizerUnit`,
  `LocalField.IsUnramified.unitsRepIsoBiprod`,
  `LocalField.IsUnramified.unitsFiltrationGradedZeroIso`,
  `LocalField.IsUnramified.unitsFiltrationGradedSuccIso`,
  `LocalField.IsUnramified.groupCohomologyUnitsIso`. Statements:
  `LocalField.unitsShortComplex_shortExact`, `groupCohomology.tateTrivial_of_isComplete_filtration`,
  `LocalField.IsUnramified.tateTrivial_integerUnits`,
  `LocalField.IsUnramified.norm_units_surjective`. References: Serre XII §3.
- **`InvariantMap.Unramified`.** Definitions: `LocalField.invUnramified`. Statements:
  `LocalField.coe_invUnramified_apply`, `LocalField.invUnramified_galoisUnitsMap`. References:
  Serre XI §3 (normalisation).
- **`InvariantMap.Order`.** Definitions: none that is not auxiliary (`normalBasisLattice` and
  `normalBasisUnits` serve one proof). Statements: `LocalField.exists_tateTrivial_unitsSubgroup`,
  `LocalField.herbrandG_integerUnits`, `LocalField.herbrandG_units`,
  `LocalField.natCard_H2_units_of_isCyclic`, `LocalField.natCard_H2_units_dvd`. Implementation
  notes: the `IsCyclic.commGroup` remark already there.
- **`InvariantMap.Basic`.** Definitions: `LocalField.inv`, `LocalField.fundamentalClass`.
  Statements: `LocalField.galoisUnitsMap_unramifiedOfDegree_eq_zero` and
  `LocalField.range_inf_unramifiedOfDegree_eq` (after lcft-u38:
  `LocalField.IsUnramified.galoisUnitsMap_eq_zero_of_finrank_eq` and
  `LocalField.IsUnramified.range_galoisUnitsMap_eq_of_finrank_eq`, §4.3 N7, N8),
  `LocalField.inv_eq_invUnramified_of_inf_eq`, `LocalField.inv_eq_invUnramified`,
  `LocalField.natCard_H2_units`, `LocalField.isClassModule_units`,
  `LocalField.isFundamentalClass_fundamentalClass`, `LocalField.brauer_split_unramified`.
  Implementation notes: the splitting-datum encoding of the compositum already described.
- **`Hilbert90`.** Statements: `SeparableClosure.isZero_layerCohH1_unitsRep`.
- **`Compatibility`.** Definitions: `LocalField.layerInv`. Statements: `LocalField.inv_inf`,
  `LocalField.inv_res`, `LocalField.layerInv_inf`, `LocalField.layerInv_res`.
- **`FormationModule`.** Definitions: `LocalField.formationModule`. Statements:
  `LocalField.isClassFormation`.
- **`Existence.NormSubgroup`.** Definitions: `LocalField.ContainsNormSubgroup`. Statements:
  `LocalField.ContainsNormSubgroup.exists_intermediateField`,
  `LocalField.ContainsNormSubgroup.of_comap_norm`, `LocalField.continuous_units_map_norm`,
  `LocalField.containsNormSubgroup_of_forall_index_prime`. References: Serre XIV.
- **`Existence.Kummer`.** Statements: `IsAdicComplete.exists_eq_add_mul_eval`,
  `LocalField.exists_forall_exists_pow_eq`, `LocalField.finiteIndex_range_powMonoidHom`,
  `exists_isGalois_forall_exists_pow_eq`, `IsGalois.ker_le_range_powMonoidHom`. References:
  Serre XIV.
- **`Existence.ArtinSchreier`.** Definitions: `SeparableClosure.artinSchreierRoot`,
  `SeparableClosure.artinSchreierChar`, `SeparableClosure.artinSchreierCharAb`. Statements:
  `Polynomial.irreducible_X_pow_sub_X_sub_C`, `Polynomial.separable_X_pow_sub_X_sub_C`,
  `Polynomial.splits_X_pow_sub_X_sub_C`, `IntermediateField.isGalois_adjoin_simple_of_pow_sub_eq`,
  `IntermediateField.norm_adjoin_simple_gen_of_pow_sub_eq`,
  `SeparableClosure.artinSchreierChar_add`, `SeparableClosure.artinSchreierChar_eq_one_iff`.
- **`Existence.ArtinSchreierCounting`.** Definitions: `LocalField.artinSchreierRange`,
  `LocalField.higherUnitGroup`, `LocalField.poleSubgroup`. Statements:
  `LocalField.exists_pow_sub_eq_of_valuation_lt_one`, `LocalField.index_higherUnitGroup_sup_le`.
  References: Serre XIV §5.
- **`Existence.ArtinSchreierSymbol`.** Definitions: `LocalField.artinSchreierSymbol`,
  `LocalField.KillsLayerNorms`. Statements: `CommGroup.card_monoidHom_multiplicative_zmod_le`,
  `LocalField.artinSchreierSymbol_add`, `LocalField.artinSchreierSymbol_eq_one_iff`,
  `LocalField.artinSchreierSymbol_apply_self`,
  `LocalField.artinSchreierSymbol_apply_eq_one_of_valuation_lt_one`,
  `LocalField.containsNormSubgroup_of_index_eq_charP_of_denseRange`. References: Serre XIV §5.
- **`Reciprocity`.** Definitions: `LocalField.localReciprocityMap`,
  `LocalField.universalNormSubgroup`, `LocalField.normResidueMulEquiv`, `LocalField.brauerAddEquiv`,
  `LocalField.tateNakayamaDuality`. Statements: `LocalField.denseRange_localReciprocityMap`,
  `LocalField.localReciprocityMap_eq_one_iff`, `LocalField.normResidueMulEquiv_unramified`,
  `LocalField.exists_range_units_map_norm_le`, `LocalField.universalNormSubgroup_eq_bot`,
  `LocalField.localReciprocityMap_injective`. References: Serre XI §3 (sign), XIV.

Tags: one line per module from its title words (e.g. `local field, unramified extension,
Frobenius`); lcft-u36 chooses them.

### 3.5 Policy for project-specific text (input for lcft-u36)

Measured: 21 `Blueprint …` lines (one per content module docstring); 380 `-- blueprint:` comment
lines, one directly above each of 380 declarations (`r1/anchors.py`): 357 of the 370
`\lean{}`-anchored declarations, and 23 unanchored helpers whose comment names the node they serve
(13 anchored declarations have none; informational, not a Mathlib matter). The gate's anchoring
check reads `\lean{}`; the comments serve reviewers and the `\uses` walk.

Blueprint labels outside those comments were found by pattern, not by keyword (`r1/labels.py`: the
prefixes `thm:`, `def:`, `lem:`, `rem:`, `chap:`, `sec:`, `cor:`, `prop:` and similar, in every
comment and docstring), together with the words "blueprint" and "node":

- **Module docstrings.** The 21 `Blueprint …` lines (chapter labels; node labels in 5 of them).
  10 node labels in the `## Main declarations` bullets of `Foundations.Basic` (4, L34–L38),
  `Foundations.Layers` (3, L29–L32) and `Unramified.Basic` (3, L28–L31). And
  `InvariantMap/Order.lean` L26, "(blueprint `rem:lean-conventions`)".
- **Declaration docstrings**, 3 sites:
  - `InvariantMap/Basic.lean` L836–L838, `exists_galoisUnitsMap_fixedField_inf_eq`, ending
    "(`thm:unramified-split`)";
  - `Reciprocity.lean` L485, `normResidueMulEquiv_unramified`, "blueprint
    `rem:sign-convention`";
  - `Reciprocity.lean` L281, `normResidueMulEquiv`, "the content of the node".
- **One proof comment**: `Foundations/Layers.lean` L87, a `--` comment ending
  "(`thm:krull-galois`)".
- **The root docstring**: "blueprint" three times (L46–L50: "blueprint-first", "follows the
  blueprint"), beside "the development swarm" and "the gate's honesty sweep".

`CFT_clean` is mentioned 11 times in module docstrings and 19 times in declaration docstrings. No
docstring mentions a task id (`lcft-`) or the ledger. The policy:

1. **`-- blueprint:` comments stay in-repo** (they are the anchoring discipline) and are stripped
   mechanically at PR time: each is a single comment line directly above its declaration.
2. **`Blueprint …` lines move into `## Implementation notes`** as one sentence ("This file
   formalises blueprint chapter `chap:…`"), kept in-repo, stripped at PR time with (1).
3. **CFT_clean in docstrings stays**: it names the dependency the declaration uses. In
   declaration docstrings, prefer the qualified name (`ClassFieldTheory.recMul`) to "CFT_clean's
   `recMul`"; lcft-u36 may make that edit in the 19 declaration docstrings (documentation only).
   The (b) and (c) declarations can only be PR'd once CFT_clean's stack is in Mathlib; the word
   "CFT_clean" goes then.
4. **Blueprint jargon outside the `Blueprint …` lines** is rephrased by lcft-u36 into
   mathematics (the remark's or the node's content). There are 4 such sites: the module docstring
   at `InvariantMap/Order.lean` L26 and the 3 declaration-docstring sites above
   (`InvariantMap/Basic.lean` L836–L838, `Reciprocity.lean` L485 and L281). With (3), these are
   the only declaration-docstring edits lcft-u36 may make. Two further edits go with the rewrite:
   - the 10 node labels in the `## Main declarations` bullets go when those lists become
     `## Main definitions` / `## Main statements` (the `-- blueprint:` comments keep the
     anchoring);
   - the proof comment at `Foundations/Layers.lean` L87 drops "(`thm:krull-galois`)", since its
     sentence already states the fact. This is the only proof-comment edit lcft-u36 may make.

   The root docstring loses the project-process text ("swarm", "gate", "blueprint-first") in its
   rewrite; the README keeps it.

## 4. Declaration naming

### 4.1 What was checked

Every name was checked against https://leanprover-community.github.io/contribute/naming.html:

- **Case by kind** (P1 kind and result sort). 362 declarations are proofs, 82 are terms (data
  `def`s, `abbrev`s and data instances), 4 are Prop-valued `def`s; none is a `structure`, `class` or
  `inductive`. Theorem names are snake_case with lowerCamelCase words; the only UpperCamelCase
  words, in 18 names, are Mathlib's notation tokens `X`, `C` (`X_pow_sub_X_sub_C`, as in Mathlib's
  `X_pow_sub_C`), `H2`, `H0Iso` (as in `groupCohomology.H2`, `H0Iso`) and the name of
  `H2TrivialIntAddEquiv`. Term names are lowerCamelCase except
  `groupCohomology.H2TrivialIntAddEquiv`, which follows Mathlib's `H…` term names
  (`groupCohomology.H1IsoOfIsTrivial`, `…/GroupCohomology/LowDegree.lean` L1018;
  `groupHomology.H1AddEquivOfIsTrivial`, `…/GroupHomology/LowDegree.lean` L1021), and the two
  `termG_K` syntax names Lean generates for the `G_K` notations. The 4 predicates are
  UpperCamelCase (`IsUnramified`, `ContainsNormSubgroup`, `KillsLayerNorms`,
  `NormalBasisLatticeBound`). Conforms.
- **The name describes the statement.** All 446 declaration headers were read (`sigs.py`). A
  mechanical check backs it: a name word equal to a project definition's name, while the statement
  does not use that definition (P1). It flags 12 declarations: 2 genuinely misnamed (N7, N8 below),
  5 using `inv` for `⁻¹` or `Iso.inv` (evidence for N1), 3 using `addVal` for Mathlib's
  `IsDiscreteValuationRing.addVal` (§4.4), and 2 that are fine
  (`galMaximalUnramifiedEquivZHat_frobenius`, `exists_sub_d_mem_of_isZero_subquotient`).
- **Dot notation** (P3). 64 declarations take an explicit hypothesis of a project predicate; 45 sit
  in its namespace (`IsUnramified.*` 32, `NormalBasisLatticeBound.*` 10,
  `ContainsNormSubgroup.*` 3). Of the other 19, the hypothesis is named in the name
  (`…_of_isUnramified`, `invUnramified…`, `…_unramified`), or the declaration is a `def` named for
  its object, or it has two such hypotheses; N7 and N8 are the exceptions (their §4.3 targets move
  them into `IsUnramified`).
- **Words.** `natCard` for `Nat.card` and `finrank` are used throughout;
  `CommGroup.card_monoidHom_multiplicative_zmod_le` says `card` for `Nat.card` like its Mathlib
  sibling `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`; `notMem` as in current Mathlib.
  **`inf` is Mathlib's word for `⊓`**, not for inflation. Measured at the pin (`run9/infwords.py`,
  §1): 1167 declaration headers in 389 files have `inf` as a snake_case name word (1137 in 388
  without the keywords `alias`, `opaque` and `irreducible_def`; the first revision's 1097 in 375
  came from a keyword list it did not record). None of them is in the two files that define
  group-(co)homology inflation (`…/GroupCohomology/Functoriality.lean`,
  `…/GroupHomology/Functoriality.lean`), which spell inflation only inside camelCase compounds
  (`infNatTrans`, `HInfRes`, `H1InfRes`, `coinfNatTrans`). The two in `RepresentationTheory/` are
  `Subrepresentation.coe_inf` and `toSubmodule_inf` (`⊓`). CFT_clean uses `inf` for inflation in 35
  of its 37 such names (e.g. `TateCohomology.inf`, `inf_res`, `cor_comp_inf`; the other two,
  `exists_openSubgroup_inf_eq_one` and `quotOfQuot_inf_corLayerSubgroup`, mean `⊓`) and in the
  structure field `FormationModule.inf_square`, beside `inflation`, `inflationMap` and `infl`. This
  repository uses `inf` both ways: for inflation in 6 names, after CFT_clean, and for `⊓` in 4.
  Proposal N12.
- **Clashes with Mathlib** (P2, every proper name suffix that is a constant outside the project):
  `LocalField.inv_inf` vs root `inv_inf` (`Mathlib/Algebra/Order/Group/Lattice.lean`),
  `LocalField.frobenius` vs root `frobenius` (`Mathlib/Algebra/CharP/Lemmas.lean`), and
  `ValuativeExtension.{refl, trans}` vs root `refl`/`trans` (the standard `.refl`/`.trans` pattern:
  fine). P5 measures the first two:
  - **Inside `namespace LocalField`**, the short name means the project constant even where only
    Mathlib's typechecks. 14 of the 21 content modules work in that namespace.
    - `frobenius R p : R →+* R` and `inv_inf a b` (on a lattice-ordered group) fail to elaborate
      ("Application type mismatch"). `rw [inv_inf]` fails ("did not find an occurrence of the
      pattern").
    - `simp only [inv_inf]`, `simp [inv_inf]` and `simp [frobenius]` make no progress.
    - Only `_root_.frobenius` and `_root_.inv_inf` work.
  - **Under `open LocalField`** (outside the namespace), an application with an expected type
    succeeds by overload resolution (`frobenius R p`, `inv_inf a b`, `exact inv_inf a b`), and a
    plain `#check inv_inf` shows the project constant. But:
    - `rw [inv_inf]` fails as above;
    - `simp only [inv_inf]` and `simp [inv_inf]` make no progress;
    - `#check @inv_inf`, `#check @frobenius`, `simp [frobenius]` and `simp only [frobenius]` are
      "Ambiguous term" errors.
  - **Controls.** Without `open`, at the root, every one of these uses succeeds. In a scratch
    namespace whose same-named def and theorem are `protected`, the short names mean Mathlib's
    constants both inside the namespace and under `open`; the protected constants then need
    their qualified names.

  So the clash is not cosmetic. Upstream, each project name would take Mathlib's short name away
  from every file that works in `namespace LocalField`. The tree has no `open LocalField`. It
  already uses Mathlib's Frobenius inside the namespace, through lemma names only
  (`Existence/ArtinSchreierCounting.lean` L295–L298: `surjective_frobenius`, `frobenius_def`);
  writing the term `frobenius 𝓀[K] p` there would need `_root_.`. Proposals N1, N2 and N12.

### 4.2 Instances

All 18 instances are named explicitly (no anonymous `instance :`): 15 Prop-valued ones in
snake_case (`moduleFinite_integer`, `isGalois_unramifiedOfDegree`, `isAdicComplete_maximalIdeal`,
…), 3 data instances in lowerCamelCase (`integerMulSemiringAction`,
`unramifiedCompositum.instAlgebra`, `unramifiedCompositum.instAlgebraUnramifiedOfDegree`).
Conforms.

### 4.3 Proposed renames

Call sites, measured (`callsites.py`): *users* = project declarations whose type or value uses the
constant (P1); *refs* = textual occurrences in `.lean` files, the declaration itself included;
*lean* = `\lean{}` entries; *keys* = `dashboard/annotations.json` keys at `c0ffefc` (for these
names, all unchanged from `cd61bea`).

- **N1 (R) — the `inv` stem.** `LocalField.inv` (users 20, lean 1) and the 23 other declarations
  named with the stem: `inv_inf`, `inv_res`, `inv_res_of_inf_eq`, `inv_eq_invUnramified`,
  `inv_eq_invUnramified_of_inf_eq`, `invOfRangeEq`, `coe_invOfRangeEq_apply`, `invUnramified`,
  `coe_invUnramified_apply`, `invUnramified_galoisUnitsMap`,
  `invUnramified_eq_of_galoisUnitsMap_eq`, `layerInv`, `coe_layerInv_apply`, `layerInv_inf`,
  `layerInv_res`, `brauerLayerInv`, `brauerLayerInv_apply`, `brauerLayerInv_inflationMap`,
  `brauerInvCocone`, `brauerInv`, `brauerInv_apply_layer`, `brauerInv_injective`,
  `brauerInv_surjective` (all `LocalField`; 23 of the 24 in `\lean{}` lists; keys 0). In Mathlib
  names `inv` means `⁻¹`, and five of our own names already use `inv` for `⁻¹` or `Iso.inv`.
  `LocalField.inv_inf` has the same short name as the root lattice lemma
  `inv_inf : (a ⊓ b)⁻¹ = a⁻¹ ⊔ b⁻¹` (`inf` is `⊓` there, §4.1 *Words*). Inside
  `namespace LocalField` it shadows that lemma: `inv_inf a b` does not elaborate and
  `rw [inv_inf]` fails (P5, §4.1 *Clashes*). So "keep" is not an upstream option for `inv_inf`.
  Renaming either of its stems resolves the clash: `inv` here, or the inflation `inf` (N12).
  Options: keep the stem and resolve `inv_inf` through N12 (or `protected`); rename the stem
  (e.g. `invariantMap`, `invariantMapUnramified`, `layerInvariantMap`, `brauerInvariantMap`); or
  rename only `inv`, its five `inv_*` lemmas and `invOfRangeEq`/`coe_invOfRangeEq_apply` (8).
  Headline (`inv`, `invUnramified`, `layerInv`; `brauer*` are chapter 8).
- **N2 (R) — `LocalField.frobenius`** (`:= arithFrobAt 𝒪[K] Gal(L/K) 𝓂[L]`; users 22, refs 46 in 4
  files, lean 2, keys 0). It has the short name of Mathlib's `frobenius R p : R →+* R`, and
  inside `namespace LocalField` it shadows it. There, `frobenius R p` does not elaborate and
  `simp [frobenius]` makes no progress; under `open LocalField`, `simp [frobenius]` is an
  "Ambiguous term" error (P5, §4.1). So "keep" is not an upstream option. Mathlib's
  `frobenius R p` would lose its short name in every file that works in `namespace LocalField`
  (14 of the 21 modules here; `ArtinSchreierCounting` already uses Mathlib's Frobenius API
  there). Options:
  - `protected`, measured in a scratch namespace (P5): the short name then means Mathlib's
    `frobenius` inside the namespace and under `open`. The project's code uses must then be
    written `LocalField.frobenius`: 34 sites in 4 files (35 bare `frobenius` tokens outside
    comments and docstrings, minus the declaration). No other name changes.
  - A name that does not reuse `frobenius`, e.g. `arithFrob` after Mathlib's `arithFrobAt`.
    It raises the same question for the 21 other names that contain the word
    (`isArithFrobAt_frobenius`, `IsUnramified.eq_frobenius`, `frobeniusMaximalUnramified`, …).
  - Mathlib's `arithFrobAt 𝒪[K] Gal(L/K) 𝓂[L]` directly, with no new constant.

  Its statement-level users include the chapter-8 `normResidueMulEquiv_unramified`.
- **N3 (R, chapter 8) — `LocalField.ContainsNormSubgroup.top` →
  `LocalField.containsNormSubgroup_top`** (users 1, refs 2, lean 1, keys 0). It takes no hypothesis
  of type `ContainsNormSubgroup _`, so the dot-notation namespace is not the convention; Mathlib's
  pattern is `isOpen_univ`, `isClosed_empty`. `ContainsNormSubgroup.{mono, of_comap_norm,
  exists_intermediateField}` do take one and stay.
- **N4 (R, statement change) — `LocalField.IsUnramified.unitsFiltrationGradedZeroIso`**: its
  `(_h : IsUnramified K L)` is unused (an argument named `_…` is exempt from `unusedArguments`,
  Batteries `Tactic/Lint/Misc.lean`). Dropping it also drops the `IsUnramified` namespace:
  `LocalField.unitsFiltrationGradedZeroIso` (users 1, refs 2, lean 1).
- **N5 (R, statement change) — `LocalField.frobenius_restrict`**: its `(_hN : IsUnramified L N)` is
  unused. Its docstring keeps it on purpose ("the unramifiedness of `N / L` is what makes
  `Frob_{N/L}` canonical"); Mathlib would drop the argument and keep the remark. Name unchanged
  (users 1, refs 2, lean 1, keys 1: the `convert` site that lcft-u16 kept, `removable:false`,
  idiomatic).
- **N6 (R, chapter 8) — conjunctions named for one conjunct**:
  `LocalField.le_relIndex_artinSchreierRange_poleSubgroup_zero` (`p ≤ i ∧ i ≠ 0`),
  `LocalField.relIndex_higherUnitGroup_sup_le` (`i ≤ j ∧ i ≠ 0`),
  `LocalField.index_higherUnitGroup_one_sup_le` (`i ≤ p ∧ i ≠ 0`),
  `LocalField.index_higherUnitGroup_sup_le` (`i ≠ 0 ∧ i ≤ j`); users 1 each, refs 2/2/2/4, lean 1
  each. Mathlib would split each into a `_le` and a `_ne_zero` lemma (a statement change) or name
  the conjunction with `_and_`.
- **N7 (L) — `LocalField.galoisUnitsMap_unramifiedOfDegree_eq_zero` →
  `LocalField.IsUnramified.galoisUnitsMap_eq_zero_of_finrank_eq`** (users 1, refs 2, lean 1,
  keys 0). The name cites the definition `unramifiedOfDegree`, which the statement does not
  mention: it assumes an arbitrary `M` with `hM : IsUnramified K M` and
  `hdeg : finrank K M = finrank K L` (P1: the statement's project constants are `IsUnramified`
  and `galoisUnitsMap`). The target names the map and both hypotheses. `hM` is the first explicit
  argument, so it goes in the dot-notation namespace, like the project's 32 `IsUnramified.*`
  lemmas (§4.1 *Dot notation*); `hdeg` gives `_of_finrank_eq`. The shorter
  `galoisUnitsMap_eq_zero_of_isUnramified` would drop the degree hypothesis, which the statement
  needs. Owner **lcft-u38**.
- **N8 (L) — `LocalField.range_inf_unramifiedOfDegree_eq` →
  `LocalField.IsUnramified.range_galoisUnitsMap_eq_of_finrank_eq`** (users 2, refs 5, lean 1,
  keys 0). Same reason and same hypotheses (`hM` is again the first explicit argument). The
  statement equates the ranges of two `galoisUnitsMap`s, so the target names that map. The old
  name's `inf` (inflation) reads as `⊓` in a Mathlib name (§4.1 *Words*, N12), so no target may
  contain it. Owner **lcft-u38**.
- **N9 (L) — `groupCohomology.d_comp_linearMap` → `inhomogeneousCochains.d_comp_linearMap`**
  (users 1, refs 5, lean 1) and **N10 (L) — `groupCohomology.d_mem_of_forall_mem` →
  `inhomogeneousCochains.d_mem_of_forall_mem`** (users 1, refs 2, lean 1). Both are about the
  root differential `inhomogeneousCochains.d`. Mathlib's lemmas about it sit in two namespaces
  (`…/GroupCohomology/Basic.lean`):
  - `d_hom_apply` (from `@[simps!]`) and `d_eq` are in the root `inhomogeneousCochains`
    (L77–L109);
  - `d_comp_d` is in `groupCohomology.inhomogeneousCochains`, declared inside
    `namespace groupCohomology` (L139), with `d_def` (L134), which relates the complex's
    differential to `d`.

  The root target matches `d_hom_apply` and `d_eq`, which, like these two, state facts about `d`
  alone. The rename must leave the file's `namespace groupCohomology` block. Written inside it,
  `inhomogeneousCochains.d_comp_linearMap` would become
  `groupCohomology.inhomogeneousCochains.d_comp_linearMap`. The two lemmas open that block, so a
  `namespace inhomogeneousCochains … end inhomogeneousCochains` block just before it does the
  job. Owner **lcft-u37** (a rename into the object's namespace).
- **N11 (L) — a name lcft-u35 will introduce.** Its `unitPart_of_addVal_eq_zero : v_K y = 0 →
  Units.map 𝒪[K].subtype (unitPart K y) = y` has the left side of its sibling `units_map_unitPart`,
  so: **`units_map_unitPart_of_addVal_eq_zero`**. The other names it plans conform:
  `LocalField.unitPart` (a `def`; Mathlib's nearest precedent `PadicInt.unitCoeff` is a function of
  `x ≠ 0`, ours a hom on `Kˣ`, so `unitPart` is fine), `units_map_unitPart`,
  `LocalField.exists_sub_one_notMem_maximalIdeal_pow`,
  `Subgroup.isOpen_of_forall_valuation_sub_one_lt` (the `Subgroup.isOpen_of_mem_nhds` pattern), and
  `LocalField.valuation_eq_zpow_addVal` (existing). Owner **lcft-u35**.
- **N12 (R) — `inf` for inflation.** Six names use `inf` for inflation (§4.1 *Words*):
  `LocalField.inv_inf`, `layerInv_inf`, `inv_res_of_inf_eq`, `inv_eq_invUnramified_of_inf_eq`,
  `range_inf_unramifiedOfDegree_eq` (N8 renames it) and `SeparableClosure.layerCohH2UnitsIso_inf`
  (users 2/1/1/3/2/1, refs 4/2/2/7/5/2, lean 1 each, keys 0). Four use it for `⊓`, as Mathlib
  does: `SeparableClosure.fixedField_inf`, `LocalField.artinSchreierRange_inf_poleSubgroup_succ_le`,
  `exists_galoisUnitsMap_fixedField_inf_eq` and `exists_inflationMap_inf_eq`. The last two sit in
  `InvariantMap/Basic.lean` beside two of the six. A Mathlib reader parses `inv_inf` as
  `(a ⊓ b)⁻¹`, which is what the root `inv_inf` states, and the two names clash (§4.1
  *Clashes*). The six follow CFT_clean (`TateCohomology.inf`, `FormationModule.inf_square`, which
  `layerInv_inf`'s docstring cites). Options for the five that remain after N8:
  - keep: CFT_clean's word; the `inv_inf` clash then stays unless N1 renames the `inv` stem;
  - spell out `inflation`, as the project's own `IsGalois.unitsRepInvariantsIso_inflation` does:
    `inv_inflation`, `layerInv_inflation`, `inv_res_of_inflation_eq`,
    `inv_eq_invUnramified_of_inflation_eq`, `SeparableClosure.layerCohH2UnitsIso_inflation`;
  - name the map the statement uses, where that is unambiguous, as the siblings
    `invUnramified_eq_of_galoisUnitsMap_eq` and `invUnramified_galoisUnitsMap` do:
    `inv_res_of_galoisUnitsMap_eq`, `inv_eq_invUnramified_of_galoisUnitsMap_eq`,
    `layerInv_layerInf` and `SeparableClosure.layerCohH2UnitsIso_layerInf` (CFT_clean's
    `layerInf`). This does not work for `inv_inf`, whose left side
    `inv K L' (galoisUnitsMap K K L L' 2 x)` has the same head as `inv_res`'s.

  Four of the five carry the `inv` stem of N1, so R1 and R11 are one decision.

### 4.4 Informational (no proposal)

- `LocalField.coe_smul_integer` (lcft-u16; `Unramified/Basic.lean` L62), new since `cd61bea`, whose
  name and missing `@[simp]` the lcft-u16 review asked this audit to check (TechDebt Part III). It
  states `↑(σ • x) = σ ↑x` for the project's instance `integerMulSemiringAction` (`Gal(L/K)` acting
  on `𝒪[L]`), by `rfl`; users 1, refs 3, no `\lean{}` entry. The user is lcft-u15's
  `IsUnramified.norm_units_surjective`, whose `simp -implicitDefEqProofs only [coe_smul_integer]`
  puts the lemma into the term; its use in `frobenius_restrict`'s `simp only` is a `dsimp` step that
  leaves no constant there. Mathlib's precedent is `integralClosure.coe_smul : ↑(g • k) = g • ↑k`
  (`Mathlib/RingTheory/IntegralClosure/Algebra/Basic.lean` L278, `@[simp]`, `rfl`), in the namespace
  of the subobject that its general instance (L268) acts on. Here the subobject is
  `𝒪[L] = Valuation.integer (valuation L)` (`Mathlib/Topology/Algebra/Valued/ValuativeRel.lean`
  L88), and Mathlib's namespace `Valuation.integer` holds facts about every valuation's integers
  (`Valuation.integer.v_irreducible_lt_one`, `Mathlib/RingTheory/Valuation/Integers.lean` L295).
  This action exists only for a local field `K` with
  `[ValuativeExtension K L] [FiniteDimensional K L]`, so `Valuation.integer.coe_smul` would promise
  a general instance that Mathlib does not have. The name stays beside its instance: `coe_smul`
  describes the statement and `integer` is the project's word for `𝒪[L]`
  (`integerMulSemiringAction`, `integer_smulCommClass`, `isInvariant_integer`). Outside the project
  there is no root constant `coe_smul` or `coe_smul_integer` and no `Valuation.integer.coe_smul`
  (`r2/coesmul.lean`, `#check`), so nothing is shadowed (§4.1 *Clashes*). Its right side is
  simp-normal (`AlgEquiv.smul_def`, `f • a = f a`, is `@[simp]`), so the attribute is a candidate of
  the simp set (§6, R7). lcft-u15's branch wrote the same `rfl` lemma as `coe_integer_smul`. Its
  merge (`main@c0ffefc`) kept `coe_smul_integer` and pointed its one user at it, as the cross-task
  notes of the lcft-u16 revision 1 second post-merge re-review asked (TechDebt Part III), so this
  item is about one declaration (`coe_integer_smul` is not in the tree).
- `IsDiscreteValuationRing.addVal 𝒪[K]` is spelled `addVal` in three names
  (`addVal_algebraMap_integer`, `addVal_sub_addVal_eq`, `ramificationIdx_eq_addVal`) and `dvrAddVal`
  in two (`dvrAddVal_smul`, the private `dvrAddVal_ne_top`), while `addVal` alone means
  `LocalField.addVal`. One spelling should be chosen at PR time (the statements disambiguate).
- `LocalField.algEquiv_vle_self` (an unanchored helper, `σ x ≤ᵥ x ∧ x ≤ᵥ σ x`) is named for its
  first conjunct; its one user is `valuation_algEquiv`, which could absorb it.
- `LocalField.addValFun` is an exposed auxiliary `def` (Mathlib would make it `private` or name it
  `…Aux`); it is anchored at `def:normalized-valuation`.
- `groupCohomology.galoisRestrictHom` (an `abbrev` for
  `(AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K)`) is a hom of Galois
  groups in the `groupCohomology` namespace, as the group component of `galoisUnitsMap`; Mathlib
  may prefer `AlgEquiv` at PR time.
- lcft-u15's `Rep.ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm` (`UnitsCohomology/Basic.lean` L473;
  users 1, refs 2) states `(ofAlgebraAut R S).ρ g (e.symm x) = e.symm (g x)` for its carrier
  equivalence `e = Rep.ofAlgebraAutAddEquiv R S` (users 3, refs 5). lcft-u12's
  `Rep.ofMulDistribMulAction_ρ_apply_toAdditive_symm` (`GroupCohomology/Galois.lean` L63) states
  the same shape for Mathlib's `Rep.toAdditive` and spells `ρ g` as `ρ_apply`, as Mathlib's
  `Rep.ofDistribMulAction_ρ_apply_apply` and `ofMulDistribMulAction_ρ_apply_apply` do
  (`Mathlib/RepresentationTheory/Rep/Basic.lean` L364, L387); the lcft-u15 name drops the `apply`.
  No rename is proposed: the lcft-u15 review's Part IV candidate replaces both declarations by a
  carrier equivalence for `Rep.ofDistribMulAction` with its `rfl` lemma, and leaves their names to
  lcft-u41; the `ρ_apply` pattern is the one to follow there.

## 5. Namespace hygiene

### 5.1 No umbrella namespace

Gate step 5 (`scripts/naming_lint.py`): `naming lint OK`. Holds.

### 5.2 The 13 root-level declarations

Declared outside any `namespace` block (`structure.py`): keep twelve, fold one (12 at `cd61bea`;
lcft-u12 added the 13th).

- `map_zmodCastHom` (`Existence/ArtinSchreier.lean` L46): keep. Root-level `map_*` lemmas for
  `RingHomClass` maps are Mathlib's pattern (`map_natCast`, `Mathlib/Data/Nat/Cast/Basic.lean`
  L139); its final name is lcft-u43's (M11).
- `exists_isGalois_forall_exists_pow_eq` (`Existence/Kummer.lean` L158): keep. M10's target
  `Mathlib/FieldTheory/KummerExtension.lean` states its Kummer lemmas at the root
  (`isGalois_of_isSplittingField_X_pow_sub_C` L456, `exists_root_adjoin_eq_top_of_isCyclic` L483).
- `spectralNorm_pow_finrank` (`Foundations/Basic.lean` L58): keep. `spectralNorm_*` lemmas are
  root-level in M2's target `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean` (L419 ff.).
- `exists_pow_mul_le_one` (`InvariantMap/Order.lean` L35): keep, beside the root-level
  `exists_pow_lt₀` (`Mathlib/GroupTheory/ArchimedeanDensely.lean` L33), M5's target.
- The 8 with a dotted object name (`CharP.exists_castHom_eq_sub_of_pow_sub_eq`,
  `CommGroup.card_monoidHom_multiplicative_zmod_le`, `IsAdicComplete.exists_eq_add_mul_eval`,
  `ValuativeExtension.hasExtension_valuation`, `ValuativeRel.vle_one_of_eval_eq_zero`,
  `FiniteField.tateTrivial_units`, `Rep.intHomOfInvariant`,
  `TateCohomology.eq_of_hOneQModZIsoHom_apply_eq`): keep. Each already lives in its object's
  namespace; a dotted name at top level is a one-declaration `namespace` block.
- `Rep.ofMulDistribMulAction_ρ_apply_toAdditive_symm` (`GroupCohomology/Galois.lean` L63, a
  lcft-u12 helper): name kept, but it sits directly after a `namespace Rep.FiniteCyclicGroup …
  end Rep.FiniteCyclicGroup` block of four lcft-u12 helpers. lcft-u37 folds both into one
  `namespace Rep` block (`namespace FiniteCyclicGroup … end FiniteCyclicGroup` inside it), with
  every full name unchanged, as the lcft-u12 review suggested.

So lcft-u37 renames none of them.

### 5.3 The 38 `_root_` declarations

The prefix is idiomatic: Mathlib has 3314 `_root_.`-prefixed declarations in 1039 files (same
regex as lcft-u0's, run on the pinned Mathlib). The hygiene issue is a *run* of them, which reads as
a foreign block inside the file's namespace. Proposal for **lcft-u37** (L; names unchanged):

- **Wrap** the 9 runs of two or more same-object declarations (31 declarations) in
  `namespace X … end X` blocks:
  - `InvariantMap/Basic.lean` L73–L251, `groupCohomology` (5): `map_bijective_of_bijective`,
    `galoisRestrictHom_self_apply`, `galoisRestrictHom_eq_one_iff`, `injective_galoisUnitsMap_two`,
    `range_galoisUnitsMap_two_eq_ker`. The private
    `LocalField.injective_galoisUnitsMap_two_and_range_eq_ker` (L121) between them may stay in
    `LocalField` (close and reopen) or join the block (a private rename; it is unanchored).
  - `InvariantMap/Basic.lean` L302–L313, `ValuativeExtension` (2): `trans`, `refl`.
  - `InvariantMap/Basic.lean` L320–L340, `IntermediateField` (3): `sup_fieldRange_eq_top`,
    `isGalois_sup_fieldRange`, `finiteDimensional_sup_fieldRange`.
  - `InvariantMap/Basic.lean` L767–L812, `SeparableClosure` (3):
    `quotientCohH2UnitsIso_inflationMap`, `exists_openNormalSubgroup_coe_eq`, `fixedField_inf`
    (lcft-u34 moves the last two to the Krull module first, leaving a single: keep it).
  - `InvariantMap/Order.lean` L671–L700, `groupCohomology` (3): `herbrandGDefined_of_finite`,
    `herbrandGDefined_and_herbrandG_eq_one_of_tateTrivial`,
    `herbrandGDefined_trivial_int_and_herbrandG_eq_card`.
  - `InvariantMap/Unramified.lean` L151–L236, `groupCohomology` (4): `cochainsMapShortComplexHom`,
    `map_comp_δ`, `H2TrivialIntAddEquiv_map`, `map_id_zsmul_apply` (lcft-u14 retired its soft
    site, so no annotation key names it any more).
  - `UnitsCohomology/Basic.lean` L467–L473, `Rep` (2): lcft-u15's `ofAlgebraAutAddEquiv` and
    `ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm` (a candidate of the lcft-u15 review retires both
    in favour of a Mathlib carrier equivalence, §2.3).
  - `UnitsCohomology/Basic.lean` L598–L635, `groupCohomology` (3):
    `tateTrivial_of_isComplete_filtration`, `TateTrivial.isZero_groupCohomology_res`,
    `TateTrivial.of_iso_res`.
  - `Unramified/Basic.lean` L120–L188, `IsLocalRing` (5) with `Ideal.smodEq_pow_smul_top_iff`
    (L178) between them (6 in all): `isUnit_add_of_mem_maximalIdeal`,
    `isUnit_natCast_mul_pow_sub_one`, `eq_of_pow_eq_self_of_sub_mem`, `pow_sub_pow_mem_pow_succ`,
    `exists_pow_eq_self_sub_mem_of_isAdicComplete` (lcft-u16 retired its soft site and deleted
    its `_root_`-spelled annotation key, so no key is left to re-spell); the `Ideal` lemma keeps
    its prefix or moves just before the block.
- **Keep** the 7 isolated ones: `ValuativeExtension.isScalarTower_integer` (`Foundations/Basic.lean`
  L696), `groupCohomology.isIso_map_of_mulEquiv` and `ModuleCat.hom_apply_eq_of_inv_comp_eq`
  (`Foundations/Layers.lean` L312, L456), `Ideal.Quotient.units_map_mk_eq_one_iff`,
  `Subrepresentation.subquotientEquivOfSurjective` and lcft-u15's
  `Subrepresentation.coe_toRepresentation_apply` (`UnitsCohomology/Basic.lean` L68, L327, L496;
  the last directly above its user `IsUnramified.unitsFiltrationGradedSuccIso`, 169 lines below
  the other), `Polynomial.separable_X_pow_sub_X_of_isUnit` (`Unramified/MaximalUnramified.lean`
  L52).
- **Rename into the object's namespace**: N9 and N10 (§4.3).

### 5.4 Notation, `open`, re-opened namespaces

- **`local notation "G_K"`** is declared twice, `Foundations/Layers.lean` L44 and `Reciprocity.lean`
  L101 (in the second `namespace SeparableClosure` block); the other modules spell out
  `Gal(SeparableClosure K/K)`. lcft-u34 deletes the `Reciprocity` copy with its block (L, owned).
- **`open`**: 25 `open` lines outside `… in` (every module has one at the top; 3 sit inside a
  namespace or section block: `InvariantMap/Basic.lean` L761, `Reciprocity.lean` L96 and L369), and
  15 `open … in`. File-level `open` of Mathlib namespaces is ordinary Mathlib practice, and there is
  no `open Classical`. No proposal.
- **Namespaces re-opened within a file**: only in `Reciprocity.lean`: `LocalField` four times (L33,
  L173, L272, L479) and `ClassFieldTheory` twice (L205, L367), interleaved with `SeparableClosure`,
  `groupCohomology` and two root-level declarations. The cause is the protocol rule "a helper goes
  directly above its first user" applied to (b)-class helpers of four other namespaces; the fix is
  the split of §2.5 (R), not a reshuffle. lcft-u34 removes the `SeparableClosure` block.
- **Declarations in CFT_clean's namespaces**:
  `ClassFieldTheory.finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff`,
  `ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv`,
  `TateCohomology.eq_of_hOneQModZIsoHom_apply_eq` (all (b), `Reciprocity.lean`). Correct by the
  object rule; they belong with CFT_clean (§2.5, O3).

## 6. Docstrings

- **`docBlame`** (default set): 0 findings, so every definition it checks has a docstring
  (instances are exempt, as in Mathlib; §8).
- **`docBlameThm`** (off by default): 4 findings, all Prop-valued `instance`s,
  `LocalField.unramifiedCompositum.{isScalarTower, isScalarTower_unramifiedOfDegree,
  finiteDimensional, isGalois}`. Every other theorem, every main statement of §3.4 included, has a
  docstring. Mathlib does not ask for instance docstrings: informational.
- **`linter.style.docString`**: on (standard set) and silent.
- **Project-only text**: measured in §3.5 (no task ids, no ledger references); the policy there.
- **Simp set (R).** The tree has **1 `@[simp]` attribute** (`grep -rn '@\[simp'`): lcft-u13's
  `Subrepresentation.subquotient_apply_mk`, landed since `cd61bea`, where there were 0. 39 lemmas
  have the shape Mathlib usually tags: 9 `mem_*` (`LocalField.mem_artinSchreierRange`,
  `mem_higherUnitGroup_iff` (conditional), `mem_poleSubgroup`, `mem_normalBasisLattice_iff`,
  `mem_normalBasisUnits`, `mem_unitsFiltration_iff`, `mem_universalNormSubgroup_iff`,
  `IsGalois.mem_unitsInvariants_iff`, `SeparableClosure.mem_normImage_unitsRep_iff`); 18 defining
  `*_apply`/`*_mk` equations (`LocalField.localReciprocityMap_apply`, `artinSchreierSymbol_apply`,
  `brauerLayerInv_apply`, `galResidueHom_apply_mk`, `frobeniusMaximalUnramifiedHom_apply`,
  `IsUnramified.unitsRepIsoBiprod_hom_fst_apply`, `SeparableClosure.layerMulEquiv_mk_apply`,
  `SeparableClosure.artinSchreierCharAb_mk`, `groupCohomology.galoisRestrictHom_self_apply`,
  `groupCohomology.map_id_zsmul_apply`, `groupCohomology.ofAlgebraAutOnUnits_norm_apply`, and
  lcft-u12's five `rfl` lemmas `Rep.FiniteCyclicGroup.normHomCompSub_f_apply`, `_g_apply`,
  `subCompNormHom_f_apply`, `_g_apply` and `Rep.ofMulDistribMulAction_ρ_apply_toAdditive_symm`,
  which the lcft-u12 review wants checked with `simpNF` first, and lcft-u15's `rfl` lemmas
  `Rep.ofAlgebraAut_ρ_ofAlgebraAutAddEquiv_symm` and
  `IsUnramified.unitsFiltrationGradedSuccHom_apply`, the latter stated at the `Submodule.module`
  instance path, so that as a simp lemma it fires only there); 10 `coe_*`
  (`LocalField.coe_invUnramified_apply`, `coe_invOfRangeEq_apply`, `coe_layerInv_apply`,
  `coe_normalBasisLatticeCoord`, `coe_frobenius_unramifiedOfDegree_apply`, lcft-u16's
  `coe_smul_integer` (§4.4), `SeparableClosure.coe_layerNorm_quotientUnitsHom`, and lcft-u15's
  `LocalField.coe_toMul_integerUnitsRep_ρ_apply`, `coe_toMul_integerUnitsRep_norm` and
  `Subrepresentation.coe_toRepresentation_apply`, which the lcft-u15 review's Part IV candidate tags
  `@[simp, norm_cast]` upstream); 2 `*_zero` (`LocalField.unitsFiltration_zero`,
  `unramifiedOfDegree_zero`). Tagging changes how other proofs' `simp` calls behave, so the list is
  a reviewer decision with a full build as the check. One is measured: the lcft-u16 review built a
  copy of `b52c814` with `@[simp]` on `coe_smul_integer` (`Unramified.Basic`, its 11 dependents and
  the root rebuilt green, 0 warnings in our modules; TechDebt Part III). lcft-u16 left the attribute
  off so that the simp sets of the concurrent Track A tasks stay fixed.

## 7. Section structure and generality

### 7.1 `variable`, `include`, `omit`

74 `variable` lines, 3 `include` (`Unramified/Basic.lean` 2, `InvariantMap/Unramified.lean` 1), 65
`omit … in`: `InvariantMap/Order.lean` 35, `Foundations/Basic.lean` 9,
`Unramified/MaximalUnramified.lean` 5, `UnitsCohomology/Basic.lean` 4,
`Existence/ArtinSchreierCounting.lean` 3, `Unramified/Basic.lean` 3, `GroupCohomology/Galois.lean`
2, and 1 each in `Foundations/GaloisUnitsMap.lean`, `InvariantMap/Basic.lean`,
`InvariantMap/Unramified.lean`, `Reciprocity.lean`. In `InvariantMap/Order.lean`, 34 of the 35 sit
in L53–L509 and remove the local-field structure (`[TopologicalSpace K]
[IsNonarchimedeanLocalField K]`, the same for `L`, sometimes `[ValuativeRel L]`): the
normal-basis-lattice lemmas hold for valued fields, under the file's local-field `variable` block.
**Proposal (L, lcft-u39):** give that run its own `section` with the `variable`s it needs, so that
the `omit`s go and every declaration's elaborated signature (binder order included) is unchanged.
The other files' `omit`s are scattered: informational.

### 7.2 Sections and blocks

One `@[expose] public section` per content module, directly after the module docstring and open
to the end of the file (the Mathlib idiom). No `noncomputable section`: the 75 `noncomputable`
modifiers in 17 files are written per declaration (Mathlib has `noncomputable section` in 1116
files; informational). Every `end` closes the block it names (`structure.py`); `section`/
`namespace` nesting is balanced in all 22 files.

### 7.3 Length

Largest files (`wc -l`): `Reciprocity.lean` 988 lines, `InvariantMap/Basic.lean` 967,
`InvariantMap/Order.lean` 899 (`linter.style.longFile` triggers at 1500: silent). 0 lines over 100
codepoints (`linter.style.longLine` silent). Longest declarations (`r1/anchors.py`: from the
keyword line to the last non-blank line before the next declaration's block, which starts at its
docstring, `-- blueprint:` comment, attributes or `omit … in`/`include … in` lines, or before an
`end`/`namespace`/`section`/`variable`/`open` line; comments and docstrings stripped first):
`LocalField.exists_tateTrivial_unitsSubgroup` 139 lines (`InvariantMap/Order.lean` L528); the
private `injective_galoisUnitsMap_two_and_range_eq_ker` 116 (`InvariantMap/Basic.lean` L121);
`LocalField.exists_isSplittingField_finrank_eq` 105 (`Unramified/MaximalUnramified.lean` L91,
grown by lcft-u17);
`IsGalois.ker_le_range_powMonoidHom` 102 (`Existence/Kummer.lean` L49);
`ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv` 98 (`Reciprocity.lean` L378);
`groupCohomology.natCard_H2_dvd_of_cyclic_layers` 95;
`containsNormSubgroup_of_index_eq_charP_of_denseRange` 95; `IsUnramified.isSplittingField` 90;
`IsUnramified.sup` 86; `FiniteField.tateTrivial_units` 85 (`GroupCohomology/Galois.lean` L72,
grown by lcft-u12). 29 declarations exceed 50 lines; the median is 8. Informational candidates
for splitting. (The first version's measure was looser: it counted `IsUnramified.sup` as 91, with
the next declaration's `include`/`omit` lines, and gave a median of 9. At `cd61bea` this measure
gives 135 for `exists_tateTrivial_unitsSubgroup`, 86 for `IsUnramified.sup`, 29 above 50 and a
median of 8.5; lcft-u13's proof edit added 4 lines.)

### 7.4 Universe generality (R)

76 declarations are universe-polymorphic (66 at `cd61bea`; ten of the fourteen added since are, all
but lcft-u16's `coe_smul_integer` and lcft-u15's three `LocalField` lemmas); 372 are monomorphic,
368 of them with an explicit `Type` binder (source: 128 `: Type)`/`: Type}` binders against 41
`Type*` and 2 `Type u`). What forces `Type`: Mathlib's `groupCohomology` is stated for
`{k G : Type u}` (`Mathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean` L73), so
with `k = ℤ`, `G : Type`, hence `Gal(L/K) : Type` and `K L : Type`; CFT_clean's Tate and profinite
stack is built on it. (`Rep (k : Type u) (G : Type v)` itself is polymorphic at the pin.) P4: 108
monomorphic declarations mention group cohomology or a CFT_clean constant in their statement,
directly or through a project constant of the statement: forced. Of the other 260, **250 are (a)**:
candidates for `Type*` whose proofs use Mathlib only (to be confirmed by compiling), and 10 are (c)
(their proofs force `Type`). A generalisation changes statements: R. The measured way to do it is
module by module, starting with the six CFT_clean-free modules (129 declarations), with a rebuild
per module. lcft-u34's generalisation of its two moved helpers is the one already approved.

## 8. Environment linters

`/tmp/u30/lint.lean` (`#lint in LocalClassFieldTheory`, 6 s): "Found 0 errors in 448 declarations
(plus 490 automatically generated ones) in LocalClassFieldTheory with 15 linters". At `cd61bea` it
found 3, all `unusedArguments`, as lcft-u0 had measured:
`groupCohomology.isZero_of_isComplete_filtration` argument 5 `[Finite G]`;
`LocalField.invOfRangeEq` argument 9 `[FiniteDimensional K L]`; `LocalField.unramifiedCompositum`
argument 9 `[FiniteDimensional K L]`. **lcft-u31** (L) removed them and the same binder of
`coe_invOfRangeEq_apply`, which `#lint` flagged once `invOfRangeEq` had lost it.

`/tmp/u30/lint2.lean` (`#lint docBlameThm explicitVarsOfIff in LocalClassFieldTheory`, 6 s): "Found
32 errors in 448 declarations … with 17 linters": 4 `docBlameThm` (§6) and 28
`explicitVarsOfIff`, the same names as at `cd61bea` (35 there, with the 3 above). Mathlib does
not enforce these two. The 28 are:
`artinSchreierChar_apply_eq_one_iff`, `artinSchreierChar_eq_one_iff` (`SeparableClosure`);
`mem_artinSchreierRange`, `valuation_lt_one_iff_le_valuation_uniformizerUnit`,
`mem_higherUnitGroup_iff`, `mem_poleSubgroup`, `artinSchreierSymbol_eq_one_iff`,
`vle_valuativeRelOfFinite_iff`, `algEquiv_vle_iff`, `isUnramified_iff_ramificationIdx_eq_one`,
`isUnramified_iff_inertiaDeg_eq_finrank`, `valuation_algebraMap_le_iff`,
`mem_normalBasisLattice_iff`, `integer_pow_dvd_iff`, `normalBasisLatticeCoord_dvd_iff`,
`mk_normalBasisLatticeCoord_eq_iff`, `mk_normalBasisLatticeCoord_eq_zero_iff`,
`mem_universalNormSubgroup_iff`, `localReciprocityMap_eq_one_iff`,
`abelianizedProj_localReciprocityMap_eq_one_iff`, `mem_unitsFiltration_iff` (`LocalField`);
`groupCohomology.isZero_groupCohomology_succ_iff`, `IsGalois.mem_unitsInvariants_iff`,
`groupCohomology.galoisRestrictHom_eq_one_iff`, `SeparableClosure.mem_normImage_unitsRep_iff`,
`ClassFieldTheory.finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff`,
`Ideal.Quotient.units_map_mk_eq_one_iff`, `Ideal.smodEq_pow_smul_top_iff`. Classified
**informational**: in 21 of them the linter names a field (`K`, `L`; `k F E`) or the characteristic
`p`, explicit through a section `variable (K L)`/`(p)` (the repository-wide convention: `addVal K`,
`unitsRep K`); the other 7 name elements, ideals or indices in the same explicit-argument style.
None is wrong. Making them implicit changes how call sites apply the lemmas (R, if wanted).

## 9. Proposals

| id | what | class | files | owner |
|---|---|:-:|---|---|
| P1 | drop the 3 unused instance arguments (§8) | L | `GroupCohomology/Filtration`, `InvariantMap/Basic` | lcft-u31 (done) |
| P2 | one `IsAdicComplete 𝓂[K] 𝒪[K]` lemma for the in-proof copies (Part IV) | L | 6 modules | lcft-u32 (done: the instance `LocalField.isAdicComplete_maximalIdeal`) |
| P3 | drop the redundant `IsScalarTower K F_U F_V` lines (Part IV) | L | `Foundations/Layers`, `Reciprocity`, `InvariantMap/Basic` | lcft-u33 (done) |
| P4 | Krull module at `LocalClassFieldTheory/FieldTheory/Galois/Infinite.lean`; bridge helpers to `Layers` (§2.6) | L | new module, `Foundations/Layers`, `InvariantMap/Basic`, `Reciprocity`, `Existence/ArtinSchreier*` | lcft-u34 |
| P5 | base-field unit API; `units_map_unitPart_of_addVal_eq_zero` (§4.3 N11) | L | `UnitsCohomology/Basic` + 4 site modules | lcft-u35 |
| P6 | Mathlib-shaped module docstrings with §3.4's lists and §3.5's policy | L | 22 files | lcft-u36 |
| P7 | wrap 9 `_root_` runs (31 decls), keep 7 singles; keep 12 of the 13 root-level decls and fold the 13th into a `namespace Rep` block (§5.2); N9, N10 (§5.3) | L | `InvariantMap/{Basic,Order,Unramified}`, `UnitsCohomology/Basic`, `Unramified/Basic`, `GroupCohomology/{Filtration,Galois}`, `content.tex` | lcft-u37 |
| P8 | N7, N8: names that cite `unramifiedOfDegree` → `IsUnramified.galoisUnitsMap_eq_zero_of_finrank_eq`, `IsUnramified.range_galoisUnitsMap_eq_of_finrank_eq` (§4.3) | L | `InvariantMap/Basic`, `content.tex` | lcft-u38 (new) |
| P9 | a `variable` section for the `omit` run of `InvariantMap/Order` (§7.1) | L | `InvariantMap/Order` | lcft-u39 (new) |
| R1 | the `inv` stem, 24 declarations; `inv_inf` shadows Mathlib's `inv_inf` inside `namespace LocalField` (§4.3 N1) | R | 5 modules | reviewer |
| R2 | `LocalField.frobenius` shadows Mathlib's `frobenius` inside `namespace LocalField`: `protected`, a new name, or `arithFrobAt`; keeping it is not an upstream option (N2) | R | 4 modules | reviewer |
| R3 | `ContainsNormSubgroup.top` → `containsNormSubgroup_top` (N3) | R | `Existence/NormSubgroup` | reviewer |
| R4 | drop the unused `_h` of `IsUnramified.unitsFiltrationGradedZeroIso`, leaving `IsUnramified` (N4) | R | `UnitsCohomology/Basic` | reviewer |
| R5 | drop the unused `_hN` of `frobenius_restrict` (N5) | R | `Unramified/Basic` | reviewer |
| R6 | split or rename the 4 conjunction lemmas (N6) | R | `Existence/ArtinSchreierCounting` | reviewer |
| R7 | a `@[simp]` set: 39 candidates (§6) | R | 13 modules | reviewer |
| R8 | `Type*` for the 250 Mathlib-only monomorphic declarations, module by module (§7.4) | R | 15 modules | reviewer |
| R9 | split the 5 mixed modules by class, or the full move list (§2.5) | R | all | reviewer |
| R10 | implicit variables in the 28 `explicitVarsOfIff` lemmas, if wanted (§8) | R | 11 modules | reviewer |
| R11 | `inf` for inflation in 6 names (5 after lcft-u38): keep, `inflation`, or the map's name; one decision with R1 (§4.3 N12) | R | `Compatibility`, `InvariantMap/Basic`, `Foundations/Layers` | reviewer |
| O1 | named authors (and copyright holders) in the 22 headers (§3.1) | O | 22 files | operator |
| O2 | adopt the Mathlib-mirroring layout as repository policy (§2.5) | O | all | operator |
| O3 | upstream into CFT_clean the 40 declarations of §2.5's CFT_clean targets (38 (b), 2 private (a) helpers) | O | — | operator |
| O4 | strip `-- blueprint:` comments and `Blueprint …` lines at PR time (§3.5) | O | 21 files | operator |

Informational, no class: §3.5's comment coverage (13 anchored declarations without a
`-- blueprint:` line), §4.4, the scattered `omit`s and the `include`s (§7.1), `noncomputable
section` (§7.2), the longest proofs (§7.3), the `docBlameThm` findings (§6).
