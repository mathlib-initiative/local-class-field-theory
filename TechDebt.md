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

*Last synced: 2026-10-30, review of task `lcft-00-blueprint` at commit `711788a`. Modules
scanned: 1 (`LocalClassFieldTheory`, the root aggregator; no content modules yet).*

| class | open | files | per-module breakdown | annotated not-removable |
|---|---:|---:|---|---:|
| sorries (frontier) | 0 | 0 | — | n/a |
| respectTransparency | 0 | 0 | — | 0 |
| maxHeartbeats | 0 | 0 | — | 0 |
| maxRecDepth | 0 | 0 | — | 0 |
| set_option (other) | 0 | 0 | — | 0 |
| erw | 0 | 0 | — | 0 |
| native_decide (**banned**) | 0 | 0 | — | — |
| seam (`implicit_reducible` / `local instance` / `local irreducible`) | 0 | 0 | — | 0 |
| **total (strict)** | **0** | **0** | — | 0 |
| change / convert *(soft)* | 0 | 0 | — | — |

**Open debt items (`module::marker::decl`):** none. `dashboard/annotations.json`: no items.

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
  `local irreducible`).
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
   **regenerates the dashboard** (`python3 dashboard/generate.py`).
4. The reviewer reads CFT_clean's `TechDebt.md` for the technique when a debt resembles one solved
   there, records any *new* debt this contribution introduces (with its reason, in
   `annotations.json` and — if it taught us something — Part II), and appends a dated Part III log
   entry. Dashboard and this file move **with** the contribution, never after.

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

### Lake / repository layout

- **An empty `lean_lib` source directory must be tracked.** `lakefile.toml` uses
  `globs = ["LocalClassFieldTheory", "LocalClassFieldTheory.+"]`. Git does not track empty
  directories, so a fresh clone has no `LocalClassFieldTheory/`, and the `.+` glob then fails:
  `lake build` stops with `error: no such file or directory … /LocalClassFieldTheory` and
  `build failed`. The reviewer reproduced this on 2026-10-30 by deleting the directory in a fresh
  clone. `LocalClassFieldTheory/.gitkeep` (commit `711788a`) prevents it. Keep it until the first
  content module lands; deleting it then is optional and harmless. Next time: test the gate from a
  `git clone`, not only in the working tree, after any change to a `lean_lib` glob.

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

---

# Part IV — Mathlib TODOs

*The Mathlib changes this repo wants: the exact change, where it goes, what it retires here. Curate
— update an entry when its PR opens or lands. Empty at bootstrap. The strongest candidates are the
root-cause fixes behind our hardest `removable:false` annotations (§I.6): a reducible accessor, a
missing nine-lemma, a degree-general API — a change that removes a *class* of our flags and helps
other Mathlib users, not a PR of one of our theorems.*

_(none yet)_
