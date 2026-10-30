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

**Never hand-copy a generated number into this file.** CFT_clean learned this the hard way: a
hand-maintained count drifted from the real tree within a day. Counts live in the dashboard alone;
prose here cites "the dashboard", never a figure.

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

_(none yet — record here the non-obvious shapes of `FormationModule`, `layerCohH1/H2`,
`cyclicTarget`, `rec`, `nakayamaTate*` as we wire the local instance to them. Note in particular
that CFT_clean uses its own **profinite** layer-cohomology stack, not Mathlib's finite-group Tate
cohomology — targeting the wrong stack is a trap worth one entry the moment it bites.)_

### respectTransparency & reducibility seams

_(none yet — when a `respectTransparency` flag appears, record whether `@[implicit_reducible]` on the
bridging `def` cleared it, and if not, exactly which spelling mismatch defeated it.)_

### Mathlib naming & linters

_(none yet.)_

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

---

# Part IV — Mathlib TODOs

*The Mathlib changes this repo wants: the exact change, where it goes, what it retires here. Curate
— update an entry when its PR opens or lands. Empty at bootstrap. The strongest candidates are the
root-cause fixes behind our hardest `removable:false` annotations (§I.6): a reducible accessor, a
missing nine-lemma, a degree-general API — a change that removes a *class* of our flags and helps
other Mathlib users, not a PR of one of our theorems.*

_(none yet)_
