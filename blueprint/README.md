# Blueprint — Local Class Field Theory

The mathematical spine lives here as a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
dependency graph: each definition/theorem is a node tagged `\lean{<decl>}` (the Lean declaration it
corresponds to) and `\uses{<labels>}` (its blueprint dependencies). The Lean scaffold under
`LocalClassFieldTheory/` mirrors the graph one-to-one; the **gate requires every sorried decl to be
named by a `\lean{}` node** (`scripts/blueprint_anchor.py`) — no orphan scaffolding.

## Layout

- `src/content.tex` — the node graph (the NSW cohomological route), in nine chapters matching the
  spine: 0 Foundations (incl. the layer bridge to CFT_clean) · 1 Unramified layer · 2 Units
  cohomologically trivial · 3 Unramified invariant map · 4 General invariant map (splitting by the
  unramified extension) · 5 Hilbert 90 · 6 Compatibility squares · 7 `FormationModule` instance ·
  8 Deliverables (local reciprocity, Brauer group, Tate–Nakayama duality).
  The opening remark `rem:lean-conventions` fixes the Lean-facing conventions every node obeys
  (local fields on Mathlib's `IsNonarchimedeanLocalField`; `G_K = Gal(SeparableClosure K / K)`;
  finite extensions inside an ambient separable closure; CFT_clean's profinite layer stack).
- `src/web.tex`, `src/print.tex` — the HTML (plasTeX) and PDF entry points.
- `src/macros/common.tex` (shared), `src/macros/web.tex`, `src/macros/print.tex` (dummy `\lean`,
  `\uses`, … for the PDF build; `\uses` arguments are `\ref`-checked there, so a dangling edge shows
  up as an undefined reference).
- `src/plastex.cfg`, `src/extra_styles.css`, `src/latexmkrc` — leanblueprint / plasTeX / latexmk
  configuration.

## Building

```bash
pip install leanblueprint          # or: uvx --from leanblueprint ...
leanblueprint web                  # HTML + dependency graph -> blueprint/web/
leanblueprint pdf                  # PDF -> blueprint/print/
# without the leanblueprint driver:
(cd blueprint/src && plastex -c plastex.cfg web.tex)
(cd blueprint/src && latexmk -pdf print.tex)
```

Build outputs (`web/`, `print/`, `lean_decls`, aux files) are git-ignored. `leanblueprint checkdecls`
needs the `checkdecls` Lean package, which is not a dependency of this repo (the lakefile is
frozen); the gate's `scripts/blueprint_anchor.py` is the authoritative `\lean{}` ↔ Lean check.

## Node convention (matches CFT_clean)

```latex
\begin{definition}[Unramified invariant map]
\label{def:inv-unramified}
\lean{LocalField.invUnramified}
\uses{thm:units-unramified-iso, thm:h2-int-hom, thm:frobenius-generator, def:cyclic-target}
For $L/K$ unramified of degree $n$, $\inv_{L/K}\colon H^2(\Gal(L/K),L^\times)\cong\cyc{n}$ ...
\end{definition}
```

- `\label{}` — stable label, prefixed `def:` / `thm:` / `rem:` / `chap:`.
- `\lean{}` — the **fully-qualified** Lean name(s), comma-separated, in Mathlib-style
  object-named namespaces (`LocalField`, `SeparableClosure`, `groupCohomology`, `FiniteField`,
  `IsGalois`, …). **No umbrella namespace.**
- `\leanok` — marks nodes whose declarations **already exist upstream** (Mathlib or CFT_clean, e.g.
  `ClassFieldTheory.FormationModule`, `ClassFieldTheory.rec`, `groupCohomology.H1ofAutOnUnitsUnique`).
  They are reused, never redefined; every other `\lean{}` name is a name the scaffold must realise
  verbatim (with a `sorry` body until proved).
- `\uses{}` — the DAG edges. Dependencies needed to *state* a node sit in the statement; extra
  dependencies needed only by the proof sit in a `\uses{}` inside the `proof` environment. Both
  count as edges for scheduling proof tasks.
