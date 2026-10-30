# Blueprint — Local Class Field Theory

The mathematical spine lives here as a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
dependency graph: each definition/theorem is a node tagged `\lean{<decl>}` (the Lean declaration it
corresponds to) and `\uses{<labels>}` (its blueprint dependencies). The Lean scaffold under
`LocalClassFieldTheory/` mirrors the graph one-to-one; the **gate requires every sorried decl to be
named by a `\lean{}` node** (`scripts/blueprint_anchor.py`) — no orphan scaffolding.

- `src/content.tex` — the node graph (the NSW cohomological route). **Authored by the swarm**
  (first task), filled out node-by-node as the scaffold lands.
- The first blueprint task also sets up the rest of the standard leanblueprint project (`web.tex`,
  `print.tex`, `macros/`, `leanblueprint` config) so the HTML/PDF graph builds; the **gate** itself
  only needs the `\lean{}` nodes in the `.tex` sources, not a built web page.

Convention (matches CFT_clean):
```latex
\begin{theorem}[Local invariant map, unramified]
  \label{thm:inv-unramified}
  \lean{LocalField.invUnramified}
  \uses{def:layer-cohomology, thm:units-cohomologically-trivial}
  For a finite unramified $L/K$, $\hat H^2(\mathrm{Gal}(L/K), L^\times) \cong \tfrac1n\mathbb Z/\mathbb Z$.
\end{theorem}
```
