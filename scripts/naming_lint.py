#!/usr/bin/env python3
"""Naming lint (gate check 5) for Local Class Field Theory.

Upstream-ready-from-day-one (Edison): "there shouldn't be a root namespace —
everything follows Mathlib's naming convention." Mathlib has no project umbrella
namespace; declarations live in namespaces named for the mathematical object
(`LocalField`, `Valued`, `Gal`, ...), so a file could be PR'd upstream by moving
it. This lint makes that enforceable:

  HARD FAIL (blocks merge):
    * any `namespace LocalClassFieldTheory[...]` — the project-umbrella namespace
    * any `open LocalClassFieldTheory[...]`
    * any declaration fully qualified under `LocalClassFieldTheory.` at its site

The Mathlib *standard linter set* (`weak.linter.mathlibStandardSet = true` in
lakefile.toml) runs during `lake build`; its findings are surfaced by the gate
from the build log as tracked debt (not a hard fail here) — this lint owns only
the decisive, mechanical umbrella-namespace rule.

Exit 0 if clean; exit 1 listing each violation as `module:line: <text>`.
"""
from __future__ import annotations

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

sys.path.insert(0, os.path.join(ROOT, "dashboard"))
import generate  # noqa: E402

UMBRELLA = "LocalClassFieldTheory"
RE_NAMESPACE = re.compile(rf"^\s*namespace\s+{UMBRELLA}(?:\.|$|\s)")
RE_OPEN = re.compile(rf"^\s*open\s+(?:\w+\s+)*{UMBRELLA}(?:\.|$|\s)")
# A decl written with the umbrella already baked into its qualified name.
RE_DECL_UMBRELLA = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:public\s+|private\s+|protected\s+|noncomputable\s+|scoped\s+|local\s+)*"
    r"(?:theorem|lemma|def|instance|abbrev|structure|class|inductive)\s+"
    rf"{UMBRELLA}\."
)


def main() -> int:
    violations: list[str] = []
    for path in generate.lean_files():
        # The root re-export module `LocalClassFieldTheory.lean` is import-only and
        # declares nothing; skip it (it is not an umbrella *namespace*).
        if os.path.abspath(path) == os.path.join(ROOT, "LocalClassFieldTheory.lean"):
            continue
        with open(path, encoding="utf-8") as fh:
            lines = generate.strip_comments(fh.read())
        mod = generate.module_name(path)
        for i, line in enumerate(lines, start=1):
            if RE_NAMESPACE.match(line):
                violations.append(f"{mod}:{line_at(path, i)}: namespace {UMBRELLA} (umbrella)")
            elif RE_OPEN.match(line):
                violations.append(f"{mod}:{line_at(path, i)}: open {UMBRELLA} (umbrella)")
            elif RE_DECL_UMBRELLA.match(line):
                violations.append(f"{mod}:{line_at(path, i)}: decl qualified under {UMBRELLA}.")

    if not violations:
        print("naming lint OK: no umbrella namespace; Mathlib-style naming")
        return 0

    print("NAMING LINT FAIL: project-umbrella namespace is forbidden:", file=sys.stderr)
    for v in violations:
        print(f"  {v}", file=sys.stderr)
    print(
        "Declare content in Mathlib-style namespaces named for the object "
        "(LocalField, Valued, ...), never under a project umbrella.",
        file=sys.stderr,
    )
    return 1


# line numbers are already 1-based from enumerate; this indirection keeps the
# message format stable if the walk ever moves to stripped/original offset maps.
def line_at(_path: str, i: int) -> int:
    return i


if __name__ == "__main__":
    raise SystemExit(main())
