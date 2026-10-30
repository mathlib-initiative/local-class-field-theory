#!/usr/bin/env python3
"""Aggregator-completeness check for Local Class Field Theory.

The axiom-honesty sweep (scripts/axiom_sweep.lean) imports the single root module
`LocalClassFieldTheory` and inspects every decl reachable from it. For that sweep
to cover the whole project, **every content module under LocalClassFieldTheory/
must be in the transitive import closure of the root** (directly or via a
sub-aggregator). This also keeps the tree free of dead/unwired modules — the
Mathlib-aggregator discipline CFT_clean uses.

Exit 0 if every content module is reachable from the root import graph; exit 1
listing any module that is built (matched by the lakefile glob) but imported by
nothing — an orphan that would escape the honesty sweep.
"""
from __future__ import annotations

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ROOT_MODULE = "LocalClassFieldTheory"

sys.path.insert(0, os.path.join(ROOT, "dashboard"))
import generate  # noqa: E402

RE_IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z_][\w.]*)")


def module_to_path(mod: str) -> str:
    return os.path.join(ROOT, *mod.split(".")) + ".lean"


def imports_of(mod: str) -> list[str]:
    path = module_to_path(mod)
    if not os.path.isfile(path):
        return []
    out = []
    with open(path, encoding="utf-8") as fh:
        for line in generate.strip_comments(fh.read()):
            m = RE_IMPORT.match(line)
            if m and m.group(1).split(".")[0] == ROOT_MODULE:
                out.append(m.group(1))
    return out


def reachable_from_root() -> set[str]:
    seen: set[str] = set()
    stack = [ROOT_MODULE]
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        stack.extend(imports_of(mod))
    return seen


def all_content_modules() -> set[str]:
    mods = set()
    for path in generate.lean_files():
        mod = generate.module_name(path)
        if mod != ROOT_MODULE:  # the root itself need not import itself
            mods.add(mod)
    return mods


def main() -> int:
    reachable = reachable_from_root()
    orphans = sorted(all_content_modules() - reachable)
    if not orphans:
        print("aggregator OK: every content module is reachable from the root import")
        return 0
    print("AGGREGATOR FAIL: content modules not imported by the root (would escape the sweep):",
          file=sys.stderr)
    for m in orphans:
        print(f"  {m}", file=sys.stderr)
    print("Add each to the root aggregator (or a sub-aggregator it imports).", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
