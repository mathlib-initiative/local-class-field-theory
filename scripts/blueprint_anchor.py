#!/usr/bin/env python3
"""Blueprint-anchoring check (gate check 4) for Local Class Field Theory.

Blueprint-first sorry-scaffolding has one failure mode: *orphan scaffolding* — a
sorried declaration with no corresponding blueprint node, i.e. a hole nobody
designed. This check rejects it: **every declaration that still contains a `sorry`
must be named by a `\\lean{...}` entry in the blueprint** (`blueprint/src/*.tex`),
the standard leanblueprint convention tying a Lean decl to its statement node.

Decls with no sorry (fully proved, or pure signatures) are not required to be
anchored — only the open frontier is. If there are zero sorried decls the check
passes trivially, even before any blueprint exists.

Name matching is by *short* name (the identifier at the `theorem/def/...` site):
a sorried decl is anchored iff its short name equals, or is the final dotted
component of, some `\\lean{...}` entry. This is deliberately lenient about the
enclosing `namespace` prefix (which differs between the Lean site and the fully
qualified blueprint reference) so it never false-flags an anchored decl; a decl
whose name appears *nowhere* in the blueprint is a true orphan and fails. The
reviewer's statement-faithfulness pass covers the residual (same short name,
different namespace) case.

Exit 0 if every sorried decl is anchored (or there are none); exit 1 otherwise,
listing each orphan as `module::decl`.
"""
from __future__ import annotations

import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
BLUEPRINT_GLOBS = [
    os.path.join(ROOT, "blueprint", "src", "**", "*.tex"),
    os.path.join(ROOT, "blueprint", "*.tex"),
]

sys.path.insert(0, os.path.join(ROOT, "dashboard"))
import generate  # noqa: E402  (reuse strip_comments / RE_SORRY / RE_DECL / lean_files)

RE_LEAN = re.compile(r"\\lean\{([^}]*)\}")


def blueprint_lean_names() -> set[str]:
    """All names referenced by `\\lean{...}` in the blueprint, short + full forms."""
    names: set[str] = set()
    for pat in BLUEPRINT_GLOBS:
        for path in glob.glob(pat, recursive=True):
            with open(path, encoding="utf-8") as fh:
                for m in RE_LEAN.finditer(fh.read()):
                    for raw in m.group(1).split(","):
                        name = raw.strip()
                        if name:
                            names.add(name)
                            names.add(name.split(".")[-1])  # short form too
    return names


def sorried_decls() -> list[tuple[str, str]]:
    """(module, short-decl-name) for every decl whose body contains a sorry."""
    out: list[tuple[str, str]] = []
    for path in generate.lean_files():
        with open(path, encoding="utf-8") as fh:
            lines = generate.strip_comments(fh.read())
        mod = generate.module_name(path)
        seen: set[str] = set()
        for i, line in enumerate(lines):
            if generate.RE_SORRY.search(line):
                decl = generate.nearest_decl(lines, i)
                key = decl
                if key not in seen:
                    seen.add(key)
                    out.append((mod, decl))
    return out


def main() -> int:
    anchored = blueprint_lean_names()
    orphans: list[tuple[str, str]] = []
    for mod, decl in sorried_decls():
        short = decl.split(".")[-1]
        if decl in anchored or short in anchored:
            continue
        orphans.append((mod, decl))

    if not orphans:
        print("blueprint anchoring OK: every sorried decl maps to a \\lean{} node")
        return 0

    print("BLUEPRINT ANCHOR FAIL: sorried decls with no \\lean{} blueprint node:", file=sys.stderr)
    for mod, decl in orphans:
        print(f"  {mod}::{decl}", file=sys.stderr)
    print(
        "Add a blueprint node with \\lean{<decl>} for each, or remove the orphan "
        "scaffold. Every hole must be a designed node.",
        file=sys.stderr,
    )
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
