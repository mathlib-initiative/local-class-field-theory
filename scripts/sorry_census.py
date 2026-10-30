#!/usr/bin/env python3
"""Sorry census for Local Class Field Theory — the gate's proof-frontier authority.

This is the single authority for the *sorry* count the gate ratchets on. To make
drift between this and the dashboard impossible, it reuses the dashboard's own
comment-stripper and sorry regex (`dashboard/generate.py`); the gate additionally
cross-checks that `generate.py`'s reported sorry total equals this one, so the two
can never silently disagree.

Blueprint-first discipline: a `sorry` is an *honest, blueprint-anchored* hole — the
scaffold of a statement whose proof is not yet filled. The census is the shrinking
frontier. The gate enforces `current <= baseline` (scripts/.sorry-baseline):

  * a SCAFFOLD task lands anchored sorries and raises the baseline to match (every
    new sorry must be blueprint-anchored — the gate's anchor check enforces that);
  * a PROOF task removes sorries and ratchets the baseline DOWN to the new count
    (`--set-baseline`), so the frontier can only fall.

Usage:
  sorry_census.py                      # print per-module counts + `total N sorries`
  sorry_census.py --total              # print just the integer total
  sorry_census.py --list               # per-module counts only
  sorry_census.py --check              # exit 1 if total > baseline (the gate uses this)
  sorry_census.py --set-baseline       # write current total to the baseline file (ratchet)
  sorry_census.py --baseline PATH      # override the baseline file
"""
from __future__ import annotations

import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
BASELINE_DEFAULT = os.path.join(HERE, ".sorry-baseline")

# Reuse the dashboard's stripper + regex + file-walk so the census CANNOT drift
# from the dashboard. The gate asserts the two totals are equal as a mechanical
# guard, which is only meaningful because they share this code.
sys.path.insert(0, os.path.join(ROOT, "dashboard"))
import generate  # noqa: E402  (dashboard/generate.py)


def per_module() -> list[tuple[str, int]]:
    rows: list[tuple[str, int]] = []
    for path in generate.lean_files():
        with open(path, encoding="utf-8") as fh:
            lines = generate.strip_comments(fh.read())
        n = sum(len(generate.RE_SORRY.findall(line)) for line in lines)
        rows.append((generate.module_name(path), n))
    return rows


def total() -> int:
    return sum(n for _, n in per_module())


def read_baseline(path: str) -> int:
    try:
        with open(path, encoding="utf-8") as fh:
            return int(fh.read().strip() or "0")
    except FileNotFoundError:
        return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--total", action="store_true", help="print just the integer total")
    ap.add_argument("--list", action="store_true", help="print per-module counts only")
    ap.add_argument("--check", action="store_true", help="exit 1 if total > baseline")
    ap.add_argument("--set-baseline", action="store_true", help="write current total to baseline")
    ap.add_argument("--baseline", default=BASELINE_DEFAULT)
    args = ap.parse_args()

    rows = per_module()
    tot = sum(n for _, n in rows)

    if args.total:
        print(tot)
        return 0

    if args.set_baseline:
        with open(args.baseline, "w", encoding="utf-8") as fh:
            fh.write(f"{tot}\n")
        print(f"baseline set to {tot} ({os.path.relpath(args.baseline, ROOT)})")
        return 0

    if not args.check or args.list:
        for mod, n in rows:
            if n:
                print(f"  {n:>4}  {mod}")

    if args.list:
        print(f"total {tot} sorries")
        return 0

    if args.check:
        base = read_baseline(args.baseline)
        if tot > base:
            print(
                f"SORRY CENSUS FAIL: {tot} sorries > baseline {base} "
                f"(the frontier may only shrink; raise the baseline only by landing "
                f"blueprint-anchored scaffold).",
                file=sys.stderr,
            )
            return 1
        print(f"sorry census OK: {tot} <= baseline {base}")
        return 0

    print(f"total {tot} sorries")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
