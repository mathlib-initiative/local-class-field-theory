#!/usr/bin/env python3
"""Technical-debt dashboard generator for local-class-field-theory.

Compact, stdlib-only. Run from the repo root (or anywhere):

    python3 dashboard/generate.py

Walks every `.lean` under the repo (the root `LocalClassFieldTheory.lean` and the
`LocalClassFieldTheory/` tree), strips comments, counts the debt markers below per
module and in total, and regenerates `dashboard/SUMMARY.md` (+ a self-contained
`dashboard/index.html`). This is the *single live tracker*: never hand-copy a number
it produces into `TechDebt.md`.

Debt taxonomy (marker -> detection -> severity):

  sorry        : word `sorry` / `admit` / `sorryAx`                    CRITICAL (frontier)
  respectT     : `set_option backward.isDefEq.respectTransparency[.*] false`  MEDIUM (headline)
  maxHeartbeats: `set_option [synthInstance.]maxHeartbeats`            LOW-MED
  maxRecDepth  : `set_option [synthInstance.]maxRecDepth`              LOW-MED
  set_option   : any other `set_option ... in`                        LOW
  erw          : each rewrite inside `erw [ ... ]` (counted per rewrite)  LOW
  native_decide: word `native_decide`                                 LOW
  seam         : `@[implicit_reducible]`, `attribute [local implicit_reducible]`,
                 `attribute [local instance]`, `local irreducible`    LOW (often the cure)
  change       : word `change` / `convert`                            SOFT (not strict debt)

Strict total = respectT + maxHeartbeats + maxRecDepth + set_option + erw
             + native_decide + seam.  `change`/`convert` are soft (excluded).
Sorries are the proof frontier and are reported as their own first-class metric.

`respectTransparency` flags are split removable vs justified via
`dashboard/annotations.json` (keyed `module::marker::decl` -> {removable, cause, note}):
an item annotated `removable:false` with a `cause` is justified debt (e.g. Mathlib
itself guards the identical carrier), kept visible in source but moved out of the
removable count.
"""

from __future__ import annotations

import datetime
import html
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ANNOTATIONS = os.path.join(HERE, "annotations.json")
SUMMARY = os.path.join(HERE, "SUMMARY.md")
INDEX = os.path.join(HERE, "index.html")

# --- marker regexes (applied to comment-stripped source) ---------------------
RE_SORRY = re.compile(r"\b(sorry|admit|sorryAx)\b")
RE_RESPECTT = re.compile(
    r"set_option\s+backward\.isDefEq\.respectTransparency(?:\.\w+)?\s+false"
)
RE_MAXHB = re.compile(r"set_option\s+(?:\w+\.)*maxHeartbeats\b")
RE_MAXREC = re.compile(r"set_option\s+(?:\w+\.)*maxRecDepth\b")
RE_SETOPT = re.compile(r"set_option\s+([\w.]+)")
RE_ERW = re.compile(r"\berw\s*\[")
RE_NATIVE = re.compile(r"\bnative_decide\b")
RE_SEAM = re.compile(
    r"@\[\s*implicit_reducible"
    r"|attribute\s*\[\s*local\s+implicit_reducible"
    r"|attribute\s*\[\s*local\s+instance"
    r"|local\s+irreducible"
)
RE_CHANGE = re.compile(r"\b(change|convert)\b")

# declaration keywords, to attribute a marker to the nearest preceding decl name
RE_DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:public\s+|private\s+|protected\s+|noncomputable\s+|scoped\s+|local\s+)*"
    r"(theorem|lemma|def|instance|abbrev|structure|class|inductive|example)\b"
    r"\s+([A-Za-z_][A-Za-z0-9_'.]*)?"
)

# strict-debt classes, in the order they appear in the totals table
STRICT_CLASSES = [
    ("respectTransparency", "medium"),
    ("maxHeartbeats", "low"),
    ("maxRecDepth", "low"),
    ("set_option (other)", "low"),
    ("erw", "low"),
    ("native_decide", "low"),
    ("seam", "low"),
]


def strip_comments(src: str) -> list[str]:
    """Return source as a list of lines with comments blanked (line numbers preserved).

    Handles `--` line comments and `/- ... -/` block comments (nested). Blanks the
    commented spans with spaces so column/line positions are unchanged.
    """
    out = []
    depth = 0  # block-comment nesting depth
    for line in src.splitlines():
        buf = []
        i, n = 0, len(line)
        while i < n:
            two = line[i : i + 2]
            if depth > 0:
                if two == "-/":
                    depth -= 1
                    buf.append("  ")
                    i += 2
                elif two == "/-":
                    depth += 1
                    buf.append("  ")
                    i += 2
                else:
                    buf.append(" ")
                    i += 1
            else:
                if two == "/-":
                    depth += 1
                    buf.append("  ")
                    i += 2
                elif two == "--":
                    buf.append(" " * (n - i))  # rest of line is a comment
                    break
                else:
                    buf.append(line[i])
                    i += 1
        out.append("".join(buf))
    return out


def nearest_decl(lines: list[str], idx: int) -> str:
    """Name of the declaration the line `idx` belongs to (best-effort)."""
    for j in range(idx, -1, -1):
        m = RE_DECL.match(lines[j])
        if m:
            return m.group(2) or "<anonymous>"
    return "<file>"


def count_erw_rewrites(line: str) -> int:
    """Number of rewrites in each `erw [ ... ]` on a line (top-level commas + 1)."""
    total = 0
    for m in RE_ERW.finditer(line):
        i = m.end()  # just past the '['
        depth = 1
        rewrites = 1
        while i < len(line) and depth > 0:
            c = line[i]
            if c in "[(":
                depth += 1
            elif c in "])":
                depth -= 1
            elif c == "," and depth == 1:
                rewrites += 1
            i += 1
        total += rewrites
    return total


def module_name(path: str) -> str:
    rel = os.path.relpath(path, ROOT)
    return rel[:-5].replace(os.sep, ".") if rel.endswith(".lean") else rel


def lean_files() -> list[str]:
    files = []
    root_mod = os.path.join(ROOT, "LocalClassFieldTheory.lean")
    if os.path.isfile(root_mod):
        files.append(root_mod)
    tree = os.path.join(ROOT, "LocalClassFieldTheory")
    for dirpath, dirnames, filenames in os.walk(tree):
        dirnames[:] = [d for d in dirnames if d != ".lake"]
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                files.append(os.path.join(dirpath, fn))
    return sorted(files)


def load_annotations() -> dict:
    if not os.path.isfile(ANNOTATIONS):
        return {}
    with open(ANNOTATIONS, encoding="utf-8") as fh:
        data = json.load(fh)
    return data.get("items", data) if isinstance(data, dict) else {}


def scan_file(path: str, ann: dict) -> dict:
    mod = module_name(path)
    with open(path, encoding="utf-8") as fh:
        lines = strip_comments(fh.read())

    counts = {name: 0 for name, _ in STRICT_CLASSES}
    counts["sorry"] = 0
    counts["change (soft)"] = 0
    files_flagged = set()
    # respectTransparency items, each classified removable vs justified
    rt_removable = 0
    rt_justified = 0

    for idx, line in enumerate(lines):
        if not line.strip():
            continue
        counts["sorry"] += len(RE_SORRY.findall(line))

        for m in RE_RESPECTT.finditer(line):
            counts["respectTransparency"] += 1
            decl = nearest_decl(lines, idx)
            key = f"{mod}::respectTransparency::{decl}"
            item = ann.get(key)
            if item and item.get("removable") is False and item.get("cause"):
                rt_justified += 1
            else:
                rt_removable += 1

        counts["maxHeartbeats"] += len(RE_MAXHB.findall(line))
        counts["maxRecDepth"] += len(RE_MAXREC.findall(line))
        # "other" set_option: a set_option not already counted above
        for m in RE_SETOPT.finditer(line):
            opt = m.group(1)
            if "respectTransparency" in opt or "maxHeartbeats" in opt or "maxRecDepth" in opt:
                continue
            counts["set_option (other)"] += 1

        counts["erw"] += count_erw_rewrites(line)
        counts["native_decide"] += len(RE_NATIVE.findall(line))
        counts["seam"] += len(RE_SEAM.findall(line))
        counts["change (soft)"] += len(RE_CHANGE.findall(line))

    return {
        "module": mod,
        "counts": counts,
        "rt_removable": rt_removable,
        "rt_justified": rt_justified,
    }


def git_hash() -> str:
    try:
        out = subprocess.run(
            ["git", "-C", ROOT, "rev-parse", "--short", "HEAD"],
            capture_output=True, text=True, timeout=10,
        )
        if out.returncode == 0:
            return out.stdout.strip()
    except Exception:
        pass
    return "unknown"


def md_table(header: list[str], rows: list[list], aligns: list[str]) -> str:
    sep = []
    for a in aligns:
        if a == "r":
            sep.append("---:")
        elif a == "c":
            sep.append(":---:")
        else:
            sep.append("---")
    lines = ["| " + " | ".join(header) + " |", "|" + "|".join(sep) + "|"]
    for row in rows:
        lines.append("| " + " | ".join(str(c) for c in row) + " |")
    return "\n".join(lines)


def build(scans: list[dict]) -> dict:
    totals = {name: 0 for name, _ in STRICT_CLASSES}
    totals["sorry"] = 0
    totals["change (soft)"] = 0
    files_with = {k: 0 for k in totals}
    rt_removable = rt_justified = 0

    for s in scans:
        c = s["counts"]
        for k in totals:
            totals[k] += c[k]
            if c[k] > 0:
                files_with[k] += 1
        rt_removable += s["rt_removable"]
        rt_justified += s["rt_justified"]

    strict_total = sum(totals[name] for name, _ in STRICT_CLASSES)
    return {
        "totals": totals,
        "files_with": files_with,
        "strict_total": strict_total,
        "rt_removable": rt_removable,
        "rt_justified": rt_justified,
    }


def render_summary(scans: list[dict], agg: dict) -> str:
    # SUMMARY.md must be a DETERMINISTIC function of the source tree: the gate's freshness
    # check (git diff --quiet) compares a fresh regeneration against the committed copy, so any
    # volatile value (date, HEAD hash) would make it perpetually "stale" — the very commit that
    # records SUMMARY.md changes the hash SUMMARY.md would embed. Volatile provenance (date) lives
    # only in the gitignored dashboard/index.html twin.
    t = agg["totals"]
    fw = agg["files_with"]

    parts = []
    parts.append("# Technical debt — live summary")
    parts.append("")
    parts.append(
        "Generated by `python3 dashboard/generate.py` · interactive view (with timestamp): "
        "`dashboard/index.html` (self-contained — open in a browser) · playbook, log & "
        "Mathlib TODOs: [`TechDebt.md`](../TechDebt.md)"
    )
    parts.append("")
    parts.append(
        "> This file is **generated** by `python3 dashboard/generate.py`; it is the single "
        "live tracker. Do not hand-edit it, and never hand-copy a number from it into "
        "`TechDebt.md`."
    )
    parts.append("")

    # --- proof frontier (sorry census) ---
    parts.append("## Proof frontier (sorry census)")
    parts.append("")
    sorry_files = sorted(
        ((s["module"], s["counts"]["sorry"]) for s in scans if s["counts"]["sorry"] > 0),
        key=lambda r: (-r[1], r[0]),
    )
    parts.append(
        f"**{t['sorry']}** sorries across **{len(sorry_files)}** files. The census is "
        f"monotone non-increasing: the gate rejects any change that raises it."
    )
    parts.append("")
    if sorry_files:
        parts.append(md_table(["module", "sorries"], sorry_files, ["l", "r"]))
    else:
        parts.append("_No sorries — frontier closed._")
    parts.append("")

    # --- totals ---
    parts.append("## Totals")
    parts.append("")
    rows = []
    for name, sev in STRICT_CLASSES:
        rows.append([name, t[name], fw[name]])
    rows.append(["**total (strict)**", f"**{agg['strict_total']}**",
                 f"**{sum(1 for s in scans if any(s['counts'][n] for n, _ in STRICT_CLASSES))}**"])
    rows.append(["change *(soft)*", t["change (soft)"], fw["change (soft)"]])
    parts.append(md_table(["class", "open", "files"], rows, ["l", "r", "r"]))
    parts.append("")
    med = sum(t[n] for n, sev in STRICT_CLASSES if sev == "medium")
    low = sum(t[n] for n, sev in STRICT_CLASSES if sev == "low")
    parts.append(f"Severity: {med} medium · {low} low · {t['change (soft)']} soft")
    parts.append("")
    parts.append(
        "*soft = recommended cleanup, not strict debt (`change`/`convert` restate a goal up "
        "to defeq); excluded from the strict total.*"
    )
    parts.append("")

    # --- respectTransparency split ---
    parts.append("### respectTransparency — removable vs. justified")
    parts.append("")
    parts.append(
        "A `respectTransparency` flag is **removable** debt by default. It becomes **justified** "
        "only when `dashboard/annotations.json` records `removable:false` with a `cause` — e.g. "
        "Mathlib itself guards the identical carrier with the same flag (upstream-mirrored), or "
        "the seam is intrinsic (a `DEFAULT-FAIL` no reducibility lever can clear). Justified "
        "flags stay visible in source but are moved out of the removable count."
    )
    parts.append("")
    parts.append(md_table(
        ["respectTransparency", "flags"],
        [
            ["strict total (in source)", t["respectTransparency"]],
            ["— justified (not removable)", agg["rt_justified"]],
            ["— **removable** (open to honest removal)", f"**{agg['rt_removable']}**"],
        ],
        ["l", "r"],
    ))
    parts.append("")

    # --- per-module table ---
    parts.append("## Per module")
    parts.append("")
    active = [s for s in scans
              if s["counts"]["sorry"] or any(s["counts"][n] for n, _ in STRICT_CLASSES)
              or s["counts"]["change (soft)"]]
    if active:
        rows = []
        for s in sorted(active, key=lambda s: s["module"]):
            c = s["counts"]
            other = c["maxHeartbeats"] + c["maxRecDepth"] + c["set_option (other)"]
            misc = c["native_decide"] + c["seam"]
            rows.append([
                s["module"], c["sorry"], c["respectTransparency"],
                other, c["erw"], misc, c["change (soft)"],
            ])
        parts.append(md_table(
            ["module", "sorry", "respectT", "set_opt", "erw", "misc", "change"],
            rows, ["l", "r", "r", "r", "r", "r", "r"],
        ))
    else:
        parts.append(
            "_No debt markers in any module — all-zero baseline. Every count stays zero until "
            "the swarm lands content; the gate enforces monotone-non-increasing sorries and a "
            "non-rising strict total._"
        )
    parts.append("")
    parts.append(f"_Scanned {len(scans)} module(s)._")
    parts.append("")
    return "\n".join(parts)


def render_index(scans: list[dict], agg: dict) -> str:
    today = datetime.date.today().isoformat()
    t = agg["totals"]
    rows = "".join(
        f"<tr><td>{html.escape(name)}</td><td class=n>{t[name]}</td></tr>"
        for name, _ in STRICT_CLASSES
    )
    mod_rows = ""
    for s in sorted(scans, key=lambda s: s["module"]):
        c = s["counts"]
        if not (c["sorry"] or any(c[n] for n, _ in STRICT_CLASSES) or c["change (soft)"]):
            continue
        other = c["maxHeartbeats"] + c["maxRecDepth"] + c["set_option (other)"]
        misc = c["native_decide"] + c["seam"]
        mod_rows += (
            f"<tr><td>{html.escape(s['module'])}</td>"
            f"<td class=n>{c['sorry']}</td><td class=n>{c['respectTransparency']}</td>"
            f"<td class=n>{other}</td><td class=n>{c['erw']}</td>"
            f"<td class=n>{misc}</td><td class=n>{c['change (soft)']}</td></tr>"
        )
    if not mod_rows:
        mod_rows = '<tr><td colspan=7 class=z>all-zero baseline — no debt markers</td></tr>'
    return f"""<!doctype html>
<meta charset=utf-8>
<title>local-CFT technical debt</title>
<style>
 :root {{ color-scheme: light dark; }}
 body {{ font: 15px/1.5 system-ui, sans-serif; max-width: 60rem; margin: 2rem auto; padding: 0 1rem; }}
 h1 {{ font-size: 1.4rem; }} .sub {{ opacity: .7; font-size: .9rem; }}
 table {{ border-collapse: collapse; margin: 1rem 0; width: 100%; }}
 th, td {{ border: 1px solid #8884; padding: .3rem .6rem; text-align: left; }}
 td.n {{ text-align: right; font-variant-numeric: tabular-nums; }}
 td.z {{ text-align: center; opacity: .6; }}
 .big {{ font-size: 2rem; font-weight: 700; }}
</style>
<h1>local-class-field-theory — technical debt</h1>
<p class=sub>Generated {today} · <code>python3 dashboard/generate.py</code> · the live tracker is
<code>dashboard/SUMMARY.md</code>; this page is its twin.</p>
<p>Proof frontier: <span class=big>{t['sorry']}</span> sorries &nbsp;·&nbsp;
   strict debt: <span class=big>{agg['strict_total']}</span> &nbsp;·&nbsp;
   removable respectTransparency: <span class=big>{agg['rt_removable']}</span></p>
<h2>Totals</h2>
<table><tr><th>class</th><th>open</th></tr>{rows}</table>
<h2>Per module</h2>
<table><tr><th>module</th><th>sorry</th><th>respectT</th><th>set_opt</th><th>erw</th>
<th>misc</th><th>change</th></tr>{mod_rows}</table>
"""


def main() -> int:
    ann = load_annotations()
    files = lean_files()
    scans = [scan_file(p, ann) for p in files]
    agg = build(scans)

    with open(SUMMARY, "w", encoding="utf-8") as fh:
        fh.write(render_summary(scans, agg))
    with open(INDEX, "w", encoding="utf-8") as fh:
        fh.write(render_index(scans, agg))

    print(f"scanned {len(files)} file(s)")
    print(f"  sorries        : {agg['totals']['sorry']}")
    print(f"  strict debt    : {agg['strict_total']}")
    print(f"  respectT (rm/just): {agg['rt_removable']}/{agg['rt_justified']}")
    print(f"wrote {os.path.relpath(SUMMARY, ROOT)} and {os.path.relpath(INDEX, ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
