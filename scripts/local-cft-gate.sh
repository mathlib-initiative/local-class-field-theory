#!/usr/bin/env bash
# Local Class Field Theory — the blueprint-first sorry-scaffolding gate.
#
# Runs as both the per-contribution gate (validation_commands) and the pre-merge
# gate (pre_merge_validation_commands). Progress is the MONOTONE FALL of the sorry
# frontier, NOT a hard zero — but every hole must be honest. The five checks:
#
#   (1) lake build green                    — the scaffold typechecks; sorries are well-typed holes
#   (2) sorry census <= baseline            — the frontier may only shrink (scripts/.sorry-baseline)
#   (2b) dashboard fresh + census agrees    — dashboard/SUMMARY.md regenerated & committed; its sorry
#                                             total equals the census (mechanical anti-drift guard)
#   (3) axiom honesty                       — kernel #print-axioms sweep: every project decl uses only
#                                             {propext, Classical.choice, Quot.sound, sorryAx}; this
#                                             catches a sneaked `axiom` AND `native_decide`
#   (4) blueprint-anchored                  — every sorried decl maps to a \lean{} blueprint node
#   (5) naming lint                         — no project-umbrella namespace (Mathlib-style naming)
#
# A green build is necessary, NOT sufficient: (2b)+(3)+(4) are the honesty guard that
# "green scaffold" is not the same as "honest progress" (statement rot, hidden holes).
set -uo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(dirname -- "$SCRIPT_DIR")"
cd "$ROOT"

PY="${PYTHON:-python3}"
fail() { echo "LOCAL-CFT GATE FAIL — $1" >&2; exit 1; }
step() { echo; echo "=== $1 ==="; }

# --- (1) lake build green --------------------------------------------------------------------------
step "(1) lake build"
BUILD_LOG="$(mktemp)"
if ! lake build 2>&1 | tee "$BUILD_LOG"; then
  fail "lake build returned non-zero (see errors above)"
fi
if grep -qE '^error:' "$BUILD_LOG"; then
  fail "lake build emitted errors"
fi
echo "build: green"

# --- (2) sorry census ratchet ----------------------------------------------------------------------
step "(2) sorry census (<= baseline)"
"$PY" scripts/sorry_census.py --check || fail "sorry frontier rose above the baseline"

# --- (2b) dashboard freshness + census cross-check -------------------------------------------------
step "(2b) dashboard fresh + census agreement"
GEN_OUT="$("$PY" dashboard/generate.py)" || fail "dashboard/generate.py errored"
echo "$GEN_OUT"
DASH_SORRIES="$(printf '%s\n' "$GEN_OUT" | sed -n 's/^[[:space:]]*sorries[[:space:]]*:[[:space:]]*\([0-9][0-9]*\).*/\1/p' | head -1)"
CENSUS_SORRIES="$("$PY" scripts/sorry_census.py --total)"
if [[ -z "$DASH_SORRIES" ]]; then fail "could not parse dashboard sorry total"; fi
if [[ "$DASH_SORRIES" != "$CENSUS_SORRIES" ]]; then
  fail "census drift: dashboard says $DASH_SORRIES sorries, sorry_census says $CENSUS_SORRIES"
fi
# The dashboard must be regenerated and committed with the contribution (debt rides every PR).
if ! git diff --quiet -- dashboard/SUMMARY.md 2>/dev/null; then
  fail "dashboard/SUMMARY.md is stale — run 'python3 dashboard/generate.py' and commit it"
fi
echo "dashboard: fresh; census agrees ($CENSUS_SORRIES sorries)"

# --- (2c) aggregator completeness ------------------------------------------------------------------
step "(2c) aggregator completeness (every module reachable from the root)"
"$PY" scripts/aggregator_check.py || fail "a content module is not imported by the root (would escape the sweep)"

# --- (3) axiom honesty sweep -----------------------------------------------------------------------
step "(3) axiom honesty (kernel #print-axioms sweep)"
# Defense-in-depth grep bans on comment-stripped source (the sweep is the real check;
# these catch the obvious before a slow Lean run and document intent).
BANNED="$("$PY" - <<'PY'
import os, re, sys
sys.path.insert(0, "dashboard")
import generate
bad = []
root_mod = os.path.join(generate.ROOT, "LocalClassFieldTheory.lean")
for p in generate.lean_files():
    if os.path.abspath(p) == root_mod:
        continue
    with open(p, encoding="utf-8") as fh:
        for i, line in enumerate(generate.strip_comments(fh.read()), 1):
            s = line.strip()
            m = re.match(r"(axiom|unsafe)\s", s)
            if m:
                bad.append(f"{generate.module_name(p)}:{i}: raw {m.group(1)}")
            elif s.startswith("@[implemented_by"):
                bad.append(f"{generate.module_name(p)}:{i}: @[implemented_by]")
            elif re.search(r"\bnative_decide\b", s):
                # Fast-fail; the kernel sweep below also catches it (Lean.ofReduceBool), but a
                # textual hit gives a clearer, earlier error than a slow Lean run.
                bad.append(f"{generate.module_name(p)}:{i}: native_decide (banned — taints #print axioms)")
for b in bad:
    print(b)
PY
)"
if [[ -n "$BANNED" ]]; then
  echo "$BANNED" >&2
  fail "banned honesty-hole construct (raw axiom / unsafe / implemented_by / native_decide)"
fi
# The real check: kernel-level axiom sweep (scripts/axiom_sweep.lean). INVOCATION is
# confirmed by the axiom-sweep driver's own contract; see scripts/axiom_sweep.lean header.
if [[ -f scripts/axiom_sweep.lean ]]; then
  lake env lean --run scripts/axiom_sweep.lean || fail "axiom sweep found a non-whitelist axiom"
else
  fail "scripts/axiom_sweep.lean missing (the honesty sweep is mandatory)"
fi

# --- (4) blueprint-anchored ------------------------------------------------------------------------
step "(4) blueprint anchoring"
"$PY" scripts/blueprint_anchor.py || fail "orphan scaffolding (sorried decl with no blueprint node)"

# --- (5) naming lint -------------------------------------------------------------------------------
step "(5) naming lint (no umbrella namespace)"
"$PY" scripts/naming_lint.py || fail "umbrella-namespace naming violation"
# Surface Mathlib standard-linter findings as tracked debt (not a hard fail here). Count ONLY notices
# on THIS repo's own modules: the build log also replays the CFT dependency's warnings (`CFT/...`),
# which are CFT_clean's debt (tracked in its own ledger), not ours. A warning line is
# `warning: <path>:<line>:<col>: …`; ours reference the root `LocalClassFieldTheory.lean` or the
# `LocalClassFieldTheory/` tree. (The dashboard is the authoritative tracker and scans only our source.)
LINTS="$(grep -cE '^warning: LocalClassFieldTheory(\.lean|/)' "$BUILD_LOG" 2>/dev/null || true)"
echo "local-cft standard-linter notices (own modules): ${LINTS:-0} (tracked debt; see TechDebt.md)"

rm -f "$BUILD_LOG"
echo
echo "LOCAL-CFT GATE PASS"
