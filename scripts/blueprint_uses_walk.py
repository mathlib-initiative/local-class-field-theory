#!/usr/bin/env python3
r"""Whole-blueprint `\uses{}` walk for Local Class Field Theory (a review tool, NOT a gate check).

The PDF build checks that every `\uses{}` label *exists*; nothing else checks that the edges are
the *right* ones. This script reads the edges off the Lean proof terms (TechDebt.md Part II,
*Auditing a node's `\uses{}` against its Lean proof*, *The whole blueprint in one probe*):

1. Parse `blueprint/src/content.tex` into `label -> (\lean{}, statement \uses, proof \uses)`
   (a `proof` environment belongs to the statement environment right before it, or to the label
   of its `\proves{}`). Check that every `\uses{}` label is defined and that the graph is acyclic.
2. Write a plain (non-`module`) Lean probe that imports the root `LocalClassFieldTheory` to a
   temporary directory and run it with `lake env lean` (plus the lakefile's `[leanOptions]`) from
   the repository root. A plain probe sees every theorem body; a `module` probe would see only the
   exported interface. Under `withoutExporting` it dumps, for every constant of a project module,
   the constants that its type and its value mention (kernel environment `env.checked`,
   `value? (allowOpaque := true)`, so theorem bodies are included). One run takes a few seconds.
3. Walk and classify (pure Python over the dump).

Owner mapping (both walks): strip `_private.<module>.0.`, cut the name at its first internal
component (`_proof_3`, `_simp_1`, ...), then take the longest dotted prefix that some `\lean{}`
entry names (so `X.eq_1`, `X.congr_simp` and `X.instFoo` belong to the node of `X`).

**Reviewer walk** (default; reproduces the Part II probe and its baseline counts). For every
`\lean{}` name `d` of node `N`, collect the project constants that `d` mentions, recursing only
into the names that extend `d` (`d._proof_1`, `d.match_1`, ...). Each hit is classified against
`N` as `same-node`, `direct` (in `N`'s statement or proof `\uses`), `reachable-only` (in the
transitive closure), `unreachable` or `unanchored` (no node anchors its owner).

The reviewer walk does not look inside unanchored helpers, nor inside `_private` auxiliaries
(an importing probe sees those as constants of another module, so the Part II recursion into
"same-file internal names" never fires; they are counted as same-node hits).

**Deep walk** (`--deep`; a superset). Walks *every* project constant that maps to a node (the
`\lean{}` names, their auxiliaries, `X.eq_1`, instances in a decl's namespace, ...), recurses
through unanchored project helpers and their auxiliaries (their dependencies count for every
anchored user) and through the auxiliaries of other declarations, and also classifies the
upstream (Mathlib / CFT_clean) constants that the blueprint anchors.

For a real pair the report suggests where the edge goes: the statement `\uses` if a carrier
occurs in a declaration's type or in a definition's body (or the node has no proof environment),
the proof `\uses` otherwise.

**Aux-cache artifacts.** Lean shares a `_proof_i` / `_simp_i` / `match_i` auxiliary between the
declarations of a module that need it, so `Y` can "use" `X._proof_3` without depending on `X`. An
unreachable pair whose every carrier is such a foreign auxiliary (or, in the deep walk, is reached
only through one) is reported as an artifact, not as a missing edge. A pair carried by a
declaration (an instance, a lemma, a def) is real. For every unreachable pair the script also tests
the reverse path: if the target node already reaches the source node, the missing edge would close
a cycle (an *inverted anchor*): the carrier must move to an earlier node instead.

Exit status: 0 iff every `\uses` label is defined, the graph is acyclic, every `\lean{}` name is
a constant of the environment and is listed by one node only, and no non-artifact unreachable
pair remains (in the walks that ran); 1 otherwise; 2 on a parse, probe or usage error.

Usage (from anywhere; the script finds the repository root itself):
  python3 scripts/blueprint_uses_walk.py              # reviewer walk
  python3 scripts/blueprint_uses_walk.py --deep       # reviewer walk + deep walk
  python3 scripts/blueprint_uses_walk.py --decl LocalField.inv   # per-declaration hits
  python3 scripts/blueprint_uses_walk.py --dump /tmp/walk.txt    # keep the raw probe output
  python3 scripts/blueprint_uses_walk.py --from-dump /tmp/walk.txt  # re-classify, no Lean run

`--from-dump` is only sound while the Lean side is unchanged (e.g. while editing `content.tex`).
The project must be built (`lake build`) before a probe run. Stdlib only. Not a `module`, and it
lives outside the lakefile globs and the dashboard's scan.
"""
from __future__ import annotations

import argparse
import collections
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CONTENT = os.path.join(ROOT, "blueprint", "src", "content.tex")
LAKEFILE = os.path.join(ROOT, "lakefile.toml")
ROOT_MODULE = "LocalClassFieldTheory"
MARK = "@@WALK"

NODE_ENVS = ("definition", "theorem", "lemma", "proposition", "corollary", "remark")
RE_ENV = re.compile(
    r"\\begin\{(" + "|".join(NODE_ENVS + ("proof",)) + r")\}(.*?)\\end\{\1\}", re.S)
RE_LABEL = re.compile(r"\\label\{([^}]*)\}")
RE_AUX_COMPONENT = re.compile(r"^(_.*|match_\d+(_\d+)*)$")
RE_PRIVATE = re.compile(r"^_private\.(.*?)\.0\.(.*)$")


def die(msg: str) -> None:
    """Report a parse or probe error and exit with status 2."""
    sys.stderr.write(f"blueprint_uses_walk: {msg}\n")
    raise SystemExit(2)


# ------------------------------------------------------------------------------------------------
# The blueprint
# ------------------------------------------------------------------------------------------------

def strip_tex_comments(text: str) -> str:
    """Drop `%` comments (an escaped `\\%` is kept), preserving line structure."""
    out = []
    for line in text.split("\n"):
        buf, i = [], 0
        while i < len(line):
            if line[i] == "\\" and i + 1 < len(line):
                buf.append(line[i:i + 2])
                i += 2
                continue
            if line[i] == "%":
                break
            buf.append(line[i])
            i += 1
        out.append("".join(buf))
    return "\n".join(out)


def tex_list(body: str, cmd: str) -> list[str]:
    out: list[str] = []
    for m in re.finditer(r"\\" + cmd + r"\{([^}]*)\}", body):
        out.extend(x.strip() for x in m.group(1).split(",") if x.strip())
    return out


class Node:
    def __init__(self, label: str, kind: str, line: int, body: str):
        self.label = label
        self.kind = kind
        self.line = line
        self.lean = tex_list(body, "lean")
        self.stmt_uses = tex_list(body, "uses")
        self.proof_uses: list[str] = []
        self.has_proof = False

    @property
    def uses(self) -> set[str]:
        return set(self.stmt_uses) | set(self.proof_uses)


def parse_blueprint(path: str = CONTENT):
    """Return (nodes: label -> Node, in source order; every label defined anywhere)."""
    with open(path, encoding="utf-8") as fh:
        text = strip_tex_comments(fh.read())
    nodes: dict[str, Node] = {}
    last: str | None = None
    for m in RE_ENV.finditer(text):
        kind, body = m.group(1), m.group(2)
        line = text.count("\n", 0, m.start()) + 1
        if kind == "proof":
            target = (tex_list(body, "proves") or [last])[0]
            if target is None or target not in nodes:
                die(f"content.tex:{line}: proof environment without a statement")
            nodes[target].proof_uses += tex_list(body, "uses")
            nodes[target].has_proof = True
            continue
        labels = tex_list(body, "label")
        if len(labels) != 1:
            die(f"content.tex:{line}: {kind} environment with {len(labels)} labels")
        last = labels[0]
        if last in nodes:
            die(f"content.tex:{line}: duplicate label {last}")
        nodes[last] = Node(last, kind, line, body)
    defined = set(RE_LABEL.findall(text))
    return nodes, defined


class Graph:
    def __init__(self, nodes: dict[str, Node], defined: set[str]):
        self.nodes = nodes
        self.undefined = sorted({(lab, u) for lab, n in nodes.items() for u in n.uses
                                 if u not in defined})
        self.anchor: dict[str, str] = {}
        self.duplicate_anchors: list[tuple[str, str, str]] = []
        for lab, n in nodes.items():
            for x in n.lean:
                if x in self.anchor and self.anchor[x] != lab:
                    self.duplicate_anchors.append((x, self.anchor[x], lab))
                self.anchor.setdefault(x, lab)
        self.cycle = self._find_cycle()
        self.closure: dict[str, set[str]] = {}
        if self.cycle is None:
            for lab in nodes:
                self._close(lab)

    def _edges(self, lab: str) -> list[str]:
        return sorted(u for u in self.nodes[lab].uses if u in self.nodes)

    def _find_cycle(self):
        color: dict[str, int] = {}
        for start in self.nodes:
            if start in color:
                continue
            stack = [(start, iter(self._edges(start)))]
            path = [start]
            color[start] = 1
            while stack:
                lab, it = stack[-1]
                nxt = next(it, None)
                if nxt is None:
                    color[lab] = 2
                    stack.pop()
                    path.pop()
                    continue
                if color.get(nxt) == 1:
                    return path[path.index(nxt):] + [nxt]
                if nxt not in color:
                    color[nxt] = 1
                    stack.append((nxt, iter(self._edges(nxt))))
                    path.append(nxt)
        return None

    def _close(self, lab: str) -> set[str]:
        if lab in self.closure:
            return self.closure[lab]
        out: set[str] = set()
        for u in self._edges(lab):
            out.add(u)
            out |= self._close(u)
        self.closure[lab] = out
        return out

    def classify(self, source: str, target: str | None) -> str:
        if target is None:
            return "unanchored"
        if target == source:
            return "same-node"
        if target in self.nodes[source].uses:
            return "direct"
        if target in self.closure[source]:
            return "reachable-only"
        return "unreachable"

    def inverted(self, source: str, target: str) -> bool:
        return source in self.closure[target]


# ------------------------------------------------------------------------------------------------
# Names
# ------------------------------------------------------------------------------------------------

def unprivate(name: str) -> str:
    m = RE_PRIVATE.match(name)
    return m.group(2) if m else name


def is_aux(name: str) -> bool:
    """A compiler auxiliary that Lean may share between declarations (`_proof_i`, `_simp_i`,
    `match_i`, any internal `_` component), after the `_private` prefix is removed."""
    return any(RE_AUX_COMPONENT.match(c) for c in unprivate(name).split("."))


def owner(name: str) -> str:
    out = []
    for c in unprivate(name).split("."):
        if c.startswith("_"):
            break
        out.append(c)
    return ".".join(out)


def is_name_prefix(p: str, n: str) -> bool:
    a, b = p.split("."), n.split(".")
    return len(a) <= len(b) and b[:len(a)] == a


# ------------------------------------------------------------------------------------------------
# The Lean probe
# ------------------------------------------------------------------------------------------------

PROBE = r'''import LocalClassFieldTheory

/-! Probe written by `scripts/blueprint_uses_walk.py` (plain file, not a `module`: an importing
`module` sees no theorem bodies). For every constant of a project module it prints the constants
that its type and its value mention: project constants, and the upstream constants that the
blueprint's `\lean{}` lists name. -/

open Lean

def blueprintWalkAnchors : List String := [
__ANCHORS__
]

#eval show CoreM Unit from withoutExporting do
  let env ← getEnv
  let mods := env.header.moduleNames
  let anchors : NameSet := blueprintWalkAnchors.foldl (fun s n => s.insert n.toName) {}
  let projMod? (u : Name) : Option Name :=
    match env.getModuleIdxFor? u with
    | some idx =>
      let m := mods[idx.toNat]!
      if (`__ROOT__).isPrefixOf m then some m else none
    | none => none
  let kenv := env.checked.get
  let mut count := 0
  for (c, info) in kenv.constants.map₁.toList do
    let some m := projMod? c | continue
    count := count + 1
    let kind := match info with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .quotInfo _ => "quot"
    IO.println s!"__MARK__\tC\t{c}\t{m}\t{kind}"
    let tyUsed := info.type.getUsedConstants
    let valUsed := ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    let mut seen : NameSet := {}
    for u in tyUsed do
      if seen.contains u then continue
      seen := seen.insert u
      if (projMod? u).isSome || anchors.contains u then IO.println s!"__MARK__\tT\t{u}"
    seen := {}
    for u in tyUsed ++ valUsed do
      if seen.contains u then continue
      seen := seen.insert u
      if (projMod? u).isSome then IO.println s!"__MARK__\tU\t{u}"
      else if anchors.contains u then IO.println s!"__MARK__\tA\t{u}"
  for a in blueprintWalkAnchors do
    if (kenv.find? a.toName).isNone then IO.println s!"__MARK__\tMISSING\t{a}"
  IO.println s!"__MARK__\tEND\t{count}"
'''


def lean_options() -> list[str]:
    """`-Dkey=value` for every entry of the lakefile's `[leanOptions]` table."""
    opts: list[str] = []
    try:
        with open(LAKEFILE, encoding="utf-8") as fh:
            lines = fh.read().split("\n")
    except OSError:
        return opts
    inside = False
    for line in lines:
        s = line.split("#", 1)[0].strip()
        if s.startswith("["):
            inside = s == "[leanOptions]"
            continue
        if inside and "=" in s:
            key, val = (x.strip() for x in s.split("=", 1))
            opts.append(f"-D{key}={val.strip(chr(34))}")
    return opts


def run_probe(anchors: list[str], keep: str | None) -> str:
    body = PROBE.replace("__ROOT__", ROOT_MODULE).replace("__MARK__", MARK)
    body = body.replace("__ANCHORS__", ",\n".join(
        '  "' + a.replace("\\", "\\\\").replace('"', '\\"') + '"' for a in sorted(set(anchors))))
    with tempfile.TemporaryDirectory(prefix="blueprint-uses-walk-") as tmp:
        probe = os.path.join(tmp, "BlueprintUsesWalkProbe.lean")
        with open(probe, "w", encoding="utf-8") as fh:
            fh.write(body)
        cmd = ["lake", "env", "lean", *lean_options(), probe]
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    out = proc.stdout
    if keep:
        with open(keep, "w", encoding="utf-8") as fh:
            fh.write(out)
    if proc.returncode != 0 or f"{MARK}\tEND\t" not in out:
        sys.stderr.write(out[-4000:] + proc.stderr[-4000:])
        die(f"probe failed (exit {proc.returncode}); is the project built?")
    return out


class Dump:
    def __init__(self, text: str):
        if f"{MARK}\tEND\t" not in text:
            die("the probe output has no END marker (incomplete or not a probe dump)")
        self.missing: list[str] = []
        self.kind: dict[str, str] = {}
        self.module: dict[str, str] = {}
        self.uses: dict[str, list[str]] = {}
        self.type_uses: dict[str, set[str]] = collections.defaultdict(set)
        self.upstream: dict[str, list[str]] = collections.defaultdict(list)
        cur = None
        for line in text.split("\n"):
            if not line.startswith(MARK + "\t"):
                continue
            f = line.split("\t")
            tag = f[1]
            if tag == "C":
                cur = f[2]
                self.module[cur], self.kind[cur] = f[3], f[4]
                self.uses[cur] = []
            elif tag == "U":
                self.uses[cur].append(f[2])
            elif tag == "A":
                self.upstream[cur].append(f[2])
            elif tag == "T":
                self.type_uses[cur].add(f[2])
            elif tag == "MISSING":
                self.missing.append(f[2])
        if not self.uses:
            die("the probe output lists no project constant")


# ------------------------------------------------------------------------------------------------
# The walks
# ------------------------------------------------------------------------------------------------

class Walker:
    def __init__(self, graph: Graph, dump: Dump):
        self.g = graph
        self.d = dump

    def node_of(self, name: str) -> str | None:
        parts = owner(name).split(".")
        while parts:
            lab = self.g.anchor.get(".".join(parts))
            if lab is not None:
                return lab
            parts.pop()
        return None

    # -- reviewer walk ---------------------------------------------------------------------------
    def reviewer_hits(self, decl: str) -> set[str]:
        """Project constants that `decl` mentions, recursing into names that extend `decl`."""
        seen: set[str] = set()
        hits: set[str] = set()
        todo = [decl]
        while todo:
            c = todo.pop()
            if c in seen:
                continue
            seen.add(c)
            for u in self.d.uses.get(c, ()):
                if is_name_prefix(decl, u) and u != decl:
                    todo.append(u)
                else:
                    hits.add(u)
        return hits

    def reviewer_walk(self):
        counts: collections.Counter = collections.Counter()
        pairs: dict[tuple[str, str], list] = collections.defaultdict(list)
        for decl, src in self.g.anchor.items():
            for u in sorted(self.reviewer_hits(decl)):
                tgt = self.node_of(u)
                cls = self.g.classify(src, tgt)
                counts[cls] += 1
                if cls == "unreachable":
                    pairs[(src, tgt)].append((decl, u, is_aux(u)))
        return counts, pairs

    # -- deep walk -------------------------------------------------------------------------------
    def target_of(self, name: str) -> str | None:
        """The node of a project constant (owner mapping) or of an anchored upstream constant."""
        return self.node_of(name) if name in self.d.uses else self.g.anchor.get(name)

    def _deep_hits(self, top: str, src: str, through_aux: bool):
        """Anchored constants (project and upstream) that `top` reaches through unanchored project
        helpers and their own auxiliaries (and, if `through_aux`, also through the auxiliaries of
        other declarations). Maps each hit to the chain of intermediate constants."""
        hits: dict[str, tuple[str, ...]] = {}
        seen = {top}
        todo: list[tuple[str, tuple[str, ...]]] = [(top, ())]
        while todo:
            c, via = todo.pop()
            for a in self.d.upstream.get(c, ()):
                hits.setdefault(a, via)
            for u in self.d.uses.get(c, ()):
                if u in seen:
                    continue
                seen.add(u)
                tgt = self.node_of(u)
                if tgt == src:
                    hits.setdefault(u, via)  # walked as a constant of `src` in its own right
                elif is_aux(u) and owner(u) == owner(c):
                    todo.append((u, via))  # the expanded helper's own auxiliary
                elif is_aux(u):
                    hits.setdefault(u, via)  # another declaration's (shared) auxiliary
                    if through_aux:
                        todo.append((u, via + (u,)))
                elif tgt is None:
                    hits.setdefault(u, via)  # unanchored helper: its dependencies count here
                    todo.append((u, via + (u,)))
                else:
                    hits.setdefault(u, via)
        return hits

    def deep_walk(self):
        counts: collections.Counter = collections.Counter()
        pairs: dict[tuple[str, str], list] = collections.defaultdict(list)
        for top in sorted(self.d.uses):
            src = self.node_of(top)
            if src is None:
                continue
            clean = self._deep_hits(top, src, through_aux=False)
            full = self._deep_hits(top, src, through_aux=True)
            for u, via in sorted(full.items()):
                tgt = self.target_of(u)
                artifact = u not in clean or is_aux(u)
                if u in clean:
                    via = clean[u]
                cls = self.g.classify(src, tgt)
                counts[("aux " if artifact else "") + cls] += 1
                if cls == "unreachable":
                    pairs[(src, tgt)].append((top, u, artifact, via))
        return counts, pairs

    # -- statement or proof? ---------------------------------------------------------------------
    def level(self, decl: str, carrier: str) -> str:
        if carrier in self.d.type_uses.get(decl, ()):
            return "type"
        if self.d.kind.get(decl) == "def":
            return "def-body"
        return "proof"


# ------------------------------------------------------------------------------------------------
# Reporting
# ------------------------------------------------------------------------------------------------

ORDER = ["same-node", "direct", "reachable-only", "unreachable", "unanchored"]


def fmt_counts(counts: collections.Counter) -> str:
    keys = ORDER + [f"aux {k}" for k in ORDER]
    parts = [f"{k} {counts[k]}" for k in keys if counts.get(k)]
    return ", ".join(parts) + f" (total {sum(counts.values())})"


def report(title: str, walker: Walker, counts, pairs, deep: bool) -> int:
    g = walker.g
    print(f"\n== {title}")
    print(f"edges: {fmt_counts(counts)}")
    real = artifacts = 0
    for (src, tgt), carriers in sorted(pairs.items()):
        artifact_only = all(c[2] for c in carriers)
        inv = g.inverted(src, tgt)
        if artifact_only:
            artifacts += 1
        else:
            real += 1
        flags = []
        if artifact_only:
            flags.append("aux-cache artifact")
        if inv:
            flags.append("INVERTED: the edge would close a cycle; move the carrier")
        print(f"  {src} -> {tgt}" + (f"   [{'; '.join(flags)}]" if flags else ""))
        shown = carriers if not artifact_only else carriers[:6]
        for c in shown:
            decl, u = c[0], c[1]
            via = f" via {' > '.join(c[3])}" if deep and c[3] else ""
            kind = "aux" if c[2] else walker.level(decl, u)
            print(f"      {decl} uses {u}{via} [{kind}]")
        if len(shown) < len(carriers):
            print(f"      ... {len(carriers) - len(shown)} more auxiliary carriers")
        if not artifact_only and not inv:
            levels = {walker.level(c[0], c[1]) for c in carriers if not c[2]}
            where = ("statement" if levels & {"type", "def-body"} or not g.nodes[src].has_proof
                     else "proof")
            print(f"      fix: add {tgt} to the {where} \\uses of {src}")
    print(f"unreachable node pairs: {len(pairs)} ({real} real, {artifacts} aux-cache artifacts)")
    return real


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--deep", action="store_true", help="also run the deep walk")
    ap.add_argument("--decl", action="append", default=[], metavar="NAME",
                    help="print the classified reviewer-walk hits of a \\lean{} name")
    ap.add_argument("--dump", metavar="PATH", help="write the raw probe output to PATH")
    ap.add_argument("--from-dump", metavar="PATH", help="reuse a probe output (no Lean run)")
    ap.add_argument("--content", default=CONTENT, help="blueprint file (default: content.tex)")
    args = ap.parse_args(argv)

    nodes, defined = parse_blueprint(args.content)
    g = Graph(nodes, defined)
    names = [x for n in nodes.values() for x in n.lean]
    with_lean = sum(1 for n in nodes.values() if n.lean)
    print(f"blueprint: {len(nodes)} nodes, {with_lean} with \\lean{{}}, "
          f"{len(names)} \\lean{{}} names")
    bad = 0
    if g.undefined:
        bad += 1
        print("UNDEFINED \\uses labels: " + ", ".join(f"{s} -> {u}" for s, u in g.undefined))
    if g.duplicate_anchors:
        bad += 1
        print("names anchored twice: " + ", ".join(f"{x} ({a}, {b})"
                                                     for x, a, b in g.duplicate_anchors))
    if g.cycle is not None:
        print("CYCLE: " + " -> ".join(g.cycle))
        return 1
    print(f"graph: acyclic; undefined labels: {len(g.undefined)}")

    if args.from_dump:
        with open(args.from_dump, encoding="utf-8") as fh:
            text = fh.read()
    else:
        text = run_probe(names, args.dump)
    dump = Dump(text)
    print(f"probe: {len(dump.uses)} project constants")
    if dump.missing:
        bad += 1
        print("\\lean{} names that are not constants of the environment: "
              + ", ".join(dump.missing))
    w = Walker(g, dump)

    for decl in args.decl:
        if decl not in g.anchor:
            print(f"\n{decl}: not a \\lean{{}} name")
            continue
        src = g.anchor[decl]
        print(f"\n{decl} [{src}]")
        for u in sorted(w.reviewer_hits(decl)):
            tgt = w.node_of(u)
            print(f"    {u} -> {tgt} [{g.classify(src, tgt)}]")

    counts, pairs = w.reviewer_walk()
    bad += report("reviewer walk (\\lean{} names; recursion into their own auxiliaries)",
                  w, counts, pairs, deep=False) > 0
    if args.deep:
        counts, pairs = w.deep_walk()
        bad += report("deep walk (all node-owned constants; through unanchored helpers and "
                      "foreign auxiliaries; upstream anchors)", w, counts, pairs, deep=True) > 0
    print("\nBLUEPRINT USES WALK " + ("FAIL" if bad else "PASS"))
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
