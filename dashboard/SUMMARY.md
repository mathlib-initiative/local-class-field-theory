# Technical debt — live summary

Generated **2026-10-30** at `4c04d52` · interactive view: `dashboard/index.html` (self-contained — open in a browser) · playbook, log & Mathlib TODOs: [`TechDebt.md`](../TechDebt.md)

> This file is **generated** by `python3 dashboard/generate.py`; it is the single live tracker. Do not hand-edit it, and never hand-copy a number from it into `TechDebt.md`.

## Proof frontier (sorry census)

**0** sorries across **0** files. The census is monotone non-increasing: the gate rejects any change that raises it.

_No sorries — frontier closed._

## Totals

| class | open | files |
|---|---:|---:|
| respectTransparency | 0 | 0 |
| maxHeartbeats | 0 | 0 |
| maxRecDepth | 0 | 0 |
| set_option (other) | 0 | 0 |
| erw | 0 | 0 |
| native_decide | 0 | 0 |
| seam | 0 | 0 |
| **total (strict)** | **0** | **0** |
| change *(soft)* | 0 | 0 |

Severity: 0 medium · 0 low · 0 soft

*soft = recommended cleanup, not strict debt (`change`/`convert` restate a goal up to defeq); excluded from the strict total.*

### respectTransparency — removable vs. justified

A `respectTransparency` flag is **removable** debt by default. It becomes **justified** only when `dashboard/annotations.json` records `removable:false` with a `cause` — e.g. Mathlib itself guards the identical carrier with the same flag (upstream-mirrored), or the seam is intrinsic (a `DEFAULT-FAIL` no reducibility lever can clear). Justified flags stay visible in source but are moved out of the removable count.

| respectTransparency | flags |
|---|---:|
| strict total (in source) | 0 |
| — justified (not removable) | 0 |
| — **removable** (open to honest removal) | **0** |

## Per module

_No debt markers in any module — all-zero baseline. Every count stays zero until the swarm lands content; the gate enforces monotone-non-increasing sorries and a non-rising strict total._

_Scanned 1 module(s)._
