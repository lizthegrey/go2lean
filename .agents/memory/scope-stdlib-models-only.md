---
name: scope-stdlib-models-only
description: Superseded 2026-12-19 by the Claude/Codex split in AGENTS.md, and since 2026-12-30 by lanes and goals (#1468); no harness owns a goal
metadata:
  type: project
---

Until 2026-12-19, agents worked only on standard library models plus the #62 shared-memory steps (Alex, 2026-12-09).

From 2026-12-19 (#260, AGENTS.md "Claude and Codex"), the README table areas were split: Codex owned Pointers and shared state, and Standard library; Claude owned Core language, Errors, Functions as values, Concurrency, Multi-package programs, and Tooling.

Since 2026-12-30, work is organised in lanes (`lane:<name>`) and goals (`goal:<name>`), listed in #1468. No harness owns a goal, and the `agent:*` labels are retired. Claim work with a draft PR (`Claim: …`, its lane and goal labels, one empty `[skip ci]` commit) before work, and only a release PR changes `version` in `lean/lakefile.toml`.

**Why:** the stdlib-only rule from 2026-12-09 was stale; the daily run on 2026-12-21 found that AGENTS.md on main had replaced it.

**How to apply:** follow AGENTS.md, the tracking issue of your lane, and the order in PLAN.md section 0. If this file and AGENTS.md disagree, AGENTS.md wins.
