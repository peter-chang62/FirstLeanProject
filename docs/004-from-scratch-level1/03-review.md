# 03 Review, round 1

A fresh agent on the author's model, read-only, briefed with the roadmap sections, the gates and the changed files.

**No blocking or high findings.**

## Checked

- The definitions and `pythagorean_sq` match the roadmap. The `Int` and `Rat` operations are Lean's own.
- With the proof replaced by `sorry`, the tests still catch wrong `dot`, `distSq` and subtraction definitions, apart from finding 2.
- The S4 statements and the S6 definitions and theorem elaborate against this code, using stand-ins for what does not exist yet.
- G1–G5 and the S1 gates pass, with finding 1 as a gap in G4.

## Findings

| # | Severity | Finding |
| --- | --- | --- |
| 1 | medium | The globs `FromScratch.+` and `Tests.+` skip the root files `FromScratch.lean` and `Tests.lean`. Neither existed, but a `sorry` added in one would pass the build. |
| 2 | low | No test pinned the direction of point subtraction; `dot` and `distSq` do not depend on the sign. |
| 3 | low | Lean's `grind` field class needs `0⁻¹ = 0`, which `OrderedField` does not say. This concerns the roadmap's S6 note, not the S1 code. |
| 4 | low | Roadmap status, session record and index not yet written. Expected at this point. |

## Not verified

A build on a fresh machine, and that later sessions' proofs go through. The root package was not rebuilt by the reviewer; the author did that in [02](02-implementation.md).
