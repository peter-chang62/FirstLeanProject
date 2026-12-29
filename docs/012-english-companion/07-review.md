# Review of E3

2026-12-28. A fresh agent, read-only, checked `english/AxiomaticGeometry/`, the changes to the primer, the overview, four older pages and the root README against the Lean sources.

## First round

The line explanations matched the lemma statements apart from the items below, the diagrams were right, and the edits to the older pages and the two READMEs had no findings.

| # | Severity | Finding | Outcome |
| --- | --- | --- | --- |
| 1 | high | RightAngle: the strategy dropped the hypotheses A, B ≠ C | fixed |
| 2 | high | RightAngle: "then ∠BCB ≅ ∠BCB'" holds in only one of the two cases | fixed |
| 3 | high | Supplement: one of the four lengths is not computed with the ruler | fixed |
| 4 | high | Model/Angles: two side lengths are substituted, not three | fixed |
| 5 | medium | Model and Axioms: showing that the axioms do not contradict each other is trivial, since a geometry with no points or lines satisfies them | fixed: the pages now say the model has right triangles |
| 6 | medium | Axioms and Basics: "(a)", "(b)" for a point at a coordinate were not defined | fixed |
| 7–14 | low | Missing hypothesis B ≠ O, "all" for "most", wording on coordinates, inverses and ring laws, two primer rows | fixed |

Finding 5 also applies to the header comment of [Model.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Model.lean) and the root README, which speak only of contradiction. What they say is true, and they were left alone.

## Re-check

The same agent found all 14 resolved on the pages it had named. It found one new low point: the overview's new wording for finding 5 ("no real geometry") was unclear and did not mention right triangles. Fixed afterwards and not sent back to the reviewer.
