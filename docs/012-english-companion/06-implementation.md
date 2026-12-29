# Implementation: E3

2026-12-28. Covers `AxiomaticGeometry/` and the final pass on the overview and links.

## What was written

- Ten pages in [english/AxiomaticGeometry/](../../english/AxiomaticGeometry/), one per file, `Model/` included, in the format of the earlier pages.
- [lean-primer.md](../../english/lean-primer.md): rows for structures and their instances, definitions by cases, `private` and `scoped`, `open`, `rintro`, patterns, `⊢`, `congr 1`, and `by` inside an expression.
- [english/README.md](../../english/README.md): the ten pages in the reading-order table, links from steps 4 and 5 of the strategy, and the "not written yet" wording removed. The root README row lost the same wording.
- Links to the new pages from the four older pages that mention the geometry axioms.

No `.lean` file changed.

## How it was made and checked

As before: each page was a template naming source line ranges, and a one-off script filled in the lines, refusing to skip a non-blank line. A second script compared the code blocks of all 29 pages with their sources (blank lines aside), confirmed that every proof file has a page, and checked relative links and anchors in `english/`, `docs/`, the root README and `FromScratch/README.md`. The only broken links are the 27 old paths in the phase files of topics 005 to 010, as in E2. Neither script is in the repository.

The intermediate goals that the explanations describe in `Supplement`, `Pythagorean`, `Model/Distance`, `Model/Lines` and `Model/Angles` were printed with `trace_state` in scratch copies outside the repository.

## Noticed

Things the pages say that are not in the Lean comments:

- No axiom fixes the dimension, although the Lean calls a `Geometry` a plane geometry: nothing requires three points not on one line, or keeps all points in one plane.
- The theorem `foot` does not say that D lies between A and B, only that it is on the same side of A as B. The proof does not need more.
