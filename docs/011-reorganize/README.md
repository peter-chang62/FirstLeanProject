# 011: Roadmap S8, reorganize for readability

**Status:** done (2026-12-27). Gates G1–G6 and S8's own gates pass, with no open blocking or high findings.

## Goal

Make the repository readable to a newcomer without proving anything new: [roadmap S8](../ROADMAP.md#s8-reorganize-for-readability).

## Current state

- The from-scratch folders are named by subject: `Algebra/`, `Reals/`, `CoordinateGeometry/`, `AxiomaticGeometry/`, with one test file each. [FromScratch/README.md](../../FromScratch/README.md) describes them.
- The Mathlib proof is in [WithMathlib/](../../WithMathlib/), and the root package is named `Pythagoras`. Module names, `lake build` and `lake test` are unchanged; the paths for checking one file are new (see `CLAUDE.md`).
- [README.md](../../README.md) says what is proved and where to start reading.
- `pythagorean_synthetic` is now `pythagorean_axiomatic`. No statement changed.

## Things to know

- A new Lean file goes in the folder for its subject, gets a header saying what it holds and builds on, and is picked up by the globs without being imported.
- `AxiomaticGeometry/` outside the model imports only `Algebra/`. Keep it that way, so the axiomatic theorem depends on neither coordinates nor the reals.
- To check that a later reorganization changes no statement, list every public declaration with its type before and after and compare. The counts were 369 before and 373 after, the four extra being model helpers that lost `private`.
- Claude Code's auto mode blocked a scripted edit of `CLAUDE.md`. Expect to ask the user before changing it.

## History

| File | What it covers |
| --- | --- |
| [01-implementation.md](01-implementation.md) | What was moved and split, choices made, gate results |
| [02-review.md](02-review.md) | First independent review: one high and four low findings |
| [03-implementation.md](03-implementation.md) | The `CLAUDE.md` update, and the second review's findings |
| [04-review.md](04-review.md) | Last check: two low findings |
