# 011: Roadmap S8, reorganize for readability

**Status:** in progress (2026-12-27). One high review finding is open: `CLAUDE.md` still describes the old layout.

## Goal

Make the repository readable to a newcomer without proving anything new: [roadmap S8](../ROADMAP.md#s8-reorganize-for-readability).

## Current state

- The from-scratch folders are named by subject: `Algebra/`, `Reals/`, `CoordinateGeometry/`, `AxiomaticGeometry/`, with one test file each. [FromScratch/README.md](../../FromScratch/README.md) describes them.
- The Mathlib proof is in [WithMathlib/](../../WithMathlib/), and the root package is named `Pythagoras`. Module names and commands are unchanged.
- [README.md](../../README.md) says what is proved and where to start reading.
- `pythagorean_synthetic` is now `pythagorean_axiomatic`. No statement changed.
- Gates G1–G5 and S8's own gates pass.

## What is left

1. With the user's approval, make the `CLAUDE.md` changes listed in [02-review.md](02-review.md).
2. Have a reviewer re-check (round 2 of at most 3).
3. Mark S8 `done` in the roadmap, rewrite **Next session**, and move this topic to **Done** in the index.

## History

| File | What it covers |
| --- | --- |
| [01-implementation.md](01-implementation.md) | What was moved and split, choices made, gate results |
| [02-review.md](02-review.md) | First independent review: one high and four low findings |
