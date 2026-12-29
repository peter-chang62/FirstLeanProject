# 007: Roadmap S4, square roots and lengths

**Status:** done (2026-12-27). Gates G1–G6 pass, with no open review findings.

## Goal

Session S4 of the [roadmap](../ROADMAP.md): square roots of reals, the distance between two points, and the Level 2 theorem `pythagorean_dist`.

## Current state

- [Reals/Sqrt.lean](../../FromScratch/FromScratch/Reals/Sqrt.lean): `Real.sqrt`, `sqrt_nonneg`, `sqrt_mul_sqrt`, `sqrt_unique`, `sqrt_of_nonpos`.
- [CoordinateGeometry/Distance.lean](../../FromScratch/FromScratch/CoordinateGeometry/Distance.lean): `dist`, `dist_nonneg`, `dist_mul_self`, and `distSq_nonneg` for any ordered field.
- [CoordinateGeometry/PythagoreanDist.lean](../../FromScratch/FromScratch/CoordinateGeometry/PythagoreanDist.lean): `pythagorean_dist`.
- [Algebra/OrderedField.lean](../../FromScratch/FromScratch/Algebra/OrderedField.lean): general lemmas, including `mul_self_nonneg` and `mul_self_inj`.
- [Tests/Reals.lean](../../FromScratch/Tests/Reals.lean) pins the statements and shows `√2` is not rational; [Tests/CoordinateGeometry.lean](../../FromScratch/Tests/CoordinateGeometry.lean) measures the 3-4-5 triangle.

## Things to know

- `Real.sqrt` is chosen by `Classical.choose`, so it does not unfold to a sequence. Identify a root with `Real.sqrt_unique`, as the 3-4-5 test does.
- `sqrt x = 0` for every `x ≤ 0`.
- `reciprocal n` is `1/(n+1)`, in [Reals/Cauchy.lean](../../FromScratch/FromScratch/Reals/Cauchy.lean).
- To use `0 ≤ mk a` in a proof about terms, use `Real.eventually_neg_lt_of_nonneg`. The terms may all be negative.

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | The approved plan |
| [02-implementation.md](02-implementation.md) | What was written and the gate results |
| [03-review.md](03-review.md) | First independent review: three low findings |
| [04-implementation.md](04-implementation.md) | Fixes for the review's findings |
| [05-review.md](05-review.md) | Re-check of the fixes: passed |
