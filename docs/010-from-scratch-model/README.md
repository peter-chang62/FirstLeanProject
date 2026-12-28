# 010: Roadmap S7, a model of the Level 3 axioms

**Status:** done (2026-12-27). Gates G1–G6 pass, with no open review findings. This completes Level 3, and with it the [roadmap](../ROADMAP.md).

## Goal

Session S7: show that the geometry axioms of [009](../009-from-scratch-level3/README.md) do not contradict each other, by building them on the real coordinate plane.

## Current state

- [AxiomaticGeometry/Model.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Model.lean): `coordinatePlane : Geometry Real` and `coordinatePlane_rightAngle_iff`. The proofs of the axioms are in [Model/](../../FromScratch/FromScratch/AxiomaticGeometry/Model/).
- [Tests/AxiomaticGeometry.lean](../../FromScratch/Tests/AxiomaticGeometry.lean) pins the model's points, distance, lines and angle congruence, and checks the examples the roadmap asked for.
- [Algebra/OrderedField.lean](../../FromScratch/FromScratch/Algebra/OrderedField.lean) gained `le_of_mul_self_le`, and [AbsoluteValue.lean](../../FromScratch/FromScratch/Algebra/AbsoluteValue.lean) gained `abs_mul_abs_self` and `mul_abs_comm_of_mul_pos`.

## The model

| In the axioms | In the model |
| --- | --- |
| Point | `Point Real` |
| distance | `dist`, from Level 2 |
| line | a base point and a direction of length one |
| `∠AOB ≅ ∠A'O'B'` | all four arms have non-zero length and the cosines agree, compared by cross-multiplying |

Lagrange's identity, `(u · v)² + (u × v)² = |u|² |v|²`, gives both the triangle inequality and its equality case.

## Things to know

- A right angle in the model is exactly a pair of orthogonal arms (`coordinatePlane_rightAngle_iff`), so Level 3's right angle means the same as Level 1's.
- `Model.grindRing` lets `grind` do ring algebra on the reals. It is `scoped`, so `grind` can use it only inside `namespace Model` or in a file that does `open FromScratch.Model`. No file does.
- Inside `grind` goals, keep `dist` and inverses as plain variables (`generalize`), so that only ring arithmetic is left.

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | The approved plan |
| [02-implementation.md](02-implementation.md) | What was written and the gate results |
| [03-review.md](03-review.md) | First independent review: one low finding |
| [04-implementation.md](04-implementation.md) | Fix for the finding |
| [05-review.md](05-review.md) | Re-check: one new low finding |
| [06-implementation.md](06-implementation.md) | Fix for it |
| [07-review.md](07-review.md) | Last re-check: nothing open |
