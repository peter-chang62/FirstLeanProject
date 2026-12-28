# 009: Roadmap S6, Level 3 axioms and theorem

**Status:** done (2026-12-27). Gates G1–G6 pass, with no open blocking or high findings. S7 later gave the axioms a model ([010](../010-from-scratch-model/README.md)), which completes Level 3.

## Goal

Session S6 of the [roadmap](../ROADMAP.md): a Birkhoff/SMSG-style geometry without coordinates, and the Pythagorean theorem proved from its axioms.

## Current state

- [AxiomaticGeometry/Axioms.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Axioms.lean): `Geometry F` and `Geometry.RightAngle`, exactly as the roadmap specified them.
- [AxiomaticGeometry/Pythagorean.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Pythagorean.lean): `pythagorean_axiomatic` and `foot` (the foot of the altitude). The lemmas on the way are beside it: `rightAngle_symm` and `angleCong_supplement_of_rightAngle` in [RightAngle.lean](../../FromScratch/FromScratch/AxiomaticGeometry/RightAngle.lean), and `supplement` (supplements of congruent angles are congruent) in [Supplement.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Supplement.lean).
- [Tests/AxiomaticGeometry.lean](../../FromScratch/Tests/AxiomaticGeometry.lean) pins every axiom field through `Geometry.mk`, the definition of a right angle, and the theorem.
- `Algebra/` gained general facts on positive numbers ([OrderedField.lean](../../FromScratch/FromScratch/Algebra/OrderedField.lean)), reflections ([Reflection.lean](../../FromScratch/FromScratch/Algebra/Reflection.lean)) and `abs` ([AbsoluteValue.lean](../../FromScratch/FromScratch/Algebra/AbsoluteValue.lean)).

## How the proof goes

`a = BC`, `b = AC`, `c = AB`.

1. The arms of a right angle are not collinear, so `A`, `B`, `C` make a proper triangle.
2. Supplements of congruent angles are congruent (Hilbert's three similar triangles). It follows that an angle congruent to a right angle is right.
3. Similar triangles put the foot `D` of the altitude on `AB` with `AD = b²/c` and `CD = ab/c`.
4. The same from `B` gives `E` with `BE = a²/c` and `CE = ab/c`.
5. `D = E`: otherwise reflect `C` through `D` to `C'`. Then `CC' = CE + EC'`, so `E` is on line `CD`, which puts `C` on line `AB`.
6. Equal points have equal coordinates on `AB`, so `b²/c² + a²/c² = 1`.

## Things to know

- The model of the axioms is in [AxiomaticGeometry/Model.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Model.lean), from S7. It shows they are consistent.
- The axioms `dist_nonneg`, `dist_comm` and `dist_eq_zero` are used. The inequality `triangle` is not; only its equality case `triangle_eq` is.
- No `grind` bridge was needed, and `OrderedField` still does not promise `0⁻¹ = 0`.
- To give `angle_trans` explicit arguments, pass three points for the source angle, three for the middle and three for the target, then the two proofs.

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | The approved plan |
| [02-implementation.md](02-implementation.md) | What was written and the gate results |
| [03-review.md](03-review.md) | First independent review: three low findings |
| [04-implementation.md](04-implementation.md) | Fixes for the findings |
| [05-review.md](05-review.md) | Re-check of the fixes |
