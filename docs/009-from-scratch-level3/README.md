# 009: Roadmap S6, Level 3 axioms and theorem

**Status:** done (2026-12-27). Gates G1–G6 pass, with no open blocking or high findings. Level 3 is not complete until S7 gives the axioms a model.

## Goal

Session S6 of the [roadmap](../ROADMAP.md): a Birkhoff/SMSG-style geometry without coordinates, and the Pythagorean theorem proved from its axioms.

## Current state

- [Level3/Axioms.lean](../../FromScratch/FromScratch/Level3/Axioms.lean): `Geometry F` and `Geometry.RightAngle`, exactly as the roadmap specified them.
- [Level3/Pythagorean.lean](../../FromScratch/FromScratch/Level3/Pythagorean.lean): `pythagorean_synthetic`, and lemmas on the way: `rightAngle_symm`, `supplement` (supplements of congruent angles are congruent), `angleCong_supplement_of_rightAngle` and `foot` (the foot of the altitude).
- [Tests/Level3.lean](../../FromScratch/Tests/Level3.lean) pins every axiom field through `Geometry.mk`, the definition of a right angle, and the theorem.
- [Algebra/](../../FromScratch/FromScratch/Algebra/OrderedField.lean) gained general facts on positive numbers, reflections and `abs`.

## How the proof goes

`a = BC`, `b = AC`, `c = AB`.

1. The arms of a right angle are not collinear, so `A`, `B`, `C` make a proper triangle.
2. Supplements of congruent angles are congruent (Hilbert's three similar triangles). It follows that an angle congruent to a right angle is right.
3. Similar triangles put the foot `D` of the altitude on `AB` with `AD = b²/c` and `CD = ab/c`.
4. The same from `B` gives `E` with `BE = a²/c` and `CE = ab/c`.
5. `D = E`: otherwise reflect `C` through `D` to `C'`. Then `CC' = CE + EC'`, so `E` is on line `CD`, which puts `C` on line `AB`.
6. Equal points have equal coordinates on `AB`, so `b²/c² + a²/c² = 1`.

## Things to know

- There is still no model in the repository, so nothing in it shows the axioms are consistent. That is S7. The review checked them against a throwaway model built with Mathlib and found them all true there; see [03-review.md](03-review.md).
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
