# 02 Implementation

Written as the [plan](01-plan.md) describes. Paths are inside `FromScratch/`.

| File | What changed |
| --- | --- |
| [Level3/Model.lean](../../FromScratch/FromScratch/Level3/Model.lean) (new) | `Model.Line`, `Model.pt`, `Model.AngleCong`, a proof of each axiom, `coordinatePlane`, `coordinatePlane_rightAngle_iff` |
| [Algebra/OrderedField.lean](../../FromScratch/FromScratch/Algebra/OrderedField.lean) | `sub_pos`, `le_of_mul_self_le`, `abs_mul_abs_self`, `mul_abs_comm_of_mul_pos` |
| [Level3/Axioms.lean](../../FromScratch/FromScratch/Level3/Axioms.lean) | Header comment only: the model now exists |
| [Tests/Level3.lean](../../FromScratch/Tests/Level3.lean) | The model pinned, the roadmap's examples, axiom checks |
| [CLAUDE.md](../../CLAUDE.md) | `Level3/` now uses `Real/` too |

## Differences from the plan

- The right-angle equivalence is proved as `Model.rightAngle_iff`, inside the namespace, and `coordinatePlane_rightAngle_iff` is that lemma. A local instance ends with its namespace, so `grind` could not do the algebra outside `Model`.
- `sub_pos` was added but nothing uses it.
- The root `README.md` says nothing about the model, so it is unchanged.

## The `grind` instance

`Model.grindRing` turns the reals into a `Lean.Grind.CommRing`. It is `local`, so no other file gets it, and only a ring: the field class needs `0⁻¹ = 0`. Where a proof uses `dist` or an inverse, the term is first generalised to a plain variable, so `grind` sees only ring arithmetic.

## Gate results

- G1: `lake build --wfail` from an empty `.lake/build`, and `lake test`, pass.
- G2: no `require`, no `import Mathlib`.
- G3: no `sorry`, `axiom` or `native_decide`. `coordinatePlane` and `coordinatePlane_rightAngle_iff` depend on `propext`, `Classical.choice` and `Quot.sound`.
- G4: the `globs` are unchanged and pick up `Model.lean`.
- G5: `coordinatePlane` is restated in `Tests/Level3.lean`, with its points, distance, lines and angle congruence.
- No `grind` or `omega` calls in `Algebra/` or `Level1/`.
- The S7 gates: `coordinatePlane : Geometry Real` compiles; `(1,0), (0,0), (0,1)` is a right angle there and `(1,0), (0,0), (1,1)` is not; `(0,0)` to `(3,4)` is 5; `pythagorean_synthetic` applies to the right triangle.
