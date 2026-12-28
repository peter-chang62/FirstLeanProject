# 02 Implementation

Written as the [plan](01-plan.md) describes. Paths are inside `FromScratch/`.

| File | What changed |
| --- | --- |
| [Algebra/CommRing.lean](../../FromScratch/FromScratch/Algebra/CommRing.lean) | `*` is now associative and commutative for `ac_rfl`; `add_sub_cancel_left`, `sub_add_cancel_left`, `add_sub_cancel`, `sub_sub_self` |
| [Algebra/OrderedField.lean](../../FromScratch/FromScratch/Algebra/OrderedField.lean) | `le_of_lt`, `ne_of_lt`, `lt_irrefl`, `zero_lt_one`, `add_pos`, `mul_pos`, `neg_pos_of_neg`, `mul_self_pos`, `mul_right_cancel`, `pos_or_neg_pos`, `pos_of_mul_pos_left`, `inv_pos`, `add_self_eq_zero`, `abs_pos`, `abs_mul_of_nonneg`, `abs_add_self` |
| [Level3/Axioms.lean](../../FromScratch/FromScratch/Level3/Axioms.lean) (new) | `Geometry`, `Geometry.RightAngle` |
| [Level3/Pythagorean.lean](../../FromScratch/FromScratch/Level3/Pythagorean.lean) (new) | The proof |
| [Tests/Level3.lean](../../FromScratch/Tests/Level3.lean) (new) | Axioms, definition and theorem restated; axiom check |

## Differences from the plan

- `supplement` is split in two: `supplement_of_equal_arms` does the three triangles, and `supplement` first moves the primed points to matching distances.
- `foot` does not need `B ≠ C`.
- The theorem depends on `Quot.sound` as well as `propext` and `Classical.choice`. G3 allows all three.

## Gate results

- G1: `lake build --wfail` and `lake test` pass.
- G2: no `require`, no `import Mathlib`.
- G3: no `sorry`, `axiom` or `native_decide`.
- G4: the `globs` are unchanged and pick up `Level3/`.
- G5: the theorem is restated in `Tests/Level3.lean`.
- No `grind` or `omega` calls in `Algebra/`, `Level1/` or `Level3/`.
