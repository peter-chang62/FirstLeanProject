# 02 Implementation

Written as the [plan](01-plan.md) describes. Paths are inside `FromScratch/`.

| File | What changed |
| --- | --- |
| [Algebra/OrderedField.lean](../../FromScratch/FromScratch/Algebra/OrderedField.lean) | `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_trans`, `add_le_add`, `add_lt_add`, `neg_le_neg`; `abs_of_nonneg`, `abs_of_nonpos`, `le_abs_self`, `neg_le_abs_self`, `abs_neg`, `abs_nonneg`, `eq_zero_of_abs_eq_zero`, `abs_sub_comm`, `abs_add_le`, `abs_sub_le` |
| [Real/Field.lean](../../FromScratch/FromScratch/Real/Field.lean) | `eventually_near_mk`, taken out of `exists_rat_near`, which now uses it |
| [Real/Complete.lean](../../FromScratch/FromScratch/Real/Complete.lean) (new) | `IsCauchySeq`, `TendsTo`, `ofRat_abs`, `tendsTo_mk`, `tendsTo_unique`, `complete` |
| [Tests/Level2.lean](../../FromScratch/Tests/Level2.lean) | S5 tests, restated statements, axiom checks |

The new modules built at the first attempt, so there are no snags to record.

## Gate results

- G1: `lake build --wfail` (from `lake clean`) and `lake test` pass.
- G2: no `require`, no `import Mathlib`.
- G3: no `sorry`, `axiom` or `native_decide`. The new axiom checks show `propext`, `Classical.choice`, `Quot.sound`.
- G4: the `globs` are unchanged, and the new `Complete.lean` is built.
- G5: the S5 statements are restated in `Tests/Level2.lean`.
- No `grind` or `omega` calls in `Algebra/` or `Level1/`.
