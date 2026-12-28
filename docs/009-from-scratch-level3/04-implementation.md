# 04 Implementation

Fixes for the [first review](03-review.md).

1. Removed `abs_pos`.
2. Moved `reflect_sub` to [CommRing](../../FromScratch/FromScratch/Algebra/CommRing.lean), and `reflect_ne`, `ne_reflect`, `reflect_opposite`, `same_side_of_between`, `same_or_opposite` and `add_eq_one_of_meet` to [OrderedField](../../FromScratch/FromScratch/Algebra/OrderedField.lean).
3. Added `Level3/` to the architecture section of [CLAUDE.md](../../CLAUDE.md).

The re-check of fixes 1 and 2 also asked for a more exact docstring on `ne_reflect`, which was made.

`lake build --wfail` and `lake test` pass.
