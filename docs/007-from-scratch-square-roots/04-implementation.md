# 04 Fixes for the review

All three [findings](03-review.md) were fixed.

1. Updated the architecture paragraph in [CLAUDE.md](../../CLAUDE.md).
2. [Tests/Level2.lean](../../FromScratch/Tests/Level2.lean) now pins `mul_self_inj` and `distSq_nonneg` over an arbitrary ordered field.
3. Moved `Rat.abs_max_zero_sub_le` to [Real/RatAbs.lean](../../FromScratch/FromScratch/Real/RatAbs.lean).

`lake build --wfail` and `lake test` pass afterwards.
