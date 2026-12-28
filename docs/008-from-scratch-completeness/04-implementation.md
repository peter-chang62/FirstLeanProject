# 04 Fix for the review

The one [finding](03-review.md) was fixed: [Tests/Level2.lean](../../FromScratch/Tests/Level2.lean) now has axiom checks for `OrderedField.abs_of_nonneg` and `abs_of_nonpos`.

`lake build --wfail` and `lake test` pass afterwards.
