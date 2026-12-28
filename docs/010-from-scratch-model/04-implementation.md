# 04 Fixes after the review

| Finding | Fix |
| --- | --- |
| [Review](03-review.md) 1 | Reworded the comment. The model needs only the one direction, so no converse was added. |

Also removed `OrderedField.sub_pos`, which nothing used. The review did not report it.

`lake build --wfail` and `lake test` pass.
