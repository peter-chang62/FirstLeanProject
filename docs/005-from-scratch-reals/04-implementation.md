# 04 Fixes after review

- Finding 1: added `Real/` to the architecture line in [CLAUDE.md](../../CLAUDE.md).
- Finding 2: reworded the header of [Tests/Level2.lean](../../FromScratch/Tests/Level2.lean).
- Finding 3: restated `ofRat_neg` and `ofRat_sub` there, with axiom checks.

`lake build --wfail` and `lake test` pass.
