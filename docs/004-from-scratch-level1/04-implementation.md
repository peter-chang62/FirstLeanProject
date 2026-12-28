# 04 Fixes after review

- Finding 1: added comment-only `FromScratch.lean` and `Tests.lean`, and changed the globs to `FromScratch.*` and `Tests.*`. A temporary `sorry` in either root file now fails `lake build --wfail`.
- Finding 2: two examples in `Tests/Level1.lean` check both coordinates of a difference of points.
- Finding 3: noted under S3 and S6 in the [roadmap](../ROADMAP.md). The interface is unchanged.
- Finding 4: done after the review passed.
