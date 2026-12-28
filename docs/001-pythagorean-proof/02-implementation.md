# Implementation (2026-12-27)

## Done

- Added Mathlib to `lakefile.toml` and ran `lake update mathlib`, which also fetched the prebuilt cache. `.lake/` grew to 7.6 GB.
- Wrote `Pythagorean.lean` and `PythagoreanTest.lean`.
- Added both libraries, `testDriver`, and `Pythagorean` in `defaultTargets`.

## Problems hit

The proof built on the first try. Three test steps failed: `norm_num [EuclideanSpace.dist_sq_eq, ..]` rewrote distances between `!₂[..]` points into distances between single coordinates (for example `dist 1 13`) before the plane formula applied. Fixed with a helper lemma, `dist_sq_plane`, applied with `rw`.
