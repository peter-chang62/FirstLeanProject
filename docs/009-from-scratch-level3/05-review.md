# 05 Review, later rounds

The same reviewer checked again after each set of changes, read-only.

**Passed: no blocking, high or medium findings in any round.**

## Round 2: the [code fixes](04-implementation.md)

- Findings 1 and 2 of round 1 were resolved, and G1–G5 passed again.
- New, low: the docstring of `ne_reflect` still spoke of points. Reworded.

## Round 3: the docs

Finding 3 of round 1 and the docstring were resolved. `lake build --wfail` and `lake test` passed.

| Severity | Finding | Fix |
| --- | --- | --- |
| low | Rewriting the roadmap's S6 section dropped its advice on `grind`, which [004](../004-from-scratch-level1/README.md) still pointed to. | Moved the advice to **Next session** and updated the pointer. |
| low | [03-review.md](03-review.md) said right angles in the temporary model are exactly the angles of `π/2`, which needs non-zero arms. | Reworded. |

## Round 4: those two fixes

Both resolved. One new low finding: [004](../004-from-scratch-level1/README.md) still said `ac_rfl` had instances for `+` only, but S6 added them for `*`. Fixed afterwards; this last one-line edit was not re-checked.
