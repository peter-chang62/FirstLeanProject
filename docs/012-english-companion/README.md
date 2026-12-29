# 012: English companion

[`english/`](../../english/README.md) explains the proof files in English, for a reader who knows math but not Lean. The approved plan, with its three sessions E1 to E3, is in [01-plan.md](01-plan.md).

## Current state

| Session | Covers | Status |
| --- | --- | --- |
| E1 | `WithMathlib/`, `CoordinateGeometry/`, `Algebra/`, primer, overview, `CLAUDE.md` rule | done: 11 pages, reviewed |
| E2 | `Reals/` | done: 8 pages, reviewed |
| E3 | `AxiomaticGeometry/`, final pass on the overview and links | not started |

## For E3

- Follow the existing pages: a **Strategy** part, then **Line by line**, which quotes the whole source in small blocks. The user approved this format.
- Add to [lean-primer.md](../../english/lean-primer.md) whatever new syntax or tactics the new files use.
- Remove the "not yet" wording about `AxiomaticGeometry/`: at the top and end of [english/README.md](../../english/README.md), and in the `english/` row of the root README.
- Check that each page's blocks cover its source, blank lines aside, and that links resolve. E1 and E2 did this with throwaway scripts ([04-implementation.md](04-implementation.md)). A link check over `docs/` also reports old paths in the phase files of topics 005 to 010, which are expected.

## Open

The `CLAUDE.md` rule covers changed, renamed and removed files. It does not say what to do for a new proof file, or that the overview and primer need updating too. The user has not decided.

`Rat.abs_sub_le` in [RatAbs.lean](../../FromScratch/FromScratch/Reals/RatAbs.lean) is not used by any proof or test. E2 left the code alone.

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | The approved plan |
| [02-implementation.md](02-implementation.md) | What was written in E1 and how it was checked |
| [03-review.md](03-review.md) | Independent review of E1 and its re-check |
| [04-implementation.md](04-implementation.md) | What was written in E2 and how it was checked |
| [05-review.md](05-review.md) | Independent review of E2 and its re-check |
