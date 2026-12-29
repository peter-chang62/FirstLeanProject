# 012: English companion

[`english/`](../../english/README.md) explains the proof files in English, for a reader who knows math but not Lean. The approved plan, with its three sessions E1 to E3, is in [01-plan.md](01-plan.md).

## Current state

| Session | Covers | Status |
| --- | --- | --- |
| E1 | `WithMathlib/`, `CoordinateGeometry/`, `Algebra/`, primer, overview, `CLAUDE.md` rule | done: 11 pages, reviewed |
| E2 | `Reals/` | not started |
| E3 | `AxiomaticGeometry/`, final pass on the overview and links | not started |

## For E2 and E3

- Follow the existing pages: a **Strategy** part, then **Line by line**, which quotes the whole source in small blocks. The user approved this format.
- Add to [lean-primer.md](../../english/lean-primer.md) whatever new syntax or tactics the new files use.
- Turn the plain mentions of `Reals/` into links: in [Distance.md](../../english/CoordinateGeometry/Distance.md) ("no page yet"), the end of [english/README.md](../../english/README.md), and "Partly written" in the root README.
- Check that each page's blocks cover its source, blank lines aside, and that links resolve. E1 did this with throwaway scripts ([02-implementation.md](02-implementation.md)).

## Open

The `CLAUDE.md` rule covers changed, renamed and removed files. It does not say what to do for a new proof file, or that the overview and primer need updating too. The user has not decided.

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | The approved plan |
| [02-implementation.md](02-implementation.md) | What was written in E1 and how it was checked |
| [03-review.md](03-review.md) | Independent review of E1 and its re-check |
