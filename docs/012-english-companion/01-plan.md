# Plan: an English companion to the Lean files

Approved by the user on 2026-12-28.

## Request

A new folder that tracks the Lean files in English Markdown. Asked about detail, the user chose two levels: the strategy the project took, and every line of the Lean code. The reader knows math but not Lean. Pages are kept current by a written rule only; a script that detects stale pages was offered and not chosen.

## Layout

`english/`, separate from `docs/`:

- `README.md`: the project's overall strategy and reading order.
- `lean-primer.md`: recurring Lean syntax and tactics, explained once.
- `WithMathlib/`, `Algebra/`, `Reals/`, `CoordinateGeometry/`, `AxiomaticGeometry/` (with `Model/`): one page per proof file, under the same name. Tests get no pages.

Each page has a **Strategy** part and a **Line by line** part, which quotes the whole source in small blocks.

## Sessions

| Session | Covers | Lean lines |
| --- | --- | --- |
| E1 | Folder, overview, primer, `WithMathlib/`, `CoordinateGeometry/`, `Algebra/`, the `CLAUDE.md` rule | about 780 |
| E2 | `Reals/` | about 1,260 |
| E3 | `AxiomaticGeometry/`, final pass on the overview and links | about 1,140 |

E1 starts with one sample page, `english/CoordinateGeometry/PythagoreanSq.md`, which the user approves before the rest is written.

Also in E1: the rule in `CLAUDE.md` (a changed proof file updates its page in the same commit) and `english/` in the root `README.md` folder table. No `.lean` file changes.

## Verification, each session

- Every Lean file in scope has a page, and every relative link resolves.
- A one-off comparison shows the quoted blocks cover each source file completely and match it.
- A fresh reviewer agent checks that no English statement says more or less than the Lean, and that the line explanations are correct.
