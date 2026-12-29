# Code session index

These are working records of how the project was built. You do not need them to read the proofs: start from the [root README](../README.md) for that.

Records and roadmap sessions from before the reorganization (S1 to S7) name the subjects by level. **Level 1** (squared distances) is now in `CoordinateGeometry/`, **Level 2** (the reals and lengths) in `Reals/` and `CoordinateGeometry/`, and **Level 3** (axioms) in `AxiomaticGeometry/`. The numbered phase files keep the paths of their time.

## How to read this

Planned work across sessions is in the master [ROADMAP.md](ROADMAP.md). Read it first for anything on the from-scratch proof.

1. Scan the tables below. Start with **Active**, then **Done**.
2. Open the `README.md` of the topic that matches your task. It describes the current state and is usually enough.
3. Open numbered phase files only if you need the reasoning or history behind something.
4. Skip **Superseded** topics unless a newer topic sends you there.

## Index

### Active (work still open)

None.

### Done (describes the current code)

| Topic | Summary | Updated |
| --- | --- | --- |
| [013-github-and-ci](013-github-and-ci/README.md) | Published the repository on GitHub and added a CI job for `FromScratch/` | 2026-12-28 |
| [012-english-companion](012-english-companion/README.md) | `english/`: every proof file explained in English, line by line, written in three sessions | 2026-12-28 |
| [011-reorganize](011-reorganize/README.md) | Roadmap S8: folders named by subject, `WithMathlib/`, READMEs and a reading order; proof files named "Pythagorean…" | 2026-12-28 |
| [010-from-scratch-model](010-from-scratch-model/README.md) | Roadmap S7: the coordinate plane satisfies the Level 3 axioms, which finishes Level 3 and the roadmap | 2026-12-27 |
| [009-from-scratch-level3](009-from-scratch-level3/README.md) | Roadmap S6: geometry axioms without coordinates and the Level 3 theorem `pythagorean_axiomatic` (then `pythagorean_synthetic`) | 2026-12-27 |
| [008-from-scratch-completeness](008-from-scratch-completeness/README.md) | Roadmap S5: completeness of the reals, which finishes Level 2 | 2026-12-27 |
| [007-from-scratch-square-roots](007-from-scratch-square-roots/README.md) | Roadmap S4: square roots, lengths and the Level 2 theorem `pythagorean_dist` | 2026-12-27 |
| [006-from-scratch-ordered-field](006-from-scratch-ordered-field/README.md) | Roadmap S3: order and inverses, so the reals are an ordered field | 2026-12-27 |
| [005-from-scratch-reals](005-from-scratch-reals/README.md) | Roadmap S2: the reals as Cauchy sequences of rationals, a commutative ring containing `Rat` | 2026-12-27 |
| [004-from-scratch-level1](004-from-scratch-level1/README.md) | Roadmap S1: the Mathlib-free `FromScratch/` package and the Level 1 theorem `pythagorean_sq` | 2026-12-27 |
| [003-repo-cleanup](003-repo-cleanup/README.md) | Removed the starter program, `Untitled/` became the ignored `scratch/`, started git | 2026-12-27 |
| [002-pythagorean-from-scratch](002-pythagorean-from-scratch/README.md) | Wrote and reviewed the [roadmap](ROADMAP.md) for a Mathlib-free proof | 2026-12-27 |
| [001-pythagorean-proof](001-pythagorean-proof/README.md) | Mathlib setup, Pythagorean theorem proof, tests, `Main.lean` build fix | 2026-12-27 |

### Superseded

None.

## Layout and naming

```
docs/
  README.md              this index
  ROADMAP.md             master plan across sessions, updated by each one
  NNN-short-slug/        one folder per line of work, numbered in creation order
    README.md            current state of the topic
    01-plan.md
    02-implementation.md
    03-review.md
    04-implementation.md  further rounds keep counting up
```

- Each session in [ROADMAP.md](ROADMAP.md) gets its own folder, and updates the roadmap before it ends.
- Otherwise, a line of work can span several sessions. A follow-up goes in the same folder; unrelated work gets a new one.
- Phase files are named `NN-plan.md`, `NN-implementation.md` or `NN-review.md`. They are history: add new ones rather than rewriting old ones.
- The topic `README.md` is rewritten after each phase so that it always matches the code.
- After each phase, update the topic's row in the index and move it between tables if its status changed. Keep the newest topic first in each table.
- When a newer topic replaces an older one, move the old row to **Superseded** and name the replacement.
- Don't document trivial sessions, such as adding a comment line.
- Link to source files instead of copying code into these docs.
