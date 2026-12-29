# Roadmap: Pythagoras from scratch

The master plan for proving the Pythagorean theorem in Lean 4 without Mathlib, at three levels: squared distances, real lengths, and from geometry axioms. It belongs to no single session: each one reads it, works from it, and updates it for the next. [001](001-pythagorean-proof/README.md) is the Mathlib version and stays as it is.

## Contents

- [Next session](#next-session)
- [Decisions](#decisions)
- [Status](#status)
- [How to update this file](#how-to-update-this-file)
- [Gates for every session](#gates-for-every-session)
  - [Who reviews](#who-reviews)
- [Layout](#layout)
- [Proof style](#proof-style)
- [S1: scaffold and Level 1](#s1-scaffold-and-level-1)
- [S2: real numbers, ring structure](#s2-real-numbers-ring-structure)
- [S3: ordered field](#s3-ordered-field)
- [S4: square roots and lengths (Level 2 theorem)](#s4-square-roots-and-lengths-level-2-theorem)
- [S5: completeness](#s5-completeness)
- [S6: Level 3 axioms and theorem](#s6-level-3-axioms-and-theorem)
- [S7: model (are the axioms consistent?)](#s7-model-are-the-axioms-consistent)
- [S8: reorganize for readability](#s8-reorganize-for-readability)
- [Change log](#change-log)

## Next session

None planned. S1 to S8 are done: all three levels are proved, and the repository is organized by subject ([011](011-reorganize/README.md) is the last record). CI builds and tests `FromScratch/` too ([013](013-github-and-ci/README.md)).

## Decisions

- One project, `FromScratch/`, inside this repository folder, with a subfolder per subject. Level 2 reuses Level 1's theorem, and Level 3's consistency check uses Level 2's real numbers, so separate projects would have to depend on or copy each other.
- Level 3 follows Birkhoff/SMSG: lengths are numbers and similar triangles are an axiom. A Euclid or Hilbert system without numbers is far more work.

## Status

| Session | Delivers | Needs | Status | Record |
| --- | --- | --- | --- | --- |
| S1 | Project scaffold, algebra interfaces, **Level 1 theorem** | none | done | [004](004-from-scratch-level1/README.md) |
| S2 | Real numbers as a commutative ring | S1 | done | [005](005-from-scratch-reals/README.md) |
| S3 | Real numbers as an ordered field | S2 | done | [006](006-from-scratch-ordered-field/README.md) |
| S4 | Square roots, real lengths: **Level 2 theorem** | S3 | done | [007](007-from-scratch-square-roots/README.md) |
| S5 | Completeness: **Level 2 complete** | S3 | done | [008](008-from-scratch-completeness/README.md) |
| S6 | Geometry axioms and **Level 3 theorem** | S1 | done | [009](009-from-scratch-level3/README.md) |
| S7 | Coordinate model of the axioms: **Level 3 complete** | S4, S6 | done | [010](010-from-scratch-model/README.md) |
| S8 | Reorganized repository: folders by subject, reading guide | S7 | done | [011](011-reorganize/README.md) |

A session that turns out too big is split (S2a, S2b) and the table updated.

## How to update this file

- **Start of a session:** read this file, beginning with **Next session**. Unless it says otherwise, take the lowest-numbered session that is not done and whose needs are done.
- **During:** record the work in that session's own folder, `docs/NNN-slug/`, following [README.md](README.md).
- **End of a session:**
  1. Run every gate, including the review (G6), and record the results and findings in the session folder.
  2. Update the status table. Mark `done` only if all gates pass, which means the review has no open blocking or high findings; else `in progress`. Link the folder under **Record**.
  3. Rewrite **Next session**: which one, and what it needs to know that this file does not already say.
  4. Revise later sessions if what you learned changes them.
  5. Update the index in [README.md](README.md).
- **Changing a plan, definition, axiom or target statement** is allowed, but goes in the change log with the reason. Never weaken one quietly to get a proof through.
- The Lean blocks below are specifications. Once a session is done, replace its block with a link to the source; the pinned copy in `Tests/` then holds the statement.

## Gates for every session

**A session is accepted only when it passes a review with no open blocking or high findings (G6).** Passing G1–G5 is not enough, and a session that has not been reviewed is not `done`.

- **G1** `lake build --wfail` and `lake test` pass in `FromScratch/`. The test library is a default target, so `--wfail` covers it.
- **G2** No `require` in `FromScratch/lakefile.toml`; no `import Mathlib`.
- **G3** No `sorry`, `axiom` or `native_decide`. Each headline result has a `#guard_msgs` + `#print axioms` check showing at most `propext`, `Classical.choice`, `Quot.sound`.
- **G4** Both libraries use `globs`, so every `.lean` file is built and an unimported one cannot hide a `sorry` or a skipped test.
- **G5** `Tests/` restates each headline statement as an `example` proved by the theorem, so a weakened theorem breaks the build.
- **G6** A review finds no open blocking issue (a gate fails, or a theorem is wrong or empty) or high issue (a later session must redo work).

### Who reviews

The session that wrote the code runs the review, using a separate agent as reviewer. Repeat review and fix until no blocking or high findings remain; if three rounds have not got there, stop and ask the user.

- **Fresh context.** Start a new agent, not a fork, which would inherit the author's conversation.
- **Neutral brief.** Point it at the session's section of this file, the gates and the changed files. Do not argue why the work is correct.
- **Statements first.** It checks definitions, axioms and theorem statements against this file, looking for ones that are wrong or empty. A passing build is not enough.
- **Read-only.** The reviewer reports and the author fixes. After any fix, the reviewer checks again.
- **No self-downgrading.** The author cannot lower a finding's severity or dismiss it alone. Disagreements go to the user.
- **Dispute after, not before.** The brief never says what not to flag or how severe something is, except to quote a ruling from the user. The author may dispute a reported finding with evidence; the reviewer decides whether to change it, and if the two still disagree, ask the user.
- **Strong model.** Use one at least as capable as the author's. Review is not a menial subtask to delegate to a cheaper model.

## Layout

```
FromScratch/
  lakefile.toml  lean-toolchain  .gitignore
  FromScratch.lean        empty root modules, so the globs cover them
  Tests.lean
  FromScratch/Algebra/              CommRing, OrderedField, Int and Rat instances
  FromScratch/Reals/                the reals as Cauchy sequences
  FromScratch/CoordinateGeometry/   points, squared distance, distance
  FromScratch/AxiomaticGeometry/    axioms, their theorem, and a model
  Tests/                            one test file per folder
```

The roadmap's three levels are by strength of claim, and the folders by subject: Level 1 (squared distances) and the lengths of Level 2 are in `CoordinateGeometry/`, the rest of Level 2 in `Reals/`, and Level 3 in `AxiomaticGeometry/`. [FromScratch/README.md](../FromScratch/README.md) describes each folder.

## Proof style

"From scratch" means only the library bundled with Lean. `grind` and `omega` may do routine arithmetic, but not in S1's files, where the algebra is the point, and never to stand in for a geometric step.

## S1: scaffold and Level 1

The algebra interfaces come first because Levels 2 and 3 plug into them. Subtraction, division and `<` must be fields of the interfaces: defining them generically clashes with Lean's own on `Int` and `Rat`.

Done. Source:
- Interfaces: [CommRing.lean](../FromScratch/FromScratch/Algebra/CommRing.lean), [OrderedField.lean](../FromScratch/FromScratch/Algebra/OrderedField.lean) (`abs` is in [AbsoluteValue.lean](../FromScratch/FromScratch/Algebra/AbsoluteValue.lean))
- Instances: [Int.lean](../FromScratch/FromScratch/Algebra/Int.lean), [Rat.lean](../FromScratch/FromScratch/Algebra/Rat.lean)
- Theorem: [Point.lean](../FromScratch/FromScratch/CoordinateGeometry/Point.lean), [PythagoreanSq.lean](../FromScratch/FromScratch/CoordinateGeometry/PythagoreanSq.lean) (`pythagorean_sq`, pinned in [Tests/CoordinateGeometry.lean](../FromScratch/Tests/CoordinateGeometry.lean))

Gates:
- `CommRing Int` and `OrderedField Rat` instances compile, so the interfaces can be satisfied.
- Tests: known distances over `Rat` (`decide +kernel`), a 3-4-5 triangle meeting the hypothesis, a non-right triangle where the equation fails.
- A search for `grind` or `omega` in `Algebra/`, `CoordinateGeometry/Point.lean` and `PythagoreanSq.lean` finds no tactic calls.
- G4 shown once: a temporary `sorry` in an unimported file makes the build fail.
- `CLAUDE.md` describes the new folder and its commands.

## S2: real numbers, ring structure

A real is a Cauchy sequence of rationals, up to "the difference tends to 0". Build an absolute value on `Rat` with the triangle inequality, show Cauchy sequences are bounded, define `+ × −` on the quotient, and the embedding `ofRat`.

Done. Source: [Cauchy.lean](../FromScratch/FromScratch/Reals/Cauchy.lean), [Definition.lean](../FromScratch/FromScratch/Reals/Definition.lean) (`Real`, `ofRat`), pinned in [Tests/Reals.lean](../FromScratch/Tests/Reals.lean).

Gates: `CommRing Real` instance; `ofRat` preserves `0 1 + ×` and is injective; `0 ≠ 1`; `pythagorean_sq` applies to `Point Real`.

## S3: ordered field

Positivity (eventually above some rational `ε > 0`), trichotomy, inverses of nonzero reals. Define `0⁻¹ = 0`, so that S6 can still add `inv_zero` to `OrderedField`.

Done. Source: [Order.lean](../FromScratch/FromScratch/Reals/Order.lean), [Inverse.lean](../FromScratch/FromScratch/Reals/Inverse.lean) (`OrderedField Real`, `Real.inv_zero`), [Approximation.lean](../FromScratch/FromScratch/Reals/Approximation.lean) (rationals near every real), pinned in [Tests/Reals.lean](../FromScratch/Tests/Reals.lean).

Gates: `OrderedField Real` instance; `ofRat` preserves order; rationals come arbitrarily close to every real; every positive real is above `ofRat ε` for some rational `ε > 0` (Archimedean, needed with S5 to certify the reals).

## S4: square roots and lengths (Level 2 theorem)

`sqrt x` comes from the sequence of rationals `sₙ ≥ 0` with `|sₙ² − max(xₙ,0)| ≤ 1/(n+1)`. It is Cauchy because `|a−b|² ≤ |a²−b²|` for `a, b ≥ 0`, so completeness is not needed here.

Done. Source: [Sqrt.lean](../FromScratch/FromScratch/Reals/Sqrt.lean) (`Real.sqrt`), [Distance.lean](../FromScratch/FromScratch/CoordinateGeometry/Distance.lean) (`dist`), [PythagoreanDist.lean](../FromScratch/FromScratch/CoordinateGeometry/PythagoreanDist.lean) (`pythagorean_dist`), pinned in [Tests/Reals.lean](../FromScratch/Tests/Reals.lean) and [Tests/CoordinateGeometry.lean](../FromScratch/Tests/CoordinateGeometry.lean).

Gates: `0 ≤ sqrt x`; `0 ≤ x → sqrt x * sqrt x = x`; uniqueness of the non-negative root; `sqrt 2 * sqrt 2 = 2` and `sqrt 2` is not `ofRat q` for any `q`; `dist = 5` on the 3-4-5 triangle. These reals are not computable, so tests are proofs, not `#guard`.

## S5: completeness

Done. Source: [Completeness.lean](../FromScratch/FromScratch/Reals/Completeness.lean) (`Real.IsCauchySeq`, `Real.TendsTo`, `Real.complete`), pinned in [Tests/Reals.lean](../FromScratch/Tests/Reals.lean).

Gate: every Cauchy sequence of reals (tolerances `ofRat ε`, `ε > 0`) has a real limit. Without this the construction is not shown to be the real numbers.

## S6: Level 3 axioms and theorem

A Birkhoff/SMSG-style system: points, lines, lengths as numbers from an ordered field, and similar triangles. No coordinates; apart from the model, `AxiomaticGeometry/` imports only `Algebra/`. This is not Euclid's or Hilbert's original system, which has no numbers and is far more work.

Done. Source: [Axioms.lean](../FromScratch/FromScratch/AxiomaticGeometry/Axioms.lean) (`Geometry`, `Geometry.RightAngle`), [Pythagorean.lean](../FromScratch/FromScratch/AxiomaticGeometry/Pythagorean.lean) (`pythagorean_axiomatic`), pinned in [Tests/AxiomaticGeometry.lean](../FromScratch/Tests/AxiomaticGeometry.lean). The proof route is in [009](009-from-scratch-level3/README.md).

Gates: the axioms match the specification (or the change log says why not), and none mentions a squared length or a dot product; the theorem is proved. Level 3 is **not** complete until S7.

## S7: model (are the axioms consistent?)

A theorem from contradictory axioms proves nothing, so the axioms are built on the real coordinate plane.

Done. Source: [Model.lean](../FromScratch/FromScratch/AxiomaticGeometry/Model.lean) (`coordinatePlane`, `coordinatePlane_rightAngle_iff`), pinned in [Tests/AxiomaticGeometry.lean](../FromScratch/Tests/AxiomaticGeometry.lean).

Gates: `coordinatePlane : Geometry Real` compiles; `(1,0), (0,0), (0,1)` is a right angle there and `(1,0), (0,0), (1,1)` is not; the distance from `(0,0)` to `(3,4)` is 5; `pythagorean_axiomatic` applies to the right triangle.

## S8: reorganize for readability

Done, recorded in [011](011-reorganize/README.md). The rest of this section is the specification as approved, so it describes the repository as it was before.

The layout reflects the order the project was built in, not what is in it: `Level1/` and `Level3/` say nothing about their contents, there is no `Level2/` (its theorem sits in `Real/` beside the construction of the reals), two files hold several topics each, and the root README says only "Untitled". The goal is that a newcomer can see what is where and what to read first. Nothing new gets proved.

The user decided: folders named by subject; reorganize and tidy, with no proof rewriting; the whole repository.

### Rules

- Theorem and definition statements stay the same. Proofs move but are not rewritten; only the edits a move forces.
- One headline result is renamed: `pythagorean_synthetic` becomes `pythagorean_axiomatic`, to match its folder. `pythagorean_sq` and `pythagorean_dist` stay. Any other rename of an unclear name goes in the change log.
- Use `git mv`. Commit after each step, each commit building.

### Target layout of `FromScratch/FromScratch/`

```
Algebra/             CommRing, OrderedField, AbsoluteValue, Reflection, Int, Rat
Reals/               RatAbs, Cauchy, Definition, Order, Inverse,
                     Approximation, Sqrt, Completeness
CoordinateGeometry/  Point, SquaredDistance, Distance
AxiomaticGeometry/   Axioms, Basics, Supplement, RightAngle, Pythagorean,
                     Model, Model/{Setup, Distance, Lines, Angles}
```

| Now | Becomes |
| --- | --- |
| `Level1/Point`, `Level1/Pythagorean` | `CoordinateGeometry/Point`, `SquaredDistance` |
| `Real/Pythagorean` | `CoordinateGeometry/Distance` |
| `Real/Basic`, `Field`, `Complete` | `Reals/Definition`, `Inverse` + `Approximation`, `Completeness` |
| `Algebra/OrderedField` | split: interface and order facts, `AbsoluteValue`, `Reflection` |
| `Level3/Pythagorean` | split: `Basics` (points, rays), `Supplement`, `RightAngle`, `Pythagorean` (foot and theorem) |
| `Level3/Model` | split: `Model/*` by its section headings; `Model.lean` keeps `coordinatePlane` |

The Lean namespaces (`FromScratch`, `Real`, `Model`, …) stay. Only module paths change. `AxiomaticGeometry/` apart from the model still imports only `Algebra/`.

Traps when splitting `Model.lean`:

- `grindRing` is a `local instance`. Make it `scoped` in `Model`, or re-enable it per file, so `grind` still cannot use it outside the model.
- Private helpers used across the new files (`sub_x`, `sub_y`, `point_ext`, `dist_ne_zero`, `arms_ne_zero`, `dot_arm`) must lose `private`.
- It imports the Level 3 theorem but should need only `Axioms`.

### Tests

Replace `Tests/Level1.lean` to `Level3.lean` with `Tests/{Algebra, CoordinateGeometry, Reals, AxiomaticGeometry}.lean`. Every existing check moves over; none is dropped or weakened.

### Rest of the repository

- `README.md`: what is proved (with Mathlib, and three ways from scratch), a map of the folders, a suggested reading order, how to build.
- `FromScratch/README.md` (new): each folder, how they depend on each other, and why the name appears twice (package folder, then library).
- Mathlib proof: move `Pythagorean.lean` and `PythagoreanTest.lean` into `WithMathlib/` using `srcDir` in `lakefile.toml`. Module names, `lake build` and CI stay as they are.
- Package name `Untitled` becomes `Pythagoras` in `lakefile.toml` and `lake-manifest.json`.
- Comments: replace "Level 1/2/3" with subject names; give every file a short header saying what it holds and what it builds on.
- `CLAUDE.md`: architecture and commands for the new paths.
- `docs/`: fix links in this file and the topic `README.md` files, update **Layout** and the gate paths, and say in [README.md](README.md) that these are working records, not needed to read the proofs. Numbered phase files are history and stay untouched.

Out of scope: a CI step for `FromScratch/` (deferred by the user), and `scratch/`.

### Order of work

1. Record the baseline for the statement check below.
2. Move and rename files and folders; fix imports.
3. Split the long files.
4. Reorganize the tests.
5. Root files, READMEs, comments, `CLAUDE.md`, docs links.
6. Record in `docs/011-reorganize/`, then the review (G6).

### Gates

All of [Gates for every session](#gates-for-every-session), plus:

- **Statements unchanged:** before step 2, a script (kept outside the repository) imports every module and prints each public `FromScratch` declaration with its type. Run it again at the end and diff. The only differences allowed are the rename and formerly private helpers.
- In `FromScratch/`: `lake clean`, then `lake build --wfail` and `lake test`.
- At the root: `lake build`, `lake test` and `lake env lean WithMathlib/PythagoreanTest.lean`.
- A search for `grind` or `omega` in `Algebra/`, `CoordinateGeometry/Point.lean` and `SquaredDistance.lean` finds no tactic calls.
- Every relative link in the READMEs, this file and `CLAUDE.md` points to a file that exists.

## Change log

- S0: roadmap created.
- S0: moved from the 002 session folder to `docs/ROADMAP.md`. Each session now records its work in its own folder.
- S0: stated explicitly that a session is accepted only after a review with no open blocking or high findings, so no session treats the review as optional.
- S0: added "Who reviews": a separate fresh agent within the same session, so the author does not judge their own work.
- S0: review repeats until no blocking or high findings remain, with the user asked after three unsuccessful rounds, so a failing session cannot loop without end.
- S0: added "Dispute after, not before": telling the reviewer beforehand what not to flag would let the author downgrade findings in advance, while a dispute about a reported finding can be checked.
- S1: added the empty root modules `FromScratch.lean` and `Tests.lean` and used the globs `FromScratch.*` and `Tests.*`. A glob of submodules only would have left a root file unbuilt, against G4.
- S1: noted under S3 and S6 that `OrderedField` does not promise `0⁻¹ = 0`, which Lean's `grind` field class requires. No definition changed.
- S2: took the absolute value on `Rat` from core (`Rat.abs`) and added only the lemmas it lacks ([RatAbs.lean](../FromScratch/FromScratch/Reals/RatAbs.lean)), instead of building one. No statement changed.
- S4: `Real.sqrt` is chosen from an existence proof, which builds the sequence described above, instead of being defined as that sequence, so nothing has to respect the quotient. `sqrt x = 0` for negative `x`, as the sequence gives. No statement changed.
- S5: added `Real.tendsTo_unique` beyond the gate, so the tests can show that not every number is a limit. No definition or statement changed.
- S6: the proof takes a shorter route than planned. It shows that the feet of the altitude measured from `A` and from `B` are the same point and compares their coordinates, instead of placing that point halfway along a reflected segment and solving two absolute-value equations. No definition, axiom or statement changed.
- S7: added `coordinatePlane_rightAngle_iff` beyond the gate: a right angle in the model is exactly a pair of orthogonal arms. The `grind` bridge is a local instance for the reals, ring classes only, so `OrderedField` did not need `inv_zero`. No definition, axiom or statement changed.
- S8: added at the user's request after S7, to reorganize the repository for readability. It renames `pythagorean_synthetic` to `pythagorean_axiomatic`; no statement changes.
- S8: of the helpers the plan listed, `sub_x`, `sub_y`, `point_ext` and `dist_ne_zero` lost `private`. `arms_ne_zero` and `dot_arm` kept it, because splitting `Model.lean` by its section headings leaves all their uses in `Model/Angles.lean`. `Model.grindRing` is now `scoped` instead of `local`. No other declaration was renamed, and no statement changed.
- After S8, at the user's request: a file that states a Pythagorean theorem has "Pythagorean" in its name. `SquaredDistance.lean` became `PythagoreanSq.lean`, and `pythagorean_dist` moved from `Distance.lean` to `PythagoreanDist.lean`. No statement changed.
