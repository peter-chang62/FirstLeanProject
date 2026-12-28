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
- [Change log](#change-log)

## Next session

**S6: Level 3 axioms and theorem.**

- S1 to S5 are done, so Level 2 is complete. Read [004](004-from-scratch-level1/README.md) for the interfaces S6 builds on.
- `Axioms.lean` and `Pythagorean.lean` import only `Algebra/`.
- [OrderedField.lean](../FromScratch/FromScratch/Algebra/OrderedField.lean) has general lemmas on `<`, squares and `abs` (`abs_of_nonneg`, `abs_of_nonpos`, `abs_neg`, `abs_sub_comm`, `abs_add_le`), which the ruler axiom will need. Add more there, without `grind` or `omega`.

## Decisions

- One project, `FromScratch/`, inside this repository folder, with a subfolder per level. Level 2 reuses Level 1's theorem, and Level 3's consistency check uses Level 2's real numbers, so separate projects would have to depend on or copy each other.
- Level 3 follows Birkhoff/SMSG: lengths are numbers and similar triangles are an axiom. A Euclid or Hilbert system without numbers is far more work.

## Status

| Session | Delivers | Needs | Status | Record |
| --- | --- | --- | --- | --- |
| S1 | Project scaffold, algebra interfaces, **Level 1 theorem** | none | done | [004](004-from-scratch-level1/README.md) |
| S2 | Real numbers as a commutative ring | S1 | done | [005](005-from-scratch-reals/README.md) |
| S3 | Real numbers as an ordered field | S2 | done | [006](006-from-scratch-ordered-field/README.md) |
| S4 | Square roots, real lengths: **Level 2 theorem** | S3 | done | [007](007-from-scratch-square-roots/README.md) |
| S5 | Completeness: **Level 2 complete** | S3 | done | [008](008-from-scratch-completeness/README.md) |
| S6 | Geometry axioms and **Level 3 theorem** | S1 | not started | none yet |
| S7 | Coordinate model of the axioms: **Level 3 complete** | S4, S6 | not started | none yet |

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
  FromScratch/Algebra/    CommRing, OrderedField, Int and Rat instances
  FromScratch/Level1/     coordinates, squared distance
  FromScratch/Real/       Level 2
  FromScratch/Level3/     Axioms, Pythagorean, Model
  Tests/                  one test file per level
```

## Proof style

"From scratch" means only the library bundled with Lean. `grind` and `omega` may do routine arithmetic, but not in S1's files, where the algebra is the point, and never to stand in for a geometric step.

## S1: scaffold and Level 1

The algebra interfaces come first because Levels 2 and 3 plug into them. Subtraction, division and `<` must be fields of the interfaces: defining them generically clashes with Lean's own on `Int` and `Rat`.

Done. Source:
- Interfaces: [CommRing.lean](../FromScratch/FromScratch/Algebra/CommRing.lean), [OrderedField.lean](../FromScratch/FromScratch/Algebra/OrderedField.lean) (with `abs`)
- Instances: [Int.lean](../FromScratch/FromScratch/Algebra/Int.lean), [Rat.lean](../FromScratch/FromScratch/Algebra/Rat.lean)
- Level 1: [Point.lean](../FromScratch/FromScratch/Level1/Point.lean), [Pythagorean.lean](../FromScratch/FromScratch/Level1/Pythagorean.lean) (`pythagorean_sq`, pinned in [Tests/Level1.lean](../FromScratch/Tests/Level1.lean))

Gates:
- `CommRing Int` and `OrderedField Rat` instances compile, so the interfaces can be satisfied.
- Tests: known distances over `Rat` (`decide +kernel`), a 3-4-5 triangle meeting the hypothesis, a non-right triangle where the equation fails.
- A search for `grind` or `omega` in `Algebra/` and `Level1/` finds no tactic calls.
- G4 shown once: a temporary `sorry` in an unimported file makes the build fail.
- `CLAUDE.md` describes the new folder and its commands.

## S2: real numbers, ring structure

A real is a Cauchy sequence of rationals, up to "the difference tends to 0". Build an absolute value on `Rat` with the triangle inequality, show Cauchy sequences are bounded, define `+ × −` on the quotient, and the embedding `ofRat`.

Done. Source: [Cauchy.lean](../FromScratch/FromScratch/Real/Cauchy.lean), [Basic.lean](../FromScratch/FromScratch/Real/Basic.lean) (`Real`, `ofRat`), pinned in [Tests/Level2.lean](../FromScratch/Tests/Level2.lean).

Gates: `CommRing Real` instance; `ofRat` preserves `0 1 + ×` and is injective; `0 ≠ 1`; `pythagorean_sq` applies to `Point Real`.

## S3: ordered field

Positivity (eventually above some rational `ε > 0`), trichotomy, inverses of nonzero reals. Define `0⁻¹ = 0`, so that S6 can still add `inv_zero` to `OrderedField`.

Done. Source: [Order.lean](../FromScratch/FromScratch/Real/Order.lean), [Field.lean](../FromScratch/FromScratch/Real/Field.lean) (`OrderedField Real`, `Real.inv_zero`), pinned in [Tests/Level2.lean](../FromScratch/Tests/Level2.lean).

Gates: `OrderedField Real` instance; `ofRat` preserves order; rationals come arbitrarily close to every real; every positive real is above `ofRat ε` for some rational `ε > 0` (Archimedean, needed with S5 to certify the reals).

## S4: square roots and lengths (Level 2 theorem)

`sqrt x` comes from the sequence of rationals `sₙ ≥ 0` with `|sₙ² − max(xₙ,0)| ≤ 1/(n+1)`. It is Cauchy because `|a−b|² ≤ |a²−b²|` for `a, b ≥ 0`, so completeness is not needed here.

Done. Source: [Sqrt.lean](../FromScratch/FromScratch/Real/Sqrt.lean) (`Real.sqrt`), [Pythagorean.lean](../FromScratch/FromScratch/Real/Pythagorean.lean) (`dist`, `pythagorean_dist`), pinned in [Tests/Level2.lean](../FromScratch/Tests/Level2.lean).

Gates: `0 ≤ sqrt x`; `0 ≤ x → sqrt x * sqrt x = x`; uniqueness of the non-negative root; `sqrt 2 * sqrt 2 = 2` and `sqrt 2` is not `ofRat q` for any `q`; `dist = 5` on the 3-4-5 triangle. These reals are not computable, so tests are proofs, not `#guard`.

## S5: completeness

Done. Source: [Complete.lean](../FromScratch/FromScratch/Real/Complete.lean) (`Real.IsCauchySeq`, `Real.TendsTo`, `Real.complete`), pinned in [Tests/Level2.lean](../FromScratch/Tests/Level2.lean).

Gate: every Cauchy sequence of reals (tolerances `ofRat ε`, `ε > 0`) has a real limit. Without this the construction is not shown to be the real numbers.

## S6: Level 3 axioms and theorem

A Birkhoff/SMSG-style system: points, lines, lengths as numbers from an ordered field, and similar triangles. No coordinates; `Axioms.lean` and `Pythagorean.lean` import only `Algebra/`. This is not Euclid's or Hilbert's original system, which has no numbers and is far more work.

```lean
structure Geometry (F : Type) [OrderedField F] where
  Point : Type
  Line : Type
  dist : Point → Point → F
  pt : Line → F → Point                  -- the ruler on a line
  angleCong : Point → Point → Point → Point → Point → Point → Prop  -- ∠AOB ≅ ∠A'O'B'
  -- distance
  dist_nonneg : ∀ A B, 0 ≤ dist A B
  dist_comm : ∀ A B, dist A B = dist B A
  dist_eq_zero : ∀ A B, dist A B = 0 ↔ A = B
  -- lines and ruler
  line_exists : ∀ A B, A ≠ B → ∃ l s t, pt l s = A ∧ pt l t = B
  line_unique : ∀ A B l m, A ≠ B → (∃ s, pt l s = A) → (∃ s, pt l s = B) →
    (∃ s, pt m s = A) → (∃ s, pt m s = B) → ∀ P, (∃ s, pt l s = P) ↔ (∃ s, pt m s = P)
  ruler : ∀ l s t, dist (pt l s) (pt l t) = abs (s - t)
  triangle : ∀ A B C, dist A C ≤ dist A B + dist B C
  triangle_eq : ∀ A B C, A ≠ C → dist A C = dist A B + dist B C →
    ∃ l a b c, pt l a = A ∧ pt l b = B ∧ pt l c = C
  -- angles
  angle_refl : ∀ A O B, A ≠ O → B ≠ O → angleCong A O B A O B
  angle_symm : ∀ A O B A' O' B', angleCong A O B A' O' B' → angleCong A' O' B' A O B
  angle_trans : ∀ A O B A' O' B' A'' O'' B'', angleCong A O B A' O' B' →
    angleCong A' O' B' A'' O'' B'' → angleCong A O B A'' O'' B''
  angle_swap : ∀ A O B, A ≠ O → B ≠ O → angleCong A O B B O A
  angle_ray : ∀ l o a a' B, 0 < (a - o) * (a' - o) → B ≠ pt l o →
    angleCong (pt l a) (pt l o) B (pt l a') (pt l o) B
  -- similar triangles
  sas : ∀ A O B A' O' B' k, A ≠ O → B ≠ O → A' ≠ O' → B' ≠ O' → 0 < k →
    angleCong A O B A' O' B' → dist O' A' = k * dist O A → dist O' B' = k * dist O B →
    dist A' B' = k * dist A B ∧ (A ≠ B → angleCong O A B O' A' B')

/-- Euclid's Definition 10: the angle is congruent to its supplement. -/
def Geometry.RightAngle {F : Type} [OrderedField F] (G : Geometry F) (A O B : G.Point) : Prop :=
  ∃ l o b, G.pt l o = O ∧ G.pt l b = B ∧ b ≠ o ∧ G.angleCong A O B A O (G.pt l (o + o - b))

theorem pythagorean_synthetic {F : Type} [OrderedField F] (G : Geometry F) (A B C : G.Point)
    (hA : A ≠ C) (hB : B ≠ C) (right : G.RightAngle A C B) :
    G.dist A B * G.dist A B = G.dist A C * G.dist A C + G.dist B C * G.dist B C := sorry
```

Proof route (checked on paper), with `a = BC`, `b = AC`, `c = AB`, `h = ab/c`:
1. `c > 0`, else SAS forces `b = 0`.
2. Supplements of congruent angles are congruent (Hilbert's three-SAS argument).
3. Put `D` on ray `AB` with `AD = b²/c`. SAS similarity gives `CD = h` and `∠ADC ≅ ∠ACB`; with step 2 the angle at `D` is right.
4. Put `E` on ray `BA` with `BE = a²/c`. The same similarity gives `CE = h`.
5. Reflect `C` through `D` to `C'`. The right angle gives `EC' = EC = h` for every `E` on line `AB` (step 2 again when `E` is past `A`). `CC' = 2h`, so by `triangle_eq` `E` is on line `CC'`, halfway: `E = D`.
6. So `|c − b²/c| = a²/c` and `|c − a²/c| = b²/c`, whose only solution is `c² = a² + b²`.

`grind` cannot use our interface directly. If the hand algebra gets heavy, first add an instance turning an `OrderedField` into Lean's `grind` field classes. The field class also needs `0⁻¹ = 0`, which `OrderedField` does not promise: use only the ring and order classes, or add `inv_zero` to the interface and log it.

Gates: the axioms match the block above (or the change log says why not), and none mentions a squared length or a dot product; the theorem is proved. Level 3 is **not** complete until S7.

## S7: model (are the axioms consistent?)

A theorem from contradictory axioms proves nothing. Build `Geometry Real` on the coordinate plane:
- A line is a base point plus a unit direction.
- Angles are congruent when all arms have non-zero length **and** the cosines agree (compared by cross-multiplying, no trigonometry). Without the arm condition `angle_trans` is false.
- The equality case of the triangle inequality comes from Lagrange's identity.
- The triangle inequality for `dist` also needs that squaring keeps the order of non-negative numbers (or that `sqrt` does). Neither lemma exists yet. `dist_comm` and `dist_eq_zero` follow from the lemmas S4 left.

Gates: `coordinatePlane : Geometry Real` compiles; `(1,0), (0,0), (0,1)` is a right angle there and `(1,0), (0,0), (1,1)` is not; the distance from `(0,0)` to `(3,4)` is 5; `pythagorean_synthetic` applies to the right triangle.

## Change log

- S0: roadmap created.
- S0: moved from the 002 session folder to `docs/ROADMAP.md`. Each session now records its work in its own folder.
- S0: stated explicitly that a session is accepted only after a review with no open blocking or high findings, so no session treats the review as optional.
- S0: added "Who reviews": a separate fresh agent within the same session, so the author does not judge their own work.
- S0: review repeats until no blocking or high findings remain, with the user asked after three unsuccessful rounds, so a failing session cannot loop without end.
- S0: added "Dispute after, not before": telling the reviewer beforehand what not to flag would let the author downgrade findings in advance, while a dispute about a reported finding can be checked.
- S1: added the empty root modules `FromScratch.lean` and `Tests.lean` and used the globs `FromScratch.*` and `Tests.*`. A glob of submodules only would have left a root file unbuilt, against G4.
- S1: noted under S3 and S6 that `OrderedField` does not promise `0⁻¹ = 0`, which Lean's `grind` field class requires. No definition changed.
- S2: took the absolute value on `Rat` from core (`Rat.abs`) and added only the lemmas it lacks ([RatAbs.lean](../FromScratch/FromScratch/Real/RatAbs.lean)), instead of building one. No statement changed.
- S4: `Real.sqrt` is chosen from an existence proof, which builds the sequence described above, instead of being defined as that sequence, so nothing has to respect the quotient. `sqrt x = 0` for negative `x`, as the sequence gives. No statement changed.
- S5: added `Real.tendsTo_unique` beyond the gate, so the tests can show that not every number is a limit. No definition or statement changed.
