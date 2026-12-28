# 01 Plan (approved): S1: Mathlib-free scaffold and Level 1 theorem

## Context

[docs/ROADMAP.md](../ROADMAP.md) plans a Mathlib-free Pythagorean theorem; no `FromScratch/` code exists yet. S1 delivers the project scaffold, the `CommRing` / `OrderedField` interfaces that later levels plug into, and the Level 1 theorem `pythagorean_sq`. It is done only when gates G1–G6 pass.

A prototype of the interfaces, both instances and the `decide +kernel` tests already type-checks on v4.37.1 (run from stdin, nothing written).

## Files to add

```
FromScratch/
  lakefile.toml      libs FromScratch and Tests, globs ["FromScratch.+"] / ["Tests.+"],
                     both in defaultTargets, testDriver = "Tests", no require
  lean-toolchain     same as root (v4.37.1)
  .gitignore         /.lake
  FromScratch/Algebra/CommRing.lean      class CommRing + derived lemmas
  FromScratch/Algebra/OrderedField.lean  class OrderedField + abs
  FromScratch/Algebra/Int.lean           instance CommRing Int
  FromScratch/Algebra/Rat.lean           instance OrderedField Rat
  FromScratch/Level1/Point.lean          Point, its Sub, dot, distSq
  FromScratch/Level1/Pythagorean.lean    pythagorean_sq
  Tests/Level1.lean
```

- Definitions and the theorem statement are copied from the roadmap's S1 block unchanged.
- Instances reuse core lemmas (`Int.add_assoc`, …, `Rat.mul_inv_cancel`, `Rat.div_def`, `Rat.add_le_add_left`, `Std.lt_iff_le_and_ne`).
- No `grind` or `omega` in `Algebra/` or `Level1/`, not even in comments, so the gate's search is clean.

**Proof.** In `CommRing.lean`, prove the few needed lemmas (`add_zero`, `add_neg_cancel`, `mul_neg`, `neg_mul`, `neg_neg`, `add_mul`, `(a - c) - (b - c) = a - b`), and register `+` as `Std.Associative` / `Std.Commutative` so `ac_rfl` can reorder sums. Then with `u = A - C`, `v = B - C`: show `A - B = u - v`, expand to `distSq A B + (dot u v + dot u v) = distSq A C + distSq B C`, and rewrite with `dot u v = 0`.

**Tests** (`Tests/Level1.lean`):
- `CommRing Int` and `OrderedField Rat` are found by instance search.
- Known `distSq` values over `Rat`, including a fractional one (`decide +kernel`).
- 3-4-5: the right-angle hypothesis holds, and the theorem gives 25 = 9 + 16.
- Non-right triangle: the hypothesis fails and so does the equation.
- `abs` on a negative and a positive rational.
- G5: `pythagorean_sq` restated as an `example`, proved by the theorem.
- G3: `#guard_msgs` + `#print axioms` for `pythagorean_sq` and both instances.

## Then

1. **Gates.** In `FromScratch/`: `lake build --wfail`, `lake test`. Search for `require`, `import Mathlib`, `sorry`, `axiom`, `native_decide`, `grind`, `omega`. Show G4 once with a temporary unimported file containing `sorry` in each library; confirm the build fails, then delete it.
2. **CLAUDE.md:** describe `FromScratch/`, its commands, and that its `lean-toolchain` changes along with the root one.
3. **G6 review:** a fresh agent (not a fork, same model or stronger), read-only, with a neutral brief: the S1 section, the gates, the changed files. Fix and re-review until no blocking or high findings; after three rounds, ask you.
4. **Records**, after the review passes:
   - `docs/004-from-scratch-level1/`: `README.md`, `01-plan.md`, `02-implementation.md`, `03-review.md` (more phases if needed).
   - `docs/ROADMAP.md`: status table, **Next session** (S2), replace the S1 Lean block with links to the source, change log if anything deviated.
   - `docs/README.md`: index row for 004.

## Not included

- **CI:** the workflow only builds the root project, so `FromScratch/` will not be checked in CI. The roadmap does not ask for it; I can add a step if you like.
- **Commit:** changes are left uncommitted.

## Verification

Step 1 above, plus root `lake build` and `lake test` still passing (the root project is untouched).
