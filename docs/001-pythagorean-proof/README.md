# 001: Pythagorean theorem proof

**Status:** done (2026-12-27)

## Goal

A Lean 4 proof of the Pythagorean theorem with tests, installing Mathlib as needed.

## Current state

- [Pythagorean.lean](../../WithMathlib/Pythagorean.lean): `pythagorean (A B C : V) (h : ⟪A - C, B - C⟫ = 0) : dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2`, for any real inner product space `V`.
- [PythagoreanTest.lean](../../WithMathlib/PythagoreanTest.lean): 3-4-5 and 5-12-13 triangles, a zero-length leg, a non-right counterexample, agreement with Mathlib's angle-based theorem, and an axiom check.
- [lakefile.toml](../../lakefile.toml): Mathlib `v4.37.1`, both libraries, `testDriver`.
- `lake build` and `lake test` pass locally.

## Decisions

- The proof expands `‖u - v‖²` with `norm_sub_sq_real` instead of citing Mathlib's ready-made Pythagoras theorem, which is used only as a cross-check in the tests.
- It is short because length and right angle are both defined through the inner product. A proof from Euclid-style geometric axioms would be a separate, much larger piece of work.
- The starter program and its `Untitled` library were later removed; see [003](../003-repo-cleanup/README.md).

## Not verified

Nothing open for CI: it first ran on GitHub on 2026-12-28 ([013](../013-github-and-ci/README.md)).

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | Approved plan and the user's change to it |
| [02-implementation.md](02-implementation.md) | Mathlib install, proof, tests, problems hit |
| [03-review.md](03-review.md) | Checks on the work and what was left broken |
| [04-implementation.md](04-implementation.md) | `Main.lean` fix |
