# 004: Roadmap S1, scaffold and Level 1

**Status:** done (2026-12-27). Gates G1–G6 pass.

## Goal

Session S1 of the [roadmap](../ROADMAP.md): a package with no dependencies, the algebra interfaces that later levels plug into, and the Pythagorean theorem for squared distances.

## Current state

- [FromScratch/](../../FromScratch/lakefile.toml) is its own package. Run `lake build --wfail` and `lake test` inside it.
- [CommRing](../../FromScratch/FromScratch/Algebra/CommRing.lean) and [OrderedField](../../FromScratch/FromScratch/Algebra/OrderedField.lean) are our own classes, with instances for [Int](../../FromScratch/FromScratch/Algebra/Int.lean) and [Rat](../../FromScratch/FromScratch/Algebra/Rat.lean). The instances use Lean's own operations, so ordinary `Int` and `Rat` values work with our lemmas.
- [`pythagorean_sq`](../../FromScratch/FromScratch/CoordinateGeometry/SquaredDistance.lean) holds over any commutative ring. [Tests/CoordinateGeometry.lean](../../FromScratch/Tests/CoordinateGeometry.lean) pins the statement and checks examples.

## Things to know

- `ac_rfl` needs `Std.Associative` and `Std.Commutative` instances, which exist for `+` and `*`.
- `pythagorean_sq` depends on `propext` and `Classical.choice`. The gates allow both. The lemmas that use `ac_rfl` show the same pair, so it is the likely source.
- `OrderedField` does not say `0⁻¹ = 0`, which Lean's `grind` field class needs. See the roadmap's S3 and **Next session**.
- CI builds only the root package, so nothing checks `FromScratch/` automatically.

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | The approved plan |
| [02-implementation.md](02-implementation.md) | What was written and the gate results |
| [03-review.md](03-review.md) | First independent review: no blocking or high findings |
| [04-implementation.md](04-implementation.md) | Fixes for the review's findings |
| [05-review.md](05-review.md) | Re-check of the fixes: passed |
