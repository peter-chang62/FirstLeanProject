# 005: Roadmap S2, real numbers as a commutative ring

**Status:** done (2026-12-27). Gates G1–G6 pass.

## Goal

Session S2 of the [roadmap](../ROADMAP.md): real numbers built from Cauchy sequences of rationals, without Mathlib, forming a commutative ring so that `pythagorean_sq` applies to them.

## Current state

- [Real/Basic.lean](../../FromScratch/FromScratch/Real/Basic.lean): `Real`, `ofRat` and `instance : CommRing Real`. `ofRat` preserves `0 1 + × − neg` and is injective.
- [Real/Cauchy.lean](../../FromScratch/FromScratch/Real/Cauchy.lean): `IsCauchy`, `TendsZero`, `CauSeq` and its equivalence.
- [Real/RatAbs.lean](../../FromScratch/FromScratch/Real/RatAbs.lean): the absolute value facts core lacks.
- [Tests/Level2.lean](../../FromScratch/Tests/Level2.lean) pins the statements, applies `pythagorean_sq` to a 3-4-5 triangle, and checks that `1/(n+1)` equals `0` as a real.

## Things to know

- To work with a real, go to a sequence: `Quotient.inductionOn`, then `Real.sound` (show two are equal), `Real.exact` (use an equality) or `Real.mk_congr` (equal term by term).
- There are two absolute values. The sequences use core's `Rat.abs`; `OrderedField` has `FromScratch.abs`. S3 will need a lemma that they agree on `Rat` if it mixes them.
- Real subtraction is `a + -b` term by term. Use `Rat.sub_eq_add_neg` to match `Rat` subtraction.
- Do not ask Lean to see `CauSeq.Equiv` as `TendsZero (fun _ => p - q)` in one step; see [02](02-implementation.md).
- The proof that `1/(n+1)` tends to zero is in the test file. S3 or S4 will likely want it in the library.

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | The approved plan |
| [02-implementation.md](02-implementation.md) | What was written and the gate results |
| [03-review.md](03-review.md) | First independent review: three low findings |
| [04-implementation.md](04-implementation.md) | Fixes for the review's findings |
| [05-review.md](05-review.md) | Re-check of the fixes: passed |
