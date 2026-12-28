# 006: Roadmap S3, the reals as an ordered field

**Status:** done (2026-12-27). Gates G1–G6 pass, with one low review finding open.

## Goal

Session S3 of the [roadmap](../ROADMAP.md): order and inverses for the reals, giving `OrderedField Real`.

## Current state

- [Real/Order.lean](../../FromScratch/FromScratch/Real/Order.lean): `CauSeq.Positive`, `Real.Pos`, `<` and `≤`, `ofRat_lt`, `ofRat_le`, `mk_eq_zero`.
- [Real/Field.lean](../../FromScratch/FromScratch/Real/Field.lean): inverses, `instance : OrderedField Real`, `ofRat_inv`, `ofRat_div`, `exists_rat_near`, `exists_rat_pos_lt`.
- [Tests/Level2.lean](../../FromScratch/Tests/Level2.lean) pins the statements, and checks that `1/(n+1)` is not a positive real although every term is positive.

## Things to know

- `x < y` is `Real.Pos (y - x)` by definition, and `x ≤ y` is `x < y ∨ x = y`. `Real.Pos (Real.mk a)` is `CauSeq.Positive a`, so to prove an inequality, give `δ` and `N` and state the term with `show`.
- `x⁻¹` is chosen by `Classical.choose`, so it does not unfold to a sequence. Identify an inverse with `CommRing.inv_unique`.
- `x - y` on sequences is `a n + -b n`, as in S2.
- There is no `push_neg` without Mathlib. `positive_or_negative` negates `TendsZero` with `simpa only [...]` and `Classical.not_forall`.

## Open

Review finding 2 (low): there is no lemma that a sequence's terms converge to its real, nor that non-negative terms give a non-negative real. See [03-review.md](03-review.md).

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | The approved plan |
| [02-implementation.md](02-implementation.md) | What was written and the gate results |
| [03-review.md](03-review.md) | First independent review: three low findings |
| [04-implementation.md](04-implementation.md) | Fixes for two of them |
| [05-review.md](05-review.md) | Re-check of the fixes: passed |
