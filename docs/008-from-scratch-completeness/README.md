# 008: Roadmap S5, completeness

**Status:** done (2026-12-27). Gates G1–G6 pass, with no open review findings. This completes Level 2.

## Goal

Session S5 of the [roadmap](../ROADMAP.md): every Cauchy sequence of reals has a real limit.

## Current state

- [Reals/Completeness.lean](../../FromScratch/FromScratch/Reals/Completeness.lean): `Real.IsCauchySeq`, `Real.TendsTo`, `Real.complete`, `tendsTo_mk`, `tendsTo_unique`, `ofRat_abs`.
- [Reals/Approximation.lean](../../FromScratch/FromScratch/Reals/Approximation.lean): `eventually_near_mk`, which says the terms of a sequence get close to the real it stands for.
- [Algebra/OrderedField.lean](../../FromScratch/FromScratch/Algebra/OrderedField.lean) and [AbsoluteValue.lean](../../FromScratch/FromScratch/Algebra/AbsoluteValue.lean): general facts on `<` and `abs`, including the triangle inequality `abs_add_le` / `abs_sub_le`.
- [Tests/Reals.lean](../../FromScratch/Tests/Reals.lean) pins the statements with the definitions written out, and shows a Cauchy sequence of rationals that tends to `√2`.

## Things to know

- Tolerances are rational (`ofRat ε`). For a real tolerance, pick a smaller rational with `Real.exists_rat_pos_lt`, as one of the tests does.
- `complete` only says that a limit exists. Identify it with `tendsTo_unique`.
- The `OrderedField` lemmas on `abs` hold in any ordered field, so Level 3 can use them for its ruler.

## History

| File | What it covers |
| --- | --- |
| [01-plan.md](01-plan.md) | The approved plan |
| [02-implementation.md](02-implementation.md) | What was written and the gate results |
| [03-review.md](03-review.md) | First independent review: one low finding |
| [04-implementation.md](04-implementation.md) | Fix for the finding |
| [05-review.md](05-review.md) | Re-check of the fix: passed |
