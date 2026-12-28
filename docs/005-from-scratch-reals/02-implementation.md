# 02 Implementation

## What was written

The files listed in [01-plan.md](01-plan.md), with the definitions as planned.

## The construction

- [RatAbs.lean](../../FromScratch/FromScratch/Real/RatAbs.lean): the triangle inequality and `|ab| = |a||b|` for core's `Rat.abs`.
- [Cauchy.lean](../../FromScratch/FromScratch/Real/Cauchy.lean): `IsCauchy`, `TendsZero`, `CauSeq`. A Cauchy sequence is bounded, which is what makes products work: `abs_mul_lt_half` handles one factor bounded by `B` and the other below `ε / 2B`, for both "products are Cauchy" and "products respect equivalence".
- [Basic.lean](../../FromScratch/FromScratch/Real/Basic.lean): `Real` is the quotient. Every ring law is the matching `Rat` law applied term by term (`Real.mk_congr`). `ofRat` is injective because a constant sequence that tends to zero is zero.

## Problems met

- `have null : TendsZero (fun _ => p - q) := exact h` timed out: Lean tried to find the two sequences by unfolding rational subtraction. Stating it as `CauSeq.Equiv (CauSeq.const p) (CauSeq.const q)` is immediate.
- Real subtraction is `a + -b` in every term, which is not `rfl`-equal to `Rat` subtraction. The tests rewrite with `Rat.sub_eq_add_neg`.

## Gate results, before review

| Gate | Result |
| --- | --- |
| G1 | `lake build --wfail` and `lake test` pass, from a clean build |
| G2 | no `require`, no `import Mathlib` |
| G3 | no `sorry`, `axiom` or `native_decide` in code; axiom checks pass |
| G4 | the `globs` are unchanged and cover the new files |
| G5 | headline statements restated in [Tests/Level2.lean](../../FromScratch/Tests/Level2.lean) |
| S2 | `CommRing Real` compiles; `ofRat` preserves `0 1 + ×` and is injective; `0 ≠ 1`; `pythagorean_sq` applies to `Point Real` |

The root package still passed `lake build` and `lake test`.
