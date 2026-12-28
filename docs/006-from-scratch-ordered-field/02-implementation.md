# 02 Implementation

## What was written

- [Real/Order.lean](../../FromScratch/FromScratch/Real/Order.lean) (new): `CauSeq.Positive`, `Real.Pos`, the order and its laws, and `ofRat_lt` / `ofRat_le`.
- [Real/Field.lean](../../FromScratch/FromScratch/Real/Field.lean) (new): reciprocals of Cauchy sequences, inverses, `instance : OrderedField Real`, `ofRat_inv` / `ofRat_div`, `exists_rat_near`, `exists_rat_pos_lt`.
- [Real/RatAbs.lean](../../FromScratch/FromScratch/Real/RatAbs.lean): `Rat.bounds_of_abs_lt`, which turns `|a| < b` into `-b < a` and `a < b`.
- [Algebra/CommRing.lean](../../FromScratch/FromScratch/Algebra/CommRing.lean): ring facts the order laws need (`sub_self`, `sub_zero`, `neg_sub`, `sub_add_sub_cancel`, `inv_unique` and so on).
- [Tests/Level2.lean](../../FromScratch/Tests/Level2.lean): the S3 checks.

## The construction

- A real is positive when its sequence is eventually at least some rational `δ > 0`. The order needs only four facts about this: sums and products of positives are positive, `0` is not, and every real is positive, zero or the negative of a positive.
- The last fact and the inverses share one lemma, `CauSeq.positive_or_negative`: a Cauchy sequence that does not tend to zero ends up a fixed distance from zero, on one side.
- `x⁻¹` picks, by `Classical.choose`, a `y` with `x * y = 1`. Only existence had to be proved, not that termwise inversion respects the quotient.

## Departure from the plan

The plan said `Algebra/` would not change. The roadmap's standing rule is that facts following from the ring axioms go in `CommRing.lean`, so the new ring facts went there. Only theorems were added.

## Gate results, before review

| Gate | Result |
| --- | --- |
| G1 | `lake build --wfail` and `lake test` pass |
| G2 | no `require`, no `import Mathlib` |
| G3 | no `sorry`, `axiom` or `native_decide` in code; axiom checks pass |
| G4 | the `globs` cover the new files; a temporary file containing `sorry` in `Real/` failed the build |
| G5 | headline statements restated in `Tests/Level2.lean` |
| S3 | `OrderedField Real` compiles; `ofRat` preserves order; rationals come arbitrarily close; Archimedean |

The S1 rule of no `grind` or `omega` in `Algebra/` and `Level1/` still holds.
