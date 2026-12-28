# 02 Implementation

Written as the [plan](01-plan.md) describes. Paths are inside `FromScratch/`.

| File | What was added |
| --- | --- |
| [Algebra/OrderedField.lean](../../FromScratch/FromScratch/Algebra/OrderedField.lean) | The first general ordered field lemmas, up to `mul_self_inj` |
| [Real/Cauchy.lean](../../FromScratch/FromScratch/Real/Cauchy.lean) | `reciprocal` and `reciprocal_tendsZero`, moved from the tests |
| [Real/Order.lean](../../FromScratch/FromScratch/Real/Order.lean) | `mk_nonneg`, `eventually_neg_lt_of_nonneg` |
| [Real/Sqrt.lean](../../FromScratch/FromScratch/Real/Sqrt.lean) (new) | Rational approximate roots, `IsCauchy.of_sq_near`, `exists_sqrt`, `Real.sqrt` and its facts |
| [Real/Pythagorean.lean](../../FromScratch/FromScratch/Real/Pythagorean.lean) (new) | `distSq_nonneg`, `dist`, `pythagorean_dist` |
| [Tests/Level2.lean](../../FromScratch/Tests/Level2.lean) | S4 gate tests, restated statements, axiom checks |

## Snags

- Core has no lemma `q * q.den = q.num`. The √2 test gets it from `Rat.num_divInt_den` and `Rat.divInt_eq_div`.
- `ac_rfl` did not reorder a product of `Rat`s; `grind` did.
- A chain `split <;> split <;> …` fails once a goal has no `if` left. Use `repeat' split`.

## Gate results

- G1: `lake build --wfail` and `lake test` pass.
- G2: no `require`, no `import Mathlib`.
- G3: no `sorry`, `axiom` or `native_decide`. The new axiom checks show `propext`, `Classical.choice`, `Quot.sound`.
- G4: a temporary unimported file with `sorry` made `lake build --wfail` fail. It was removed.
- G5: the S4 statements are restated in `Tests/Level2.lean`.
- No `grind` or `omega` calls in `Algebra/` or `Level1/`.
