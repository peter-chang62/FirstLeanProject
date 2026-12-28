# 01 Plan (approved): S2: real numbers, ring structure

## Context

S1 is done: `FromScratch/` has the `CommRing` / `OrderedField` interfaces and `pythagorean_sq`. [docs/ROADMAP.md](../ROADMAP.md) names S2 next: build the reals as Cauchy sequences of rationals, without Mathlib, and show they form a commutative ring, so that `pythagorean_sq` applies to `Point Real`. S3 to S5 build on these definitions. S2 is `done` only when gates G1–G6 pass.

I type-checked the riskiest steps from stdin (nothing written): the triangle inequality and `abs_mul` for `Rat.abs`, the ε/2B bound for products, `1/(n+1) → 0`, and the `Quotient` functions.

## Files to add (in `FromScratch/`)

```
FromScratch/Real/RatAbs.lean   abs_add_le, abs_mul, abs_sub_le for core's Rat.abs
FromScratch/Real/Cauchy.lean   IsCauchy, TendsZero, CauSeq, bounds, sequence operations, Equiv
FromScratch/Real/Basic.lean    Real, operations, ofRat, instance CommRing Real
Tests/Level2.lean
```

The globs in `lakefile.toml` pick these up, so no configuration changes.

**Definitions**
- `IsCauchy f`: for every `ε > 0` there is `N` with `(f m - f n).abs < ε` for all `m, n ≥ N`.
- `TendsZero f`: for every `ε > 0` there is `N` with `(f n).abs < ε` for all `n ≥ N`.
- `CauSeq`: a sequence with its `IsCauchy` proof. `a ≈ b` means `TendsZero (a - b)`.
- `Real`: `Quotient` of `CauSeq`. `ofRat q` is the constant sequence.

**Proof steps**
1. Absolute value: reuse core's `Rat.abs` (it already has `abs_nonneg`, `abs_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_eq_zero_iff`) and add only the missing lemmas.
2. `≈` is an equivalence (transitivity by ε/2).
3. Every Cauchy sequence is bounded (take `ε = 1`, then a bound for the finite prefix by induction).
4. Sums, negations and products of Cauchy sequences are Cauchy, and respect `≈`. Products use the bounds from step 3.
5. Lift with `Quotient.liftOn` / `liftOn₂`; `a - b` is `a + -b`. Each ring law follows from the same law on `Rat`, term by term.

`grind` and `omega` are allowed here (roadmap, "Proof style": only S1's files ban them).

**Tests** (`Tests/Level2.lean`)
- `CommRing Real` is found by instance search.
- `ofRat` preserves `0 1 + × − neg`, is injective, and `(0 : Real) ≠ 1`.
- The quotient identifies sequences: `1/(n+1)`, which is never zero, equals `0`. A definition that only compared sequences term by term would fail this.
- `pythagorean_sq` on `Point Real`: stated generally, on the 3-4-5 triangle with the right angle proved, and a non-right triangle where the equation fails.
- G5: `example`s restating the headline results (`ofRat` facts, `0 ≠ 1`, `pythagorean_sq` over `Real`).
- G3: `#guard_msgs` + `#print axioms` for the `CommRing Real` instance and the `ofRat` theorems.

## Then

1. **Gates.** In `FromScratch/`: `lake build --wfail`, `lake test`; search for `require`, `import Mathlib`, `sorry`, `axiom`, `native_decide`. Root `lake build` and `lake test` still pass.
2. **G6 review:** a fresh agent (not a fork, same model or stronger), read-only, with a neutral brief: the S2 section, the gates, the changed files. Fix and re-review until no blocking or high findings; after three rounds, ask you.
3. **Records**, after the review passes:
   - `docs/005-from-scratch-reals/`: `README.md`, `01-plan.md`, `02-implementation.md`, `03-review.md` (more phases if needed).
   - `docs/ROADMAP.md`: status table, **Next session** (S3), link S2's source, change log for any deviation (including the use of `Rat.abs`).
   - `docs/README.md`: index row for 005.
   - `CLAUDE.md`: add `Real/` to the architecture line.

## Not included

- Order, inverses and the Archimedean property (S3).
- A commit: changes are left uncommitted.

## Verification

Step 1 above: the gate commands must pass with no warnings, and the searches must find nothing in code.
