# 01 Plan (approved): S4: square roots and lengths

## Context

S4 of [docs/ROADMAP.md](../ROADMAP.md). S1–S3 gave `pythagorean_sq` and `OrderedField Real`. This session adds `sqrt` and `dist` on the reals and proves the Level 2 theorem:

```lean
theorem pythagorean_dist (A B C : Point Real) (right : dot (A - C) (B - C) = 0) :
    dist A B * dist A B = dist A C * dist A C + dist B C * dist B C
```

Paths below are inside `FromScratch/`. No `require`, `sorry`, `axiom` or `native_decide`.

## Design

**`FromScratch/Algebra/OrderedField.lean`** (no `grind`/`omega`): general lemmas from the interface.
`neg_nonneg_of_nonpos`, `add_nonneg`, `mul_self_nonneg`, `add_eq_zero` for non-negatives, `mul_eq_zero`, and `mul_self_inj` (`0 ≤ a`, `0 ≤ b`, `a*a = b*b` → `a = b`; this is uniqueness of the non-negative root).

**`FromScratch/Real/Cauchy.lean`**: move `reciprocal`, `reciprocal_pos`, `reciprocal_tendsZero` here from `Tests/Level2.lean`.

**`FromScratch/Real/Order.lean`**
- `Real.mk_nonneg`: all terms `≥ 0` → `0 ≤ mk a` (the gap the roadmap names).
- A converse for the proof below: if `0 ≤ mk a`, then for each `ε > 0` the terms are eventually above `-ε`.

**`FromScratch/Real/Sqrt.lean`** (new)
- `exists_rat_sq_near`: for rationals `c ≥ 0`, `ε > 0`, some `s ≥ 0` has `|s² − c| ≤ ε`. Take a step `h = reciprocal k` small enough and the last multiple `s = m·h` with `s² ≤ c`.
- `sₙ` is such an `s` for `c = max(xₙ, 0)`, `ε = 1/(n+1)`. It is Cauchy because `|a−b|² ≤ |a²−b²|` for `a, b ≥ 0`.
- `Real.exists_sqrt`: `0 ≤ x` → `∃ y, 0 ≤ y ∧ y * y = x`.
- `Real.sqrt x`: chosen from `exists_sqrt` when `0 ≤ x`, else `0`. Choosing avoids proving it respects the quotient (as for `⁻¹`), and gives the same values as the roadmap's sequence.
- `Real.sqrt_nonneg`, `Real.sqrt_mul_sqrt`, `Real.sqrt_unique`, `Real.sqrt_of_nonpos`.

**`FromScratch/Real/Pythagorean.lean`** (new; imports `Sqrt` and `Level1/Pythagorean`)
`distSq_nonneg`, `noncomputable def dist`, `dist_nonneg`, `dist_mul_self`, `pythagorean_dist` (rewrite the three squares, then `pythagorean_sq`).

## Tests (`Tests/Level2.lean`)

- Gates: `sqrt 2 * sqrt 2 = 2`; `sqrt 2 ≠ ofRat q` for every `q` (by descent: no naturals `a² = 2b²` with `b > 0`); `dist = 5` on the existing 3-4-5 triangle.
- `pythagorean_dist` applied to that triangle; the equation fails on the non-right triangle.
- `sqrt 0 = 0`, `sqrt (-1) = 0`.
- Each headline statement restated as an `example` (G5) with a `#guard_msgs` + `#print axioms` check (G3).
- Delete the moved `reciprocal` definitions and use the library's.

## Review and records

1. Gates G1–G5, then G6: a fresh read-only reviewer agent on this model, with a neutral brief (roadmap S4, the gates, the changed files). Fix and re-review until no blocking or high findings; ask you after three rounds.
2. `docs/007-from-scratch-square-roots/`: `README.md`, `01-plan.md`, implementation and review phase files; add the row to `docs/README.md`.
3. `docs/ROADMAP.md`: status table, Next session → S5 (it still needs that a sequence's terms converge to its real), replace the S4 code block with source links while keeping its gates, change log.
4. `CLAUDE.md`: mention square roots and `pythagorean_dist` in the architecture line.

No commit unless you ask.

## Verification

In `FromScratch/`:

```bash
lake build --wfail
lake test
```

Plus searches showing no `require`, `import Mathlib`, `sorry`, `axiom` or `native_decide`, no `grind`/`omega` calls in `Algebra/` or `Level1/`, and `git status` showing `scratch/` untouched.
