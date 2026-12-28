# 02 Implementation

## What was written

The files listed in [01-plan.md](01-plan.md), plus a mention of the new package and its commands in [CLAUDE.md](../../CLAUDE.md). The definitions and the theorem statement are the roadmap's, unchanged.

## The proof

With legs `u = A - C` and `v = B - C`, the hypotenuse is `u - v` (`CommRing.sub_sub_sub_cancel`). The identity `(a - b)² + 2ab = a² + b²` (`CommRing.sub_mul_self_add`), applied to each coordinate, gives `distSq A B + 2 (u · v) = distSq A C + distSq B C`. The hypothesis removes the middle term.

## Problems met

- One `simp only` call that both multiplied out and moved minus signs outwards left the expression in the wrong shape, because `mul_neg` fired before the product was expanded. It is now two calls.
- `if_neg` and `if_pos` are deprecated in v4.37.1; the tests use `ite_eq_right` and `ite_eq_left`.

## Gate results, before review

| Gate | Result |
| --- | --- |
| G1 | `lake build --wfail` and `lake test` pass |
| G2 | no `require`, no `import Mathlib` |
| G3 | no `sorry`, `axiom` or `native_decide` in code; axiom checks pass |
| G4 | a temporary file with `sorry` in `FromScratch/`, then one in `Tests/`, each failed `lake build --wfail`; both removed |
| G5 | `pythagorean_sq` restated in `Tests/Level1.lean` |
| S1 | both instances compile; the required tests pass; no `grind` or `omega` in `Algebra/` or `Level1/` |

The root package still passed `lake build` and `lake test`.
