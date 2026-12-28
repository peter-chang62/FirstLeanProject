# 01 Plan

S7: coordinate model of the Level 3 axioms. Approved by the user before implementation. Paths are as in the repository.

## Context

`pythagorean_synthetic` (S6) is proved from the axioms of `Geometry F`, but nothing in the repository shows those axioms can all hold at once. S7 is the last roadmap session: build `coordinatePlane : Geometry Real` on the real coordinate plane, which completes Level 3. No axiom changes are expected (the S6 review found them all true in a Mathlib model).

## New file: `FromScratch/FromScratch/Level3/Model.lean`

Imports `Level3/Pythagorean` (for the theorem's vocabulary, via `Axioms`) and `Real/Pythagorean` (for `dist`). Points are `Point Real`, distance is `FromScratch.dist`.

**Definitions**
- `Line`: `base : Point Real`, `dir : Point Real`, `unit : dot dir dir = 1`.
- `pt l t = ⟨base.x + t * dir.x, base.y + t * dir.y⟩`.
- `angleCong A O B A' O' B'`: all four arms have distinct endpoints, **and** `dot (A-O) (B-O) * (dist O' A' * dist O' B') = dot (A'-O') (B'-O') * (dist O A * dist O B)`.

**Algebra helper.** A file-local `Lean.Grind.CommRing Real` instance, so `grind` can do the identities (Lagrange, law of cosines). Only the ring class, so `0⁻¹ = 0` and `OrderedField` are untouched. `grind` is used for arithmetic only. If the instance proves awkward, fall back to `simp only` + `ac_rfl` as in `Algebra/CommRing.lean`.

**Proof of each axiom**

| Fields | Route |
| --- | --- |
| `dist_nonneg`, `dist_comm`, `dist_eq_zero` | `Real.sqrt_nonneg`; `distSq` is symmetric; `dist_mul_self` + `add_eq_zero_of_nonneg` + `eq_zero_of_mul_eq_zero`, and `Real.sqrt_unique` for the converse |
| `line_exists` | direction `(B - A) / dist A B`, coordinates `0` and `dist A B` |
| `line_unique` | with `A ≠ B` on `l`, the points of `l` are exactly `A + λ (B - A)`, which does not mention `l` |
| `ruler` | `distSq = (s - t)²`, then `Real.sqrt_unique` with `abs (s - t)` |
| `triangle` | Lagrange gives `u·v ≤ \|u\|\|v\|`, so `\|u+v\|² ≤ (\|u\|+\|v\|)²`, then "squaring keeps order" |
| `triangle_eq` | equality forces `u·v = \|u\|\|v\|`, so the cross product is 0 (Lagrange); `B` is then on the unit-direction line from `A` to `C` |
| `angle_refl`, `angle_symm`, `angle_swap` | immediate from the definition |
| `angle_trans` | multiply by the middle arm product (non-zero) and cancel with `mul_right_cancel` |
| `angle_ray` | `0 < (a-o)(a'-o)` gives `(a-o)·\|a'-o\| = (a'-o)·\|a-o\|` |
| `sas` | congruence gives `c' = k² c` for the dot products; the law of cosines gives `A'B' = k·AB`, then the second angle is direct algebra |

**Also prove** (beyond the gate, log it): `coordinatePlane_rightAngle_iff`, that `RightAngle A O B ↔ A ≠ O ∧ B ≠ O ∧ dot (A - O) (B - O) = 0`. It ties the synthetic right angle to Level 1's orthogonality and gives the negative test for free. Forward: the two angle cosines are negatives of each other and equal, so the dot product is 0. Backward: `line_exists` for `O`, `B`.

## Other changes

- `Algebra/OrderedField.lean`: add the general facts missing today: `le_of_mul_self_le` (squaring keeps order for non-negatives), `abs a * abs a = a * a`, `0 < x * y → x * abs y = y * abs x`, and a `sub_pos` helper.
- `Tests/Level3.lean`: import `Model`, and drop the "no model yet" note.
  - Pin the model so it cannot be swapped for a degenerate one: `Point`, `Line`, `pt`, `dist`, `angleCong` by `rfl`/`Iff.rfl`.
  - `coordinatePlane : Geometry Real` restated.
  - `(1,0),(0,0),(0,1)` is a right angle; `(1,0),(0,0),(1,1)` is not.
  - Distance from `(0,0)` to `(3,4)` is 5.
  - `pythagorean_synthetic coordinatePlane` applied to the right triangle.
  - `#guard_msgs` + `#print axioms` for `coordinatePlane` and `coordinatePlane_rightAngle_iff`.
- Comments and docs that say there is no model: header of `Level3/Axioms.lean` (comment only), `CLAUDE.md` architecture paragraph (`Level3/` now also uses `Real/`), root `README.md` if it says so.

## Session records (required by the roadmap)

- `docs/010-from-scratch-model/`: `01-plan.md`, `02-implementation.md`, `03-review.md` (plus further rounds), `README.md`.
- `docs/ROADMAP.md`: S7 status and record link, replace the S7 spec with links to source, rewrite **Next session** (all sessions done), change log entry for the extra theorem.
- `docs/README.md`: new index row.

## Verification

In `FromScratch/`:
1. `lake build --wfail` and `lake test` (G1).
2. Search: no `require`, no `import Mathlib`, no `sorry`/`axiom`/`native_decide` (G2, G3). G4 and G5 hold through the existing globs and the new tests.
3. G6: a fresh reviewer agent (not a fork, same model strength, read-only) with a neutral brief pointing at the S7 section, the gates and the changed files. Fix and re-check until no blocking or high findings remain; after three rounds, ask you. S7 is marked `done` only then.

Nothing is committed unless you ask.
