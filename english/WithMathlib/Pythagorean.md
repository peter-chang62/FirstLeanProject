# The Pythagorean theorem with Mathlib

Source: [Pythagorean.lean](../../WithMathlib/Pythagorean.lean)

## Strategy

**Mathlib** is the large community library of mathematics for Lean. This file shows how short the theorem is when a library has already built the real numbers, vector spaces and inner products. It is independent of everything under `FromScratch/`.

**What it proves.** Let V be any real inner product space, of any dimension. If the points A, B, C of V satisfy ⟨A − C, B − C⟩ = 0, then

> dist(A, B)² = dist(A, C)² + dist(B, C)².

**Idea of the proof.** Put u = A − C and v = B − C. Then A − B = u − v, distances are norms of differences, and

> ‖u − v‖² = ‖u‖² − 2⟨u, v⟩ + ‖v‖².

The middle term is zero.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
The Pythagorean theorem, for points in any real inner product space.

Builds on Mathlib's inner product spaces.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
```

A comment describing the file, and the import of Mathlib's theory of inner product spaces.

```lean
open scoped RealInnerProductSpace
```

Switches on the notation `⟪u, v⟫` for the real inner product.

```lean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
```

- `{V : Type*}`: let V be a set.
- `[NormedAddCommGroup V]`: its elements can be added and subtracted, and have a norm, so there is a distance between them.
- `[InnerProductSpace ℝ V]`: it is a real vector space with an inner product that gives that norm.
- `variable` means these assumptions apply to the theorem below.

```lean
/-- **Pythagorean theorem.** If the triangle `A B C` has a right angle at `C`
(the legs `C → A` and `C → B` are orthogonal), then the square of the
hypotenuse `AB` is the sum of the squares of the legs `AC` and `BC`. -/
theorem pythagorean (A B C : V) (h : ⟪A - C, B - C⟫ = 0) :
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2 := by
```

- The theorem is named `pythagorean`. A, B, C are elements of V, serving as points.
- `h` is the hypothesis: the inner product of the two legs is zero.
- The conclusion uses Mathlib's `dist` and the power `^ 2`.

```lean
  -- The hypotenuse is the difference of the two legs.
  have legs : A - B = (A - C) - (B - C) := by abel
```

- The first line is a comment.
- `have legs` records that A − B = (A − C) − (B − C).
- `by abel` proves it: `abel` is a Mathlib tactic for identities about addition and subtraction.

```lean
  -- Write distances as norms, then expand ‖u - v‖² = ‖u‖² - 2⟪u, v⟫ + ‖v‖².
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, legs, norm_sub_sq_real, h]
```

The first line is a comment. The `rw` applies these equations in turn:

1. `dist_eq_norm` (three times): dist(P, Q) = ‖P − Q‖. After this all three distances are norms.
2. `legs`: in the hypotenuse, A − B becomes (A − C) − (B − C).
3. `norm_sub_sq_real`: the expansion of ‖u − v‖² shown above, with u = A − C and v = B − C.
4. `h`: ⟨u, v⟩ becomes 0.

```lean
  -- The cross term is now 2 * 0.
  ring
```

The left side is now ‖u‖² − 2·0 + ‖v‖², and the right side is ‖u‖² + ‖v‖². `ring`, a Mathlib tactic for algebraic identities, shows that they are equal.
