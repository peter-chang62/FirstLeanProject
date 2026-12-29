# Distance in the real plane

Source: [Distance.lean](../../FromScratch/FromScratch/CoordinateGeometry/Distance.lean)

## Strategy

The squared distance of [Point.lean](../../FromScratch/FromScratch/CoordinateGeometry/Point.lean) works over any commutative ring. To get an actual length one needs a square root, so this file works over the real numbers. These are the project's *own* real numbers, [built from the rationals](../Reals/Definition.md), not a library's. Their square root is explained in [Sqrt](../Reals/Sqrt.md).

1. A squared distance is never negative, because it is a sum of two squares.
2. So it has a square root, and `dist A B` is defined to be that root.
3. Two facts follow at once: `dist A B` ≥ 0, and `dist A B` · `dist A B` = `distSq A B`.

The [theorem for lengths](PythagoreanDist.md) needs only the second fact. The first is used later, for [the model of the geometry axioms](../AxiomaticGeometry/Model.md).

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax used here.

```lean
/-
Distance in the real plane.

Builds on `Point.lean` and `Reals/Sqrt.lean`.
-/
import FromScratch.CoordinateGeometry.Point
import FromScratch.Reals.Sqrt

namespace FromScratch
```

A comment describing the file, two imports (points, and square roots of reals), and the namespace.

```lean
/-- A squared distance is never negative, in any ordered field. -/
theorem distSq_nonneg {F : Type} [OrderedField F] (A B : Point F) :
    0 ≤ distSq A B :=
  OrderedField.add_nonneg (OrderedField.mul_self_nonneg _)
    (OrderedField.mul_self_nonneg _)
```

- `distSq_nonneg`: for points over any ordered field F, `0 ≤ distSq A B`.
- There is no `by` here: the proof names the fact directly. `OrderedField.add_nonneg` says that a sum of two non-negative numbers is non-negative.
- Its two inputs are proofs that each summand is non-negative, both given by `OrderedField.mul_self_nonneg` (a square is never negative). The `_` lets Lean fill in which number is squared: first the difference of the x coordinates, then that of the y coordinates.
- Both facts are proved in [OrderedField.lean](../Algebra/OrderedField.md).

```lean
/-- The distance between two points of the real plane. -/
noncomputable def dist (A B : Point Real) : Real := Real.sqrt (distSq A B)
```

- `dist A B` is the square root of `distSq A B`. `Real.sqrt` is the project's square root.
- `noncomputable` is there because the square root, as defined here, cannot be run as a program: it is chosen from a proof that a root exists.

```lean
theorem dist_nonneg (A B : Point Real) : 0 ≤ dist A B :=
  Real.sqrt_nonneg _
```

A distance is never negative, because a square root (`Real.sqrt_nonneg`) never is.

```lean
theorem dist_mul_self (A B : Point Real) : dist A B * dist A B = distSq A B :=
  Real.sqrt_mul_sqrt (distSq_nonneg A B)

end FromScratch
```

- The distance times itself is the squared distance.
- `Real.sqrt_mul_sqrt` says that √x · √x = x when x ≥ 0. Its input is the proof that the squared distance is non-negative, `distSq_nonneg A B`.
- The last line closes the namespace.
