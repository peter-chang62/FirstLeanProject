# Points and squared distance

Source: [Point.lean](../../FromScratch/FromScratch/CoordinateGeometry/Point.lean)

## Strategy

This file sets up the coordinate geometry that the first Pythagorean theorem is about. It contains definitions only, no theorems.

- A **point** is a pair (x, y) of elements of a commutative ring R. The same pair also serves as the vector from the origin to the point.
- `A - B` is the coordinatewise difference, the vector from B to A.
- `dot u v` = u.x·v.x + u.y·v.y is the usual dot product.
- `distSq A B` = `dot (A - B) (A - B)` is the *square* of the distance.

Working with any commutative ring, and with squared distances, keeps square roots and real numbers out of the picture. It builds only on [CommRing.lean](../../FromScratch/FromScratch/Algebra/CommRing.lean) ([explained here](../Algebra/CommRing.md)).

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax used here.

```lean
/-
Points of the coordinate plane over a commutative ring, and squared distance.

Builds on `Algebra/CommRing.lean`.
-/
import FromScratch.Algebra.CommRing

namespace FromScratch
```

A comment describing the file, then the import of commutative rings, and the namespace that all declarations below live in.

```lean
/-- A point of the plane, or equally the vector from the origin to it. -/
structure Point (R : Type) where
  x : R
  y : R
```

- `structure Point (R : Type)` declares a new kind of object, a point with coordinates in R.
- `x : R` and `y : R` are its two parts. For a point `A` they are written `A.x` and `A.y`.

```lean
/-- `A - B` is the vector from `B` to `A`. -/
instance {R : Type} [CommRing R] : Sub (Point R) := ⟨fun A B => ⟨A.x - B.x, A.y - B.y⟩⟩
```

- `Sub` is Lean's name for "has a subtraction". This `instance` gives points one, so that `A - B` can be written.
- `⟨fun A B => ...⟩` supplies the subtraction: the function taking A and B to their difference.
- `⟨A.x - B.x, A.y - B.y⟩` is the point with those two coordinates.

```lean
def dot {R : Type} [CommRing R] (u v : Point R) : R := u.x * v.x + u.y * v.y
```

The dot product of u and v. The inputs are two points (read as vectors), and the result is an element of R.

```lean
/-- The square of the distance between two points. -/
def distSq {R : Type} [CommRing R] (A B : Point R) : R := dot (A - B) (A - B)

end FromScratch
```

The squared distance from A to B is the dot product of A − B with itself, that is (A.x − B.x)² + (A.y − B.y)². The last line closes the namespace.
