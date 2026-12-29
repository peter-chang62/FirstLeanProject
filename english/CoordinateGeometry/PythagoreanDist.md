# The Pythagorean theorem for lengths

Source: [PythagoreanDist.lean](../../FromScratch/FromScratch/CoordinateGeometry/PythagoreanDist.lean)

## Strategy

**What it proves.** For three points of the real plane with a right angle at C,

> AB · AB = AC · AC + BC · BC,

where AB is now the actual length, the square root of the squared distance.

**Idea of the proof.** Each length times itself is the corresponding squared distance ([Distance.lean](Distance.md)). Replacing all three turns the statement into the theorem for squared distances ([PythagoreanSq.lean](PythagoreanSq.md)). All the real work was done there, and in building the real numbers.

"Right angle at C" again means `dot (A - C) (B - C) = 0`.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
The Pythagorean theorem for lengths in the real plane.

Builds on `PythagoreanSq.lean` and `Distance.lean`.
-/
import FromScratch.CoordinateGeometry.Distance
import FromScratch.CoordinateGeometry.PythagoreanSq

namespace FromScratch
```

A comment describing the file, the imports of the two files just mentioned, and the namespace.

```lean
/-- **Pythagorean theorem for lengths.** If the legs `C → A` and `C → B` of the
triangle `A B C` are orthogonal, then the square on the length of `AB` is the
sum of the squares on the lengths of `AC` and `BC`. -/
theorem pythagorean_dist (A B C : Point Real)
    (right : dot (A - C) (B - C) = 0) :
    dist A B * dist A B = dist A C * dist A C + dist B C * dist B C := by
```

- The theorem is named `pythagorean_dist`.
- `(A B C : Point Real)`: three points of the real plane.
- `right` is the hypothesis that the legs are orthogonal.
- The conclusion is the equation between lengths, with each square written as a product.

```lean
  rw [dist_mul_self, dist_mul_self, dist_mul_self]
  exact pythagorean_sq A B C right

end FromScratch
```

- `rw [dist_mul_self, ...]` uses the fact `dist P Q * dist P Q = distSq P Q` three times, once for each pair of points. The goal becomes `distSq A B = distSq A C + distSq B C`.
- That is exactly the conclusion of `pythagorean_sq` for the reals, so `exact pythagorean_sq A B C right` finishes the proof.
- The last line closes the namespace.
