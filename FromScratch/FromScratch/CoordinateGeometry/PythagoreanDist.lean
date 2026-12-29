/-
The Pythagorean theorem for lengths in the real plane.

Builds on `PythagoreanSq.lean` and `Distance.lean`.
-/
import FromScratch.CoordinateGeometry.Distance
import FromScratch.CoordinateGeometry.PythagoreanSq

namespace FromScratch

/-- **Pythagorean theorem for lengths.** If the legs `C → A` and `C → B` of the
triangle `A B C` are orthogonal, then the square on the length of `AB` is the
sum of the squares on the lengths of `AC` and `BC`. -/
theorem pythagorean_dist (A B C : Point Real)
    (right : dot (A - C) (B - C) = 0) :
    dist A B * dist A B = dist A C * dist A C + dist B C * dist B C := by
  rw [dist_mul_self, dist_mul_self, dist_mul_self]
  exact pythagorean_sq A B C right

end FromScratch
