/-
Distance in the real plane, and the Pythagorean theorem for lengths.

Builds on `SquaredDistance.lean` and `Reals/Sqrt.lean`.
-/
import FromScratch.CoordinateGeometry.SquaredDistance
import FromScratch.Reals.Sqrt

namespace FromScratch

/-- A squared distance is never negative, in any ordered field. -/
theorem distSq_nonneg {F : Type} [OrderedField F] (A B : Point F) :
    0 ≤ distSq A B :=
  OrderedField.add_nonneg (OrderedField.mul_self_nonneg _)
    (OrderedField.mul_self_nonneg _)

/-- The distance between two points of the real plane. -/
noncomputable def dist (A B : Point Real) : Real := Real.sqrt (distSq A B)

theorem dist_nonneg (A B : Point Real) : 0 ≤ dist A B :=
  Real.sqrt_nonneg _

theorem dist_mul_self (A B : Point Real) : dist A B * dist A B = distSq A B :=
  Real.sqrt_mul_sqrt (distSq_nonneg A B)

/-- **Pythagorean theorem for lengths.** If the legs `C → A` and `C → B` of the
triangle `A B C` are orthogonal, then the square on the length of `AB` is the
sum of the squares on the lengths of `AC` and `BC`. -/
theorem pythagorean_dist (A B C : Point Real)
    (right : dot (A - C) (B - C) = 0) :
    dist A B * dist A B = dist A C * dist A C + dist B C * dist B C := by
  rw [dist_mul_self, dist_mul_self, dist_mul_self]
  exact pythagorean_sq A B C right

end FromScratch
