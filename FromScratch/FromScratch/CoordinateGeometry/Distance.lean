/-
Distance in the real plane.

Builds on `Point.lean` and `Reals/Sqrt.lean`.
-/
import FromScratch.CoordinateGeometry.Point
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

end FromScratch
