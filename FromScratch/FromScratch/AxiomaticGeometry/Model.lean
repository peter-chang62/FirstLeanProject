/-
The coordinate plane over the reals is a model of the axioms of `Axioms.lean`,
so they do not contradict each other.

Points are the points of `CoordinateGeometry/` and the distance is `dist`. The
proofs of the axioms are in `Model/`; this file puts them together.

Builds on `Axioms.lean` and `Model/`.
-/
import FromScratch.AxiomaticGeometry.Axioms
import FromScratch.AxiomaticGeometry.Model.Angles

namespace FromScratch

/-! ### The model -/

/-- The real coordinate plane, as a geometry in the sense of the axioms. -/
noncomputable def coordinatePlane : Geometry Real where
  Point := Point Real
  Line := Model.Line
  dist := dist
  pt := Model.pt
  angleCong := Model.AngleCong
  dist_nonneg := dist_nonneg
  dist_comm := Model.dist_comm
  dist_eq_zero := Model.dist_eq_zero
  line_exists := Model.line_exists
  line_unique := Model.line_unique
  ruler := Model.ruler
  triangle := Model.triangle
  triangle_eq := Model.triangle_eq
  angle_refl := Model.angle_refl
  angle_symm := Model.angle_symm
  angle_trans := Model.angle_trans
  angle_swap := Model.angle_swap
  angle_ray := Model.angle_ray
  sas := Model.sas

/-- In the coordinate plane, a right angle in the sense of the axioms is exactly
a pair of orthogonal arms, as in `pythagorean_sq`. -/
theorem coordinatePlane_rightAngle_iff (A O B : Point Real) :
    coordinatePlane.RightAngle A O B ↔ A ≠ O ∧ B ≠ O ∧ dot (A - O) (B - O) = 0 :=
  Model.rightAngle_iff A O B

end FromScratch
