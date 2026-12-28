/-
Tests for `pythagorean`. Every check runs at compile time,
so `lake test` fails if any of them stops holding.

Builds on `Pythagorean.lean` and Mathlib's Euclidean geometry.
-/
import Pythagorean
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle

open scoped RealInnerProductSpace Real EuclideanGeometry

/-- The ordinary Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Coordinate formula for squared distance in the plane. -/
theorem dist_sq_plane (a b c d : ℝ) :
    dist (!₂[a, b] : Plane) !₂[c, d] ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-! ### Concrete triangles -/

-- 3-4-5: the theorem gives the hypotenuse from the two legs.
example : dist (!₂[3, 0] : Plane) !₂[0, 4] = 5 := by
  have h := pythagorean (!₂[3, 0] : Plane) !₂[0, 4] !₂[0, 0]
    (by simp [PiLp.inner_apply, Fin.sum_univ_two])
  rw [dist_sq_plane 3 0 0 0, dist_sq_plane 0 4 0 0] at h
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by rw [h]; norm_num)

-- 5-12-13, with the right angle away from the origin.
example : dist (!₂[6, 1] : Plane) !₂[1, 13] = 13 := by
  have h := pythagorean (!₂[6, 1] : Plane) !₂[1, 13] !₂[1, 1]
    (by norm_num [PiLp.inner_apply, Fin.sum_univ_two])
  rw [dist_sq_plane 6 1 1 1, dist_sq_plane 1 13 1 1] at h
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by rw [h]; norm_num)

/-! ### Edge case -/

-- A leg of length zero (`A = C`) is still covered.
example (B C : Plane) : dist C B ^ 2 = dist C C ^ 2 + dist B C ^ 2 :=
  pythagorean C B C (by simp)

/-! ### The right angle is necessary -/

-- Here the angle at `C` is not right, and the equation is false.
example :
    ¬ (dist (!₂[1, 0] : Plane) !₂[2, 0] ^ 2 =
        dist (!₂[1, 0] : Plane) !₂[0, 0] ^ 2 +
          dist (!₂[2, 0] : Plane) !₂[0, 0] ^ 2) := by
  rw [dist_sq_plane, dist_sq_plane, dist_sq_plane]
  norm_num

/-! ### Agreement with Mathlib -/

-- A right angle in Mathlib's sense (`∠ A C B = π / 2`) satisfies our hypothesis.
example (A B C : Plane) (hC : ∠ A C B = π / 2) :
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2 :=
  pythagorean A B C
    ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr hC)

-- Mathlib's own theorem reaches the same conclusion from the same hypothesis.
example (A B C : Plane) (hC : ∠ A C B = π / 2) :
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2 := by
  simpa only [sq] using
    (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).mpr hC

/-! ### No `sorry`, no extra axioms -/

/-- info: 'pythagorean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pythagorean
