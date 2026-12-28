/-
The Pythagorean theorem, for points in any real inner product space.

Builds on Mathlib's inner product spaces.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Pythagorean theorem.** If the triangle `A B C` has a right angle at `C`
(the legs `C → A` and `C → B` are orthogonal), then the square of the
hypotenuse `AB` is the sum of the squares of the legs `AC` and `BC`. -/
theorem pythagorean (A B C : V) (h : ⟪A - C, B - C⟫ = 0) :
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2 := by
  -- The hypotenuse is the difference of the two legs.
  have legs : A - B = (A - C) - (B - C) := by abel
  -- Write distances as norms, then expand ‖u - v‖² = ‖u‖² - 2⟪u, v⟫ + ‖v‖².
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, legs, norm_sub_sq_real, h]
  -- The cross term is now 2 * 0.
  ring
