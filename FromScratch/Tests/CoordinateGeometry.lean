/-
Tests for points, squared distance and distance in the coordinate plane.

Every check runs at compile time, so `lake test` fails if any of them stops
holding.

Builds on `FromScratch/CoordinateGeometry/`.
-/
import FromScratch.Algebra.Int
import FromScratch.Algebra.Rat
import FromScratch.CoordinateGeometry.Distance
import FromScratch.CoordinateGeometry.SquaredDistance

open FromScratch

/-! ### Subtraction goes from the second point to the first -/

example : ((⟨3, 5⟩ : Point Int) - ⟨1, 1⟩).x = 2 := by decide +kernel
example : ((⟨3, 5⟩ : Point Int) - ⟨1, 1⟩).y = 4 := by decide +kernel

/-! ### Known distances -/

example : distSq (⟨0, 0⟩ : Point Rat) ⟨3, 4⟩ = 25 := by decide +kernel
example : distSq (⟨1, 1⟩ : Point Rat) ⟨6, 13⟩ = 169 := by decide +kernel
example : distSq (⟨1 / 2, 0⟩ : Point Rat) ⟨0, 1 / 3⟩ = 13 / 36 := by decide +kernel
example : distSq (⟨-1, -2⟩ : Point Int) ⟨2, 2⟩ = 25 := by decide +kernel
example : distSq (⟨7, -5⟩ : Point Int) ⟨7, -5⟩ = 0 := by decide +kernel

/-! ### A 3-4-5 triangle -/

-- It meets the hypothesis: the angle at `(0, 0)` is right.
example : dot ((⟨3, 0⟩ : Point Rat) - ⟨0, 0⟩) (⟨0, 4⟩ - ⟨0, 0⟩) = 0 := by
  decide +kernel

-- So the theorem splits the squared hypotenuse into the squared legs.
example : distSq (⟨3, 0⟩ : Point Rat) ⟨0, 4⟩ =
    distSq (⟨3, 0⟩ : Point Rat) ⟨0, 0⟩ + distSq (⟨0, 4⟩ : Point Rat) ⟨0, 0⟩ :=
  pythagorean_sq _ _ _ (by decide +kernel)

-- And those three numbers are 25, 9 and 16.
example : distSq (⟨3, 0⟩ : Point Rat) ⟨0, 4⟩ = 25 := by decide +kernel
example : distSq (⟨3, 0⟩ : Point Rat) ⟨0, 0⟩ = 9 := by decide +kernel
example : distSq (⟨0, 4⟩ : Point Rat) ⟨0, 0⟩ = 16 := by decide +kernel

/-! ### The right angle is necessary -/

-- Here the angle at `(0, 0)` is not right,
example : dot ((⟨1, 0⟩ : Point Rat) - ⟨0, 0⟩) (⟨1, 1⟩ - ⟨0, 0⟩) ≠ 0 := by
  decide +kernel

-- and the equation is false.
example : distSq (⟨1, 0⟩ : Point Rat) ⟨1, 1⟩ ≠
    distSq (⟨1, 0⟩ : Point Rat) ⟨0, 0⟩ + distSq (⟨1, 1⟩ : Point Rat) ⟨0, 0⟩ := by
  decide +kernel

/-! ### Pythagoras over the reals -/

/-- The point of the real plane with the same coordinates. -/
def realPoint (P : Point Rat) : Point Real := ⟨Real.ofRat P.x, Real.ofRat P.y⟩

-- Squared distances and dot products of such points are those of the rationals.
theorem distSq_realPoint (A B : Point Rat) :
    distSq (realPoint A) (realPoint B) = Real.ofRat (distSq A B) :=
  Real.mk_congr fun _ => by
    -- Real subtraction adds the negative; say the same for the rationals.
    show (A.x + -B.x) * (A.x + -B.x) + (A.y + -B.y) * (A.y + -B.y) =
      (A.x - B.x) * (A.x - B.x) + (A.y - B.y) * (A.y - B.y)
    simp only [Rat.sub_eq_add_neg]

theorem dot_realPoint (A B C : Point Rat) :
    dot (realPoint A - realPoint C) (realPoint B - realPoint C) =
      Real.ofRat (dot (A - C) (B - C)) :=
  Real.mk_congr fun _ => by
    show (A.x + -C.x) * (B.x + -C.x) + (A.y + -C.y) * (B.y + -C.y) =
      (A.x - C.x) * (B.x - C.x) + (A.y - C.y) * (B.y - C.y)
    simp only [Rat.sub_eq_add_neg]

-- A 3-4-5 triangle meets the hypothesis: the angle at `(0, 0)` is right.
theorem right_345 :
    dot (realPoint ⟨3, 0⟩ - realPoint ⟨0, 0⟩)
      (realPoint ⟨0, 4⟩ - realPoint ⟨0, 0⟩) = 0 := by
  rw [dot_realPoint]
  exact congrArg Real.ofRat (by decide +kernel)

-- So the theorem splits the squared hypotenuse into the squared legs.
example : distSq (realPoint ⟨3, 0⟩) (realPoint ⟨0, 4⟩) =
    distSq (realPoint ⟨3, 0⟩) (realPoint ⟨0, 0⟩) +
      distSq (realPoint ⟨0, 4⟩) (realPoint ⟨0, 0⟩) :=
  pythagorean_sq _ _ _ right_345

-- And the squared hypotenuse is 25, which is not 0.
example : distSq (realPoint ⟨3, 0⟩) (realPoint ⟨0, 4⟩) = Real.ofRat 25 := by
  rw [distSq_realPoint]
  exact congrArg Real.ofRat (by decide +kernel)

example : Real.ofRat 25 ≠ 0 := fun h =>
  absurd (Real.ofRat_injective (q := 0) h) (by decide +kernel)

-- Without the right angle the equation is false.
theorem not_right_distSq : distSq (realPoint ⟨1, 0⟩) (realPoint ⟨1, 1⟩) ≠
    distSq (realPoint ⟨1, 0⟩) (realPoint ⟨0, 0⟩) +
      distSq (realPoint ⟨1, 1⟩) (realPoint ⟨0, 0⟩) := by
  rw [distSq_realPoint, distSq_realPoint, distSq_realPoint, ← Real.ofRat_add]
  intro h
  exact absurd (Real.ofRat_injective h) (by decide +kernel)

/-! ### Pythagoras for lengths -/

-- The hypotenuse of the 3-4-5 triangle has length 5.
example : dist (realPoint ⟨3, 0⟩) (realPoint ⟨0, 4⟩) = Real.ofRat 5 := by
  refine Real.sqrt_unique ?_ ?_
  · rw [← Real.ofRat_zero, Real.ofRat_le]
    decide +kernel
  · rw [← Real.ofRat_mul, distSq_realPoint]
    exact congrArg Real.ofRat (by decide +kernel)

-- The theorem applies to it.
example : dist (realPoint ⟨3, 0⟩) (realPoint ⟨0, 4⟩) *
      dist (realPoint ⟨3, 0⟩) (realPoint ⟨0, 4⟩) =
    dist (realPoint ⟨3, 0⟩) (realPoint ⟨0, 0⟩) *
        dist (realPoint ⟨3, 0⟩) (realPoint ⟨0, 0⟩) +
      dist (realPoint ⟨0, 4⟩) (realPoint ⟨0, 0⟩) *
        dist (realPoint ⟨0, 4⟩) (realPoint ⟨0, 0⟩) :=
  pythagorean_dist _ _ _ right_345

-- Without the right angle the equation for lengths is false too.
example : dist (realPoint ⟨1, 0⟩) (realPoint ⟨1, 1⟩) *
      dist (realPoint ⟨1, 0⟩) (realPoint ⟨1, 1⟩) ≠
    dist (realPoint ⟨1, 0⟩) (realPoint ⟨0, 0⟩) *
        dist (realPoint ⟨1, 0⟩) (realPoint ⟨0, 0⟩) +
      dist (realPoint ⟨1, 1⟩) (realPoint ⟨0, 0⟩) *
        dist (realPoint ⟨1, 1⟩) (realPoint ⟨0, 0⟩) := by
  rw [dist_mul_self, dist_mul_self, dist_mul_self]
  exact not_right_distSq

/-! ### The headline statements, restated -/

-- If any of these is weakened, this stops compiling.

-- If the theorem is weakened, this stops compiling.
example {R : Type} [CommRing R] (A B C : Point R)
    (right : dot (A - C) (B - C) = 0) :
    distSq A B = distSq A C + distSq B C :=
  pythagorean_sq A B C right

example (A B C : Point Real) (right : dot (A - C) (B - C) = 0) :
    distSq A B = distSq A C + distSq B C :=
  pythagorean_sq A B C right

example {F : Type} [OrderedField F] (A B : Point F) : 0 ≤ distSq A B :=
  distSq_nonneg A B

-- `dist` is the root of the squared distance, not something easier.
example (A B : Point Real) : dist A B = Real.sqrt (distSq A B) := rfl
example (A B : Point Real) : 0 ≤ dist A B := dist_nonneg A B
example (A B : Point Real) : dist A B * dist A B = distSq A B := dist_mul_self A B

example (A B C : Point Real) (right : dot (A - C) (B - C) = 0) :
    dist A B * dist A B = dist A C * dist A C + dist B C * dist B C :=
  pythagorean_dist A B C right

/-! ### No `sorry`, no extra axioms -/

/-- info: 'FromScratch.pythagorean_sq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms pythagorean_sq

/-- info: 'FromScratch.dist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dist_nonneg

/-- info: 'FromScratch.dist_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dist_mul_self

/-- info: 'FromScratch.pythagorean_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pythagorean_dist
