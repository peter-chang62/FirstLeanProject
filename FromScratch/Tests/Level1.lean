/-
Tests for Level 1. Every check runs at compile time,
so `lake test` fails if any of them stops holding.
-/
import FromScratch.Algebra.Int
import FromScratch.Algebra.AbsoluteValue
import FromScratch.Algebra.Rat
import FromScratch.CoordinateGeometry.SquaredDistance

open FromScratch

/-! ### The interfaces can be satisfied -/

example : CommRing Int := inferInstance
example : OrderedField Rat := inferInstance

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

/-! ### Absolute value -/

example : FromScratch.abs (-3 : Rat) = 3 := by
  unfold FromScratch.abs
  exact ite_eq_right (by decide +kernel)

example : FromScratch.abs (3 : Rat) = 3 := by
  unfold FromScratch.abs
  exact ite_eq_left (by decide +kernel)

/-! ### The headline statement, restated -/

-- If the theorem is weakened, this stops compiling.
example {R : Type} [CommRing R] (A B C : Point R)
    (right : dot (A - C) (B - C) = 0) :
    distSq A B = distSq A C + distSq B C :=
  pythagorean_sq A B C right

/-! ### No `sorry`, no extra axioms -/

/-- info: 'FromScratch.pythagorean_sq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms pythagorean_sq

/-- info: 'FromScratch.instCommRingInt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms instCommRingInt

/-- info: 'FromScratch.instOrderedFieldRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms instOrderedFieldRat
