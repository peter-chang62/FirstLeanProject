/-
Tests for the algebra interfaces, the ordered-field facts and the absolute value.

Every check runs at compile time, so `lake test` fails if any of them stops
holding.

Builds on `FromScratch/Algebra/`.
-/
import FromScratch.Algebra.AbsoluteValue
import FromScratch.Algebra.Int
import FromScratch.Algebra.Rat

open FromScratch

/-! ### The interfaces can be satisfied -/

example : CommRing Int := inferInstance
example : OrderedField Rat := inferInstance

/-! ### Absolute value -/

example : FromScratch.abs (-3 : Rat) = 3 := by
  unfold FromScratch.abs
  exact ite_eq_right (by decide +kernel)

example : FromScratch.abs (3 : Rat) = 3 := by
  unfold FromScratch.abs
  exact ite_eq_left (by decide +kernel)

/-! ### The headline statements, restated -/

-- If any of these is weakened, this stops compiling.

-- These hold in every ordered field, not only in the reals.
example {F : Type} [OrderedField F] (a b : F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a = b * b) : a = b :=
  OrderedField.mul_self_inj ha hb h

-- `abs` is the usual absolute value in every ordered field.
example {F : Type} [OrderedField F] (a : F) (h : 0 ≤ a) : abs a = a :=
  OrderedField.abs_of_nonneg h
example {F : Type} [OrderedField F] (a : F) (h : a ≤ 0) : abs a = -a :=
  OrderedField.abs_of_nonpos h

/-! ### No `sorry`, no extra axioms -/

/-- info: 'FromScratch.instCommRingInt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms instCommRingInt

/-- info: 'FromScratch.instOrderedFieldRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms instOrderedFieldRat

/-- info: 'FromScratch.OrderedField.mul_self_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OrderedField.mul_self_inj

/-- info: 'FromScratch.OrderedField.abs_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OrderedField.abs_of_nonneg

/-- info: 'FromScratch.OrderedField.abs_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OrderedField.abs_of_nonpos
