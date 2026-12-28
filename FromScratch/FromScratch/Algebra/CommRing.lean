/-
Commutative rings, built without Mathlib: the interface and the few facts
that follow from it and are needed later.

Builds on nothing else in this package.
-/

namespace FromScratch

/-- A commutative ring. Subtraction is a field of its own, so that instances
keep the subtraction their type already has. -/
class CommRing (R : Type) extends Add R, Mul R, Neg R, Sub R, Zero R, One R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  neg_add_cancel : ∀ a : R, -a + a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b

namespace CommRing

variable {R : Type} [CommRing R]

/-! These instances let `ac_rfl` reorder sums and products. -/

instance : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + -a = 0 := by
  rw [add_comm, neg_add_cancel]

/-- A term can be cancelled from the left of both sides. -/
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h' := congrArg (fun x => -a + x) h
  simpa only [← add_assoc, neg_add_cancel, zero_add] using h'

theorem neg_neg (a : R) : - -a = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg_cancel, neg_add_cancel]

theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← mul_add, add_zero, add_zero]

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [← mul_add, add_neg_cancel, add_neg_cancel, mul_zero]

theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

/-- The negative of a sum is the sum of the negatives. -/
theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  have regroup : a + b + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
  rw [add_neg_cancel, regroup, add_neg_cancel, add_neg_cancel, zero_add]

/-- Shifting both ends of a difference by `c` does not change it. -/
theorem sub_sub_sub_cancel (a b c : R) : (a - c) - (b - c) = a - b := by
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have regroup : a + -c + (-b + c) = a + -b + (-c + c) := by ac_rfl
  rw [regroup, neg_add_cancel, add_zero]

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_zero : -(0 : R) = 0 := by
  have h := neg_add_cancel (0 : R)
  rwa [add_zero] at h

theorem sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  apply add_left_cancel (a := -b)
  rw [neg_add_cancel, add_comm, ← sub_eq_add_neg, h]

/-- Two differences that share a middle term join up. -/
theorem sub_add_sub_cancel (a b c : R) : (a - b) + (b - c) = a - c := by
  simp only [sub_eq_add_neg]
  have regroup : a + -b + (b + -c) = a + -c + (-b + b) := by ac_rfl
  rw [regroup, neg_add_cancel, add_zero]

theorem add_sub_add_left (a b c : R) : (c + a) - (c + b) = a - b := by
  simp only [sub_eq_add_neg, neg_add]
  have regroup : c + a + (-c + -b) = a + -b + (-c + c) := by ac_rfl
  rw [regroup, neg_add_cancel, add_zero]

theorem add_sub_cancel_left (a b : R) : a + b - a = b := by
  rw [sub_eq_add_neg, add_comm a b, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel_left (a b : R) : a - (a + b) = -b := by
  rw [← neg_sub, add_sub_cancel_left]

theorem add_sub_cancel (a b : R) : a + (b - a) = b := by
  rw [sub_eq_add_neg, add_comm b, ← add_assoc, add_neg_cancel, zero_add]

theorem sub_sub_self (a b : R) : a - (a - b) = b := by
  rw [sub_eq_add_neg, neg_sub, add_sub_cancel]

/-- `y + y - x`, the reflection of `x` through `y`, is as far on one side of
`y` as `x` is on the other. -/
theorem reflect_sub (x y : R) : y + y - x - y = y - x := by
  rw [sub_eq_add_neg (y + y), sub_eq_add_neg _ y,
    sub_eq_add_neg y x]
  have regroup : y + y + -x + -y = (y + -x) + (y + -y) := by ac_rfl
  rw [regroup, add_neg_cancel y, add_zero]

/-- A number has at most one inverse. -/
theorem inv_unique {a b c : R} (hb : a * b = 1) (hc : a * c = 1) : b = c :=
  calc b = (a * c) * b := by rw [hc, one_mul]
    _ = c * (a * b) := by rw [mul_comm a c, mul_assoc]
    _ = c := by rw [hb, mul_comm, one_mul]

/-- `(a - b)² + 2ab = a² + b²`, written without numerals or powers. -/
theorem sub_mul_self_add (a b : R) :
    (a - b) * (a - b) + (a * b + a * b) = a * a + b * b := by
  -- Multiply out first, and only then move the minus signs outwards.
  simp only [sub_eq_add_neg, mul_add, add_mul]
  simp only [mul_neg, neg_mul, neg_neg, mul_comm b a]
  have regroup :
      a * a + -(a * b) + (-(a * b) + b * b) + (a * b + a * b) =
        a * a + b * b + (-(a * b) + a * b) + (-(a * b) + a * b) := by ac_rfl
  rw [regroup, neg_add_cancel, add_zero, add_zero]

end CommRing

end FromScratch
