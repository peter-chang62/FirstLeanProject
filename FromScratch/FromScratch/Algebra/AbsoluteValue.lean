/-
The absolute value on any ordered field: its sign rules, the triangle
inequality, and how it passes through products.

Builds on `OrderedField.lean`.
-/
import FromScratch.Algebra.OrderedField

namespace FromScratch

/-- Absolute value. Noncomputable, because an arbitrary ordered field need not
be able to decide `≤`. -/
noncomputable def abs {F : Type} [OrderedField F] (a : F) : F :=
  open Classical in if 0 ≤ a then a else -a

namespace OrderedField

variable {F : Type} [OrderedField F]

/-! ### Signs and the triangle inequality -/

theorem abs_of_nonneg {a : F} (h : 0 ≤ a) : abs a = a := ite_eq_left h

theorem abs_of_nonpos {a : F} (h : a ≤ 0) : abs a = -a := by
  by_cases h' : 0 ≤ a
  · -- Then `a` is zero, which is its own negative.
    have zero : a = 0 := le_antisymm a 0 h h'
    rw [abs_of_nonneg h', zero, CommRing.neg_zero]
  · exact ite_eq_right h'

theorem le_abs_self (a : F) : a ≤ abs a := by
  cases le_total 0 a with
  | inl h =>
    rw [abs_of_nonneg h]
    exact le_refl a
  | inr h =>
    rw [abs_of_nonpos h]
    exact le_trans a 0 (-a) h (neg_nonneg_of_nonpos h)

theorem abs_neg (a : F) : abs (-a) = abs a := by
  cases le_total 0 a with
  | inl h =>
    have h' := neg_le_neg h
    rw [CommRing.neg_zero] at h'
    rw [abs_of_nonpos h', abs_of_nonneg h, CommRing.neg_neg]
  | inr h => rw [abs_of_nonneg (neg_nonneg_of_nonpos h), abs_of_nonpos h]

theorem neg_le_abs_self (a : F) : -a ≤ abs a := by
  have h := le_abs_self (-a)
  rwa [abs_neg] at h

theorem abs_nonneg (a : F) : 0 ≤ abs a := by
  cases le_total 0 a with
  | inl h =>
    rw [abs_of_nonneg h]
    exact h
  | inr h =>
    rw [abs_of_nonpos h]
    exact neg_nonneg_of_nonpos h

theorem eq_zero_of_abs_eq_zero {a : F} (h : abs a = 0) : a = 0 := by
  cases le_total 0 a with
  | inl ha => rwa [abs_of_nonneg ha] at h
  | inr ha =>
    rw [abs_of_nonpos ha] at h
    rw [← CommRing.neg_neg a, h, CommRing.neg_zero]

theorem abs_sub_comm (a b : F) : abs (a - b) = abs (b - a) := by
  rw [← CommRing.neg_sub b a, abs_neg]

/-- The triangle inequality. -/
theorem abs_add_le (a b : F) : abs (a + b) ≤ abs a + abs b := by
  cases le_total 0 (a + b) with
  | inl h =>
    rw [abs_of_nonneg h]
    exact add_le_add (le_abs_self a) (le_abs_self b)
  | inr h =>
    rw [abs_of_nonpos h, CommRing.neg_add]
    exact add_le_add (neg_le_abs_self a) (neg_le_abs_self b)

/-- The triangle inequality for a difference, going through a third point. -/
theorem abs_sub_le (a b c : F) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h := abs_add_le (a - b) (b - c)
  rwa [CommRing.sub_add_sub_cancel] at h

/-! ### Products and sums -/

/-- A non-negative factor comes out of an absolute value. -/
theorem abs_mul_of_nonneg {a : F} (ha : 0 ≤ a) (b : F) : abs (a * b) = a * abs b := by
  cases le_total 0 b with
  | inl hb => rw [abs_of_nonneg (mul_nonneg a b ha hb), abs_of_nonneg hb]
  | inr hb =>
    have product := mul_nonneg a (-b) ha (neg_nonneg_of_nonpos hb)
    have h := neg_le_neg product
    rw [CommRing.mul_neg, CommRing.neg_neg, CommRing.neg_zero] at h
    rw [abs_of_nonpos h, abs_of_nonpos hb, CommRing.mul_neg]

theorem abs_add_self (a : F) : abs (a + a) = abs a + abs a := by
  cases le_total 0 a with
  | inl h => rw [abs_of_nonneg (add_nonneg h h), abs_of_nonneg h]
  | inr h =>
    have h' := add_le_add h h
    rw [CommRing.add_zero] at h'
    rw [abs_of_nonpos h', abs_of_nonpos h, CommRing.neg_add]

theorem abs_mul_abs_self (a : F) : abs a * abs a = a * a := by
  cases le_total 0 a with
  | inl h => rw [abs_of_nonneg h]
  | inr h => rw [abs_of_nonpos h, CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg]

/-- Two numbers on the same side of zero can trade their absolute values. -/
theorem mul_abs_comm_of_mul_pos {a b : F} (h : 0 < a * b) : a * abs b = b * abs a := by
  have a_ne : a ≠ 0 := fun e => by
    rw [e, CommRing.zero_mul] at h
    exact lt_irrefl 0 h
  cases pos_or_neg_pos a_ne with
  | inl ha =>
    have hb := pos_of_mul_pos_left ha h
    rw [abs_of_nonneg (le_of_lt ha), abs_of_nonneg (le_of_lt hb), CommRing.mul_comm]
  | inr ha =>
    have negated : 0 < -a * -b := by
      rwa [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg]
    have hb := pos_of_mul_pos_left ha negated
    rw [← abs_neg a, ← abs_neg b, abs_of_nonneg (le_of_lt ha), abs_of_nonneg (le_of_lt hb),
      CommRing.mul_neg, CommRing.mul_neg, CommRing.mul_comm]

end OrderedField

end FromScratch
