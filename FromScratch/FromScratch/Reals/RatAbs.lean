/-
The few facts about the absolute value of a rational that core does not have.
`Rat.abs` and its basic properties come with Lean.

Builds on nothing else in this package.
-/

namespace FromScratch

/-- The triangle inequality. -/
theorem Rat.abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind

/-- The triangle inequality for a difference, going through a third point. -/
theorem Rat.abs_sub_le (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h := Rat.abs_add_le (a - b) (b - c)
  have e : a - b + (b - c) = a - c := by grind
  rwa [e] at h

/-- A bound on the absolute value bounds the number on both sides. -/
theorem Rat.bounds_of_abs_lt {a b : Rat} (h : a.abs < b) : -b < a ∧ a < b := by
  unfold Rat.abs at h
  split at h <;> grind

/-- The absolute value of a product is the product of the absolute values. -/
theorem Rat.abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  -- Both sides ignore the signs, so it is enough to treat non-negative factors.
  have pos : ∀ x y : Rat, 0 ≤ x → 0 ≤ y → (x * y).abs = x.abs * y.abs := by
    intro x y hx hy
    rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy,
      Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
  have flip_left : ∀ x y : Rat, (-x * y).abs = (x * y).abs := by
    intro x y
    rw [Rat.neg_mul, Rat.abs_neg]
  have flip_right : ∀ x y : Rat, (x * -y).abs = (x * y).abs := by
    intro x y
    rw [Rat.mul_neg, Rat.abs_neg]
  cases Rat.nonneg_total a with
  | inl ha =>
    cases Rat.nonneg_total b with
    | inl hb => exact pos a b ha hb
    | inr hb => simpa only [flip_right, Rat.abs_neg] using pos a (-b) ha hb
  | inr ha =>
    cases Rat.nonneg_total b with
    | inl hb => simpa only [flip_left, Rat.abs_neg] using pos (-a) b ha hb
    | inr hb =>
      simpa only [flip_left, flip_right, Rat.abs_neg] using pos (-a) (-b) ha hb

/-- Cutting off the negative part brings two rationals no further apart. -/
theorem Rat.abs_max_zero_sub_le (a b : Rat) :
    (max a 0 - max b 0).abs ≤ (a - b).abs := by
  have cut : ∀ q : Rat, max q 0 = if q ≤ 0 then 0 else q := fun _ => rfl
  rw [cut a, cut b]
  unfold Rat.abs
  repeat' split
  all_goals grind

end FromScratch
