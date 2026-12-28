/-
Ordered fields, built without Mathlib.
-/
import FromScratch.Algebra.CommRing

namespace FromScratch

/-- An ordered field. Division and `<` are fields of their own, so that
instances keep the ones their type already has. -/
class OrderedField (F : Type) extends CommRing F, Inv F, Div F, LE F, LT F where
  zero_ne_one : (0 : F) ≠ 1
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * a⁻¹ = 1
  div_eq_mul_inv : ∀ a b : F, a / b = a * b⁻¹
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ a b c : F, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : F, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  lt_iff : ∀ a b : F, a < b ↔ a ≤ b ∧ a ≠ b
  add_le_add_left : ∀ a b : F, a ≤ b → ∀ c, c + a ≤ c + b
  mul_nonneg : ∀ a b : F, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

/-- Absolute value. Noncomputable, because an arbitrary ordered field need not
be able to decide `≤`. -/
noncomputable def abs {F : Type} [OrderedField F] (a : F) : F :=
  open Classical in if 0 ≤ a then a else -a

/-! ### Facts that follow from the interface -/

namespace OrderedField

variable {F : Type} [OrderedField F]

/-- The negative of a number at or below zero is at or above zero. -/
theorem neg_nonneg_of_nonpos {a : F} (h : a ≤ 0) : 0 ≤ -a := by
  have h' := add_le_add_left a 0 h (-a)
  rwa [CommRing.neg_add_cancel, CommRing.add_zero] at h'

theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_left 0 b hb a
  rw [CommRing.add_zero] at h
  exact le_trans 0 a (a + b) ha h

/-- A square is never negative. -/
theorem mul_self_nonneg (a : F) : 0 ≤ a * a := by
  cases le_total 0 a with
  | inl h => exact mul_nonneg a a h h
  | inr h =>
    have h' := neg_nonneg_of_nonpos h
    have square := mul_nonneg (-a) (-a) h' h'
    rwa [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg] at square

/-- Two non-negative numbers that add up to zero are both zero. -/
theorem add_eq_zero_of_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have below : a ≤ a + b := by
    have step := add_le_add_left 0 b hb a
    rwa [CommRing.add_zero] at step
  rw [h] at below
  have a_zero : a = 0 := le_antisymm a 0 below ha
  rw [a_zero, CommRing.zero_add] at h
  exact ⟨a_zero, h⟩

/-- A field has no zero divisors. -/
theorem eq_zero_of_mul_eq_zero {a b : F} (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  calc b = (a * a⁻¹) * b := by rw [mul_inv_cancel a ha, CommRing.one_mul]
    _ = a⁻¹ * (a * b) := by rw [CommRing.mul_comm a a⁻¹, CommRing.mul_assoc]
    _ = 0 := by rw [h, CommRing.mul_zero]

/-- A number has at most one non-negative square root. -/
theorem mul_self_inj {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a = b * b) :
    a = b := by
  -- `(a + b) (a - b) = a² - b²`, which is zero.
  have product : (a + b) * (a - b) = 0 := by
    have expand : (a + b) * (a - b) = a * a - b * b := by
      simp only [CommRing.sub_eq_add_neg, CommRing.mul_add, CommRing.add_mul,
        CommRing.mul_neg, CommRing.neg_add, CommRing.mul_comm b a]
      have regroup : a * a + a * b + (-(a * b) + -(b * b)) =
          a * a + -(b * b) + (a * b + -(a * b)) := by ac_rfl
      rw [regroup, CommRing.add_neg_cancel, CommRing.add_zero]
    rw [expand, h, CommRing.sub_self]
  apply Classical.byContradiction
  intro differ
  -- Otherwise `a - b` is not zero, so `a + b` is, and then both are zero.
  have gap : a - b ≠ 0 := fun e => differ (CommRing.eq_of_sub_eq_zero e)
  rw [CommRing.mul_comm] at product
  have sum := eq_zero_of_mul_eq_zero gap product
  have both := add_eq_zero_of_nonneg ha hb sum
  exact differ (by rw [both.1, both.2])

/-! ### Strict inequalities -/

theorem lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h := (lt_iff b c).mp hbc
  refine (lt_iff a c).mpr ⟨le_trans a b c hab h.1, fun e => ?_⟩
  -- If `a = c` then `b` is squeezed onto `c`.
  rw [e] at hab
  exact h.2 (le_antisymm b c h.1 hab)

theorem lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have h := (lt_iff a b).mp hab
  refine (lt_iff a c).mpr ⟨le_trans a b c h.1 hbc, fun e => ?_⟩
  rw [← e] at hbc
  exact h.2 (le_antisymm a b h.1 hbc)

theorem lt_trans {a b c : F} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt ((lt_iff a b).mp hab).1 hbc

theorem add_le_add {a b c d : F} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  have h1 := add_le_add_left a b hab c
  rw [CommRing.add_comm c a, CommRing.add_comm c b] at h1
  exact le_trans _ _ _ h1 (add_le_add_left c d hcd b)

theorem add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) :
    a + c < b + d := by
  have hab' := (lt_iff a b).mp hab
  have hcd' := (lt_iff c d).mp hcd
  -- Adding `a` to `c < d` keeps it strict, because `a` can be cancelled.
  have strict : a + c < a + d :=
    (lt_iff _ _).mpr ⟨add_le_add_left c d hcd'.1 a,
      fun e => hcd'.2 (CommRing.add_left_cancel e)⟩
  exact lt_of_lt_of_le strict (add_le_add hab'.1 (le_refl d))

/-! ### Negation and absolute value -/

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h' := add_le_add_left a b h (-a + -b)
  have left : -a + -b + a = -b := by
    rw [CommRing.add_comm (-a), CommRing.add_assoc, CommRing.neg_add_cancel,
      CommRing.add_zero]
  have right : -a + -b + b = -a := by
    rw [CommRing.add_assoc, CommRing.neg_add_cancel, CommRing.add_zero]
  rwa [left, right] at h'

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

end OrderedField

end FromScratch
