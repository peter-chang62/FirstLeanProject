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

end OrderedField

end FromScratch
