/-
Ordered fields, built without Mathlib: the interface, and what follows from it
about order, signs and squares. The absolute value is in `AbsoluteValue.lean`.

Builds on `CommRing.lean`.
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

/-! ### Negation -/

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h' := add_le_add_left a b h (-a + -b)
  have left : -a + -b + a = -b := by
    rw [CommRing.add_comm (-a), CommRing.add_assoc, CommRing.neg_add_cancel,
      CommRing.add_zero]
  have right : -a + -b + b = -a := by
    rw [CommRing.add_assoc, CommRing.neg_add_cancel, CommRing.add_zero]
  rwa [left, right] at h'

/-! ### Positive numbers -/

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b := ((lt_iff a b).mp h).1

theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := ((lt_iff a b).mp h).2

theorem lt_irrefl (a : F) : ¬ a < a := fun h => ne_of_lt h rfl

theorem zero_lt_one : (0 : F) < 1 := by
  have h := mul_self_nonneg (1 : F)
  rw [CommRing.one_mul] at h
  exact (lt_iff _ _).mpr ⟨h, zero_ne_one⟩

theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add ha hb
  rwa [CommRing.zero_add] at h

theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine (lt_iff _ _).mpr ⟨mul_nonneg a b (le_of_lt ha) (le_of_lt hb), fun e => ?_⟩
  have b_zero := eq_zero_of_mul_eq_zero (Ne.symm (ne_of_lt ha)) e.symm
  exact ne_of_lt hb b_zero.symm

theorem neg_pos_of_neg {a : F} (h : a < 0) : 0 < -a :=
  (lt_iff _ _).mpr ⟨neg_nonneg_of_nonpos (le_of_lt h), fun e =>
    ne_of_lt h (by rw [← CommRing.neg_neg a, ← e, CommRing.neg_zero])⟩

theorem mul_self_pos {a : F} (h : a ≠ 0) : 0 < a * a :=
  (lt_iff _ _).mpr ⟨mul_self_nonneg a, fun e => h (eq_zero_of_mul_eq_zero h e.symm)⟩

theorem mul_right_cancel {a b c : F} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have undo : ∀ x : F, x * c * c⁻¹ = x := fun x => by
    rw [CommRing.mul_assoc, mul_inv_cancel c hc, CommRing.mul_comm, CommRing.one_mul]
  rw [← undo a, ← undo b, h]

/-- A non-zero number or its negative is positive. -/
theorem pos_or_neg_pos {a : F} (h : a ≠ 0) : 0 < a ∨ 0 < -a := by
  cases le_total 0 a with
  | inl ha => exact Or.inl ((lt_iff _ _).mpr ⟨ha, Ne.symm h⟩)
  | inr ha =>
    refine Or.inr ((lt_iff _ _).mpr ⟨neg_nonneg_of_nonpos ha, fun e => h ?_⟩)
    rw [← CommRing.neg_neg a, ← e, CommRing.neg_zero]

/-- If a product and its first factor are positive, so is the second. -/
theorem pos_of_mul_pos_left {a b : F} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  have b_ne : b ≠ 0 := fun e => by
    rw [e, CommRing.mul_zero] at hab
    exact lt_irrefl 0 hab
  cases pos_or_neg_pos b_ne with
  | inl h => exact h
  | inr h =>
    -- Otherwise the product and its negative would both be positive.
    have negated := mul_pos ha h
    rw [CommRing.mul_neg] at negated
    have both := add_pos hab negated
    rw [CommRing.add_neg_cancel] at both
    exact absurd both (lt_irrefl 0)

theorem inv_pos {a : F} (ha : 0 < a) : 0 < a⁻¹ := by
  apply pos_of_mul_pos_left ha
  rw [mul_inv_cancel a (Ne.symm (ne_of_lt ha))]
  exact zero_lt_one

/-- Only zero is its own negative. -/
theorem add_self_eq_zero {a : F} (h : a + a = 0) : a = 0 := by
  cases le_total 0 a with
  | inl ha => exact (add_eq_zero_of_nonneg ha ha h).1
  | inr ha =>
    have ha' := neg_nonneg_of_nonpos ha
    have h' : -a + -a = 0 := by rw [← CommRing.neg_add, h, CommRing.neg_zero]
    rw [← CommRing.neg_neg a, (add_eq_zero_of_nonneg ha' ha' h').1, CommRing.neg_zero]

/-! ### Squares and signs -/

/-- If `a² ≤ b²` and `b` is not negative, then `a ≤ b`. -/
theorem le_of_mul_self_le {a b : F} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  cases le_total a b with
  | inl hab => exact hab
  | inr hba =>
    -- If `b ≤ a` then `b² ≤ b a ≤ a²`, so the two squares are equal.
    have ha : 0 ≤ a := le_trans 0 b a hb hba
    have scale : ∀ c : F, 0 ≤ c → c * b ≤ c * a := fun c hc => by
      have gap : 0 ≤ a + -b := by
        have step := add_le_add_left b a hba (-b)
        rwa [CommRing.neg_add_cancel, CommRing.add_comm] at step
      have step := add_le_add_left 0 _ (mul_nonneg c (a + -b) hc gap) (c * b)
      rwa [CommRing.add_zero, ← CommRing.mul_add, CommRing.add_comm a,
        ← CommRing.add_assoc, CommRing.add_neg_cancel, CommRing.zero_add] at step
    have low : b * b ≤ a * b := by
      rw [CommRing.mul_comm a b]
      exact scale b hb
    have same : a * a = b * b :=
      le_antisymm _ _ h (le_trans _ _ _ low (scale a ha))
    rw [mul_self_inj ha hb same]
    exact le_refl b

end OrderedField

end FromScratch
