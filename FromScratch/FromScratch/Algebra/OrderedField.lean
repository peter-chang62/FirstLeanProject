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

/-! ### Reflecting a number through another

The *reflection* of `x` through `y` is `y + y - x`. -/

theorem reflect_ne {x y : F} (h : x ≠ y) : y + y - x ≠ y := fun e => by
  have gap := CommRing.reflect_sub x y
  rw [e, CommRing.sub_self] at gap
  exact h (CommRing.eq_of_sub_eq_zero (by rw [← CommRing.neg_sub, ← gap, CommRing.neg_zero]))

/-- A number other than the centre is not its own reflection. -/
theorem ne_reflect {x y : F} (h : x ≠ y) : x ≠ y + y - x := fun e => by
  have gap := CommRing.reflect_sub x y
  rw [← e] at gap
  -- Now `x - y = y - x = -(x - y)`, so `x - y` is zero.
  have zero : (x - y) + (x - y) = 0 := by
    have step : (x - y) + (x - y) = (x - y) + (y - x) := congrArg ((x - y) + ·) gap
    rw [step, CommRing.sub_add_sub_cancel, CommRing.sub_self]
  exact h (CommRing.eq_of_sub_eq_zero (add_self_eq_zero zero))

/-- A coordinate and its reflection are on opposite sides of the centre. -/
theorem reflect_opposite {x o : F} (h : x ≠ o) : (x - o) * (o + o - x - o) < 0 := by
  rw [CommRing.reflect_sub, ← CommRing.neg_sub x o, CommRing.mul_neg]
  have square := mul_self_pos (a := x - o) fun e => h (CommRing.eq_of_sub_eq_zero e)
  have negated := neg_le_neg (le_of_lt square)
  rw [CommRing.neg_zero] at negated
  refine (lt_iff _ _).mpr ⟨negated, fun e => ne_of_lt square ?_⟩
  rw [← CommRing.neg_neg ((x - o) * (x - o)), e, CommRing.neg_zero]

/-- If `o` is between `a` and `c`, then `o` and `c` are on the same side of `a`. -/
theorem same_side_of_between {a o c : F} (h : (a - o) * (c - o) < 0) :
    0 < (o - a) * (c - a) := by
  have expand : (o - a) * (c - a) =
      -((a - o) * (c - o)) + (a - o) * (a - o) := by
    rw [← CommRing.neg_sub a o, ← CommRing.sub_sub_sub_cancel c a o,
      CommRing.sub_eq_add_neg (c - o), CommRing.neg_mul, CommRing.mul_add,
      CommRing.mul_neg, CommRing.neg_add, CommRing.neg_neg]
  rw [expand]
  have bigger := add_le_add_left 0 _ (mul_self_nonneg (a - o)) (-((a - o) * (c - o)))
  rw [CommRing.add_zero] at bigger
  exact lt_of_lt_of_le (neg_pos_of_neg h) bigger

/-- A product that is not zero is positive, or becomes so when one factor is
replaced by the reflected one. -/
theorem same_or_opposite {e x o : F} (he : e ≠ o) (hx : x ≠ o) :
    0 < (x - o) * (e - o) ∨ 0 < (o + o - x - o) * (e - o) := by
  have xo : x - o ≠ 0 := fun h => hx (CommRing.eq_of_sub_eq_zero h)
  have eo : e - o ≠ 0 := fun h => he (CommRing.eq_of_sub_eq_zero h)
  have product : (x - o) * (e - o) ≠ 0 := fun h => eo (eq_zero_of_mul_eq_zero xo h)
  cases pos_or_neg_pos product with
  | inl h => exact Or.inl h
  | inr h =>
    refine Or.inr ?_
    rwa [CommRing.reflect_sub, ← CommRing.neg_sub x o, CommRing.neg_mul]

/-- If going `t` of the way from `β` to `α` reaches the same number as going
`s` of the way from `α` to `β`, then `s + t = 1`. -/
theorem add_eq_one_of_meet {α β s t : F} (h : α ≠ β)
    (meet : β + t * (α - β) = α + s * (β - α)) : s + t = 1 := by
  have shifted : α + ((β - α) + -(t * (β - α))) = α + s * (β - α) := by
    rw [← CommRing.add_assoc, CommRing.add_sub_cancel, ← CommRing.mul_neg, CommRing.neg_sub]
    exact meet
  have cancelled := CommRing.add_left_cancel shifted
  refine mul_right_cancel (c := β - α)
    (fun e => h (CommRing.eq_of_sub_eq_zero e).symm) ?_
  rw [CommRing.add_mul, CommRing.one_mul, ← cancelled, CommRing.add_assoc,
    CommRing.neg_add_cancel, CommRing.add_zero]

end OrderedField

end FromScratch
