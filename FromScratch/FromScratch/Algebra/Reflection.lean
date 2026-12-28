/-
Reflecting a number through another in an ordered field, which side of a
number others lie on, and when two ways of measuring along a segment meet. The
proofs about the geometry axioms use these on the coordinates of a line.

Builds on `OrderedField.lean`.
-/
import FromScratch.Algebra.OrderedField

namespace FromScratch

namespace OrderedField

variable {F : Type} [OrderedField F]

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
