/-
The rationals are an ordered field, so the interface can be satisfied.

Builds on `OrderedField.lean`.
-/
import FromScratch.Algebra.OrderedField

namespace FromScratch

instance : OrderedField Rat where
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  neg_add_cancel := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  sub_eq_add_neg := Rat.sub_eq_add_neg
  zero_ne_one := by decide
  mul_inv_cancel := Rat.mul_inv_cancel
  div_eq_mul_inv := Rat.div_def
  le_refl := fun _ => Rat.le_refl
  le_trans := fun _ _ _ => Rat.le_trans
  le_antisymm := fun _ _ => Rat.le_antisymm
  le_total := fun _ _ => Rat.le_total
  lt_iff := fun _ _ => Std.lt_iff_le_and_ne
  add_le_add_left := fun _ _ h _ => Rat.add_le_add_left.mpr h
  mul_nonneg := fun _ _ => Rat.mul_nonneg

end FromScratch
