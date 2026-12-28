/-
The integers are a commutative ring, so the interface can be satisfied.

Builds on `CommRing.lean`.
-/
import FromScratch.Algebra.CommRing

namespace FromScratch

instance : CommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg

end FromScratch
