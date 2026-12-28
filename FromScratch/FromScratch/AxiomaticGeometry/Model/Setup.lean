/-
What the model's proofs share: letting `grind` use the ring structure of the
reals, how coordinates subtract, and Lagrange's identity.

`grind` does the polynomial identities in the model, and nothing else. The
instance that allows it is scoped to `namespace Model`.

Builds on the points of `CoordinateGeometry/` and the reals.
-/
import FromScratch.CoordinateGeometry.Point
import FromScratch.Reals.Definition

namespace FromScratch

namespace Model

/-! ### Letting `grind` use the ring structure of the reals -/

private noncomputable def power (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => power x n * x

/-- The reals as one of `grind`'s commutative rings. Only the ring: `grind`'s
fields need `0⁻¹ = 0`, which `OrderedField` does not promise. -/
noncomputable scoped instance grindRing : Lean.Grind.CommRing Real where
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  toSub := inferInstance
  natCast := ⟨fun n => Real.ofRat n⟩
  ofNat n := ⟨Real.ofRat (OfNat.ofNat n)⟩
  nsmul := ⟨fun n x => Real.ofRat n * x⟩
  npow := ⟨power⟩
  intCast := ⟨fun i => Real.ofRat i⟩
  zsmul := ⟨fun i x => Real.ofRat i * x⟩
  add_zero := CommRing.add_zero
  add_comm := CommRing.add_comm
  add_assoc := CommRing.add_assoc
  mul_assoc := CommRing.mul_assoc
  mul_one a := (CommRing.mul_comm a 1).trans (CommRing.one_mul a)
  one_mul := CommRing.one_mul
  left_distrib := CommRing.mul_add
  right_distrib := CommRing.add_mul
  zero_mul := CommRing.zero_mul
  mul_zero := CommRing.mul_zero
  mul_comm := CommRing.mul_comm
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    show Real.ofRat ((n + 1 : Nat) : Rat) = Real.ofRat (n : Rat) + Real.ofRat 1
    rw [← Real.ofRat_add, Rat.natCast_add]
    rfl
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := CommRing.neg_add_cancel
  sub_eq_add_neg := CommRing.sub_eq_add_neg
  neg_zsmul i a := by
    show Real.ofRat ((-i : Int) : Rat) * a = -(Real.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, Real.ofRat_neg, CommRing.neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg i := by
    show Real.ofRat ((-i : Int) : Rat) = -Real.ofRat (i : Rat)
    rw [Rat.intCast_neg, Real.ofRat_neg]

/-! ### Coordinates -/

theorem sub_x (A B : Point Real) : (A - B).x = A.x - B.x := rfl

theorem sub_y (A B : Point Real) : (A - B).y = A.y - B.y := rfl

theorem point_ext {A B : Point Real} (hx : A.x = B.x) (hy : A.y = B.y) :
    A = B := by
  cases A
  cases B
  subst hx hy
  rfl

/-- The signed area of the parallelogram on `u` and `v`. -/
def cross (u v : Point Real) : Real := u.x * v.y - u.y * v.x

/-- Lagrange's identity: `(u · v)² + (u × v)² = |u|² |v|²`. -/
theorem lagrange (u v : Point Real) :
    dot u v * dot u v + cross u v * cross u v = dot u u * dot v v := by
  simp only [dot, cross]
  grind

end Model

end FromScratch
