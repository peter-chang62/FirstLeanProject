/-
The Pythagorean theorem for squared distances, over any commutative ring.

Builds on `Point.lean`.
-/
import FromScratch.CoordinateGeometry.Point

namespace FromScratch

/-- **Pythagorean theorem for squared distances.** If the legs `C → A` and `C → B` of the
triangle `A B C` are orthogonal, then the squared length of `AB` is the sum of
the squared lengths of `AC` and `BC`. -/
theorem pythagorean_sq {R : Type} [CommRing R] (A B C : Point R)
    (right : dot (A - C) (B - C) = 0) :
    distSq A B = distSq A C + distSq B C := by
  -- Call the legs `u = A - C` and `v = B - C`.
  -- Each coordinate of the hypotenuse is a difference of the legs.
  have legs_x : A.x - B.x = (A.x - C.x) - (B.x - C.x) :=
    (CommRing.sub_sub_sub_cancel A.x B.x C.x).symm
  have legs_y : A.y - B.y = (A.y - C.y) - (B.y - C.y) :=
    (CommRing.sub_sub_sub_cancel A.y B.y C.y).symm
  -- `|u - v|² + 2 (u · v) = |u|² + |v|²`, one coordinate at a time.
  have expand : distSq A B + (dot (A - C) (B - C) + dot (A - C) (B - C)) =
      distSq A C + distSq B C := by
    show (A.x - B.x) * (A.x - B.x) + (A.y - B.y) * (A.y - B.y) +
          (((A.x - C.x) * (B.x - C.x) + (A.y - C.y) * (B.y - C.y)) +
            ((A.x - C.x) * (B.x - C.x) + (A.y - C.y) * (B.y - C.y))) =
        ((A.x - C.x) * (A.x - C.x) + (A.y - C.y) * (A.y - C.y)) +
          ((B.x - C.x) * (B.x - C.x) + (B.y - C.y) * (B.y - C.y))
    rw [legs_x, legs_y]
    -- Group the terms by coordinate, apply the identity, and regroup.
    have by_coordinate : ∀ p q r s t w : R,
        p + q + ((r + s) + (t + w)) = (p + (r + t)) + (q + (s + w)) := by
      intros; ac_rfl
    rw [by_coordinate, CommRing.sub_mul_self_add, CommRing.sub_mul_self_add]
    ac_rfl
  -- The legs are orthogonal, so the extra term is zero.
  rw [right, CommRing.add_zero, CommRing.add_zero] at expand
  exact expand

end FromScratch
