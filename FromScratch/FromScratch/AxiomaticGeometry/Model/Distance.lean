/-
The distance of the coordinate plane satisfies the axioms about distance,
including the triangle inequality and its equality case.

Builds on `Setup.lean` and `CoordinateGeometry/Distance.lean`.
-/
import FromScratch.CoordinateGeometry.Distance
import FromScratch.AxiomaticGeometry.Model.Setup

namespace FromScratch

namespace Model

/-! ### Distance -/

theorem dist_comm (A B : Point Real) : dist A B = dist B A := by
  have symm : distSq A B = distSq B A := by
    simp only [distSq, dot, sub_x, sub_y]
    grind
  unfold dist
  rw [symm]

theorem dist_eq_zero (A B : Point Real) : dist A B = 0 ↔ A = B := by
  constructor
  · intro h
    have sum : distSq A B = 0 := by rw [← dist_mul_self, h, CommRing.mul_zero]
    have both := OrderedField.add_eq_zero_of_nonneg
      (OrderedField.mul_self_nonneg _) (OrderedField.mul_self_nonneg _) sum
    have root : ∀ t : Real, t * t = 0 → t = 0 := fun t ht =>
      Classical.byContradiction fun ne => ne (OrderedField.eq_zero_of_mul_eq_zero ne ht)
    exact point_ext (CommRing.eq_of_sub_eq_zero (root _ both.1))
      (CommRing.eq_of_sub_eq_zero (root _ both.2))
  · intro h
    subst h
    refine Real.sqrt_unique (OrderedField.le_refl 0) ?_
    simp only [distSq, dot, sub_x, sub_y]
    grind

theorem dist_pos {A B : Point Real} (h : A ≠ B) : 0 < dist A B :=
  (OrderedField.lt_iff _ _).mpr
    ⟨dist_nonneg A B, fun e => h ((dist_eq_zero A B).mp e.symm)⟩

theorem dist_ne_zero {A B : Point Real} (h : A ≠ B) : dist A B ≠ 0 :=
  fun e => h ((dist_eq_zero A B).mp e)

/-- The law of cosines, for the angle at `O`. -/
theorem law_of_cosines (A O B : Point Real) :
    distSq A B + (dot (A - O) (B - O) + dot (A - O) (B - O)) =
      dist O A * dist O A + dist O B * dist O B := by
  rw [dist_mul_self, dist_mul_self]
  simp only [distSq, dot, sub_x, sub_y]
  grind

/-! ### The triangle inequality -/

/-- The Cauchy–Schwarz inequality for two consecutive sides. -/
theorem dot_le (A B C : Point Real) : dot (A - B) (B - C) ≤ dist A B * dist B C := by
  refine OrderedField.le_of_mul_self_le
    (OrderedField.mul_nonneg _ _ (dist_nonneg A B) (dist_nonneg B C)) ?_
  have square : dist A B * dist B C * (dist A B * dist B C) =
      dot (A - B) (B - C) * dot (A - B) (B - C) +
        cross (A - B) (B - C) * cross (A - B) (B - C) := by
    have h1 : dist A B * dist A B = dot (A - B) (A - B) := dist_mul_self A B
    have h2 : dist B C * dist B C = dot (B - C) (B - C) := dist_mul_self B C
    rw [lagrange, ← h1, ← h2]
    grind
  rw [square]
  have bigger := OrderedField.add_le_add_left 0 _
    (OrderedField.mul_self_nonneg (cross (A - B) (B - C)))
    (dot (A - B) (B - C) * dot (A - B) (B - C))
  rwa [CommRing.add_zero] at bigger

/-- `|AC|² = |AB|² + |BC|² + 2 (A - B) · (B - C)`. -/
private theorem split_side (A B C : Point Real) :
    dist A C * dist A C =
      dist A B * dist A B + dist B C * dist B C +
        (dot (A - B) (B - C) + dot (A - B) (B - C)) := by
  rw [dist_mul_self, dist_mul_self, dist_mul_self]
  simp only [distSq, dot, sub_x, sub_y]
  grind

private theorem sum_square (p q : Real) :
    (p + q) * (p + q) = p * p + q * q + (p * q + p * q) := by
  grind

theorem triangle (A B C : Point Real) : dist A C ≤ dist A B + dist B C := by
  refine OrderedField.le_of_mul_self_le
    (OrderedField.add_nonneg (dist_nonneg A B) (dist_nonneg B C)) ?_
  rw [split_side A B C, sum_square]
  exact OrderedField.add_le_add_left _ _
    (OrderedField.add_le_add (dot_le A B C) (dot_le A B C)) _

/-- In the equality case of the triangle inequality the two sides are parallel. -/
theorem cross_eq_zero_of_dist_add {A B C : Point Real}
    (h : dist A C = dist A B + dist B C) : cross (A - B) (B - C) = 0 := by
  -- Both expansions of `|AC|²` agree, so `(A - B) · (B - C) = |AB| |BC|`.
  have twice : dot (A - B) (B - C) + dot (A - B) (B - C) =
      dist A B * dist B C + dist A B * dist B C := by
    have expand := split_side A B C
    rw [h, sum_square] at expand
    exact (CommRing.add_left_cancel expand).symm
  have once : dot (A - B) (B - C) = dist A B * dist B C := by
    refine CommRing.eq_of_sub_eq_zero (OrderedField.add_self_eq_zero ?_)
    grind
  have square : cross (A - B) (B - C) * cross (A - B) (B - C) = 0 := by
    have identity := lagrange (A - B) (B - C)
    have h1 : dist A B * dist A B = dot (A - B) (A - B) := dist_mul_self A B
    have h2 : dist B C * dist B C = dot (B - C) (B - C) := dist_mul_self B C
    rw [once, ← h1, ← h2] at identity
    grind
  exact Classical.byContradiction fun ne =>
    ne (OrderedField.eq_zero_of_mul_eq_zero ne square)

end Model

end FromScratch
