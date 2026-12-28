/-
Angle congruence in the coordinate plane, the axioms about angles and similar
triangles, and what a right angle is there. Two angles are congruent when their
arms have non-zero length and their cosines agree, compared by
cross-multiplying, so there is no division and no trigonometry.

Builds on `Lines.lean` and `Algebra/Reflection.lean`.
-/
import FromScratch.Algebra.Reflection
import FromScratch.AxiomaticGeometry.Model.Lines

namespace FromScratch

namespace Model

/-! ### Angles -/

/-- `∠AOB ≅ ∠A'O'B'`: all four arms have non-zero length, and the cosines
agree, compared by cross-multiplying. -/
def AngleCong (A O B A' O' B' : Point Real) : Prop :=
  (A ≠ O ∧ B ≠ O ∧ A' ≠ O' ∧ B' ≠ O') ∧
    dot (A - O) (B - O) * (dist O' A' * dist O' B') =
      dot (A' - O') (B' - O') * (dist O A * dist O B)

/-- The product of the lengths of two proper arms is not zero. -/
private theorem arms_ne_zero {A O B : Point Real} (hA : A ≠ O) (hB : B ≠ O) :
    dist O A * dist O B ≠ 0 :=
  (OrderedField.ne_of_lt
    (OrderedField.mul_pos (dist_pos (Ne.symm hA)) (dist_pos (Ne.symm hB)))).symm

theorem angle_refl (A O B : Point Real) (hA : A ≠ O) (hB : B ≠ O) :
    AngleCong A O B A O B :=
  ⟨⟨hA, hB, hA, hB⟩, rfl⟩

theorem angle_symm (A O B A' O' B' : Point Real) (h : AngleCong A O B A' O' B') :
    AngleCong A' O' B' A O B :=
  ⟨⟨h.1.2.2.1, h.1.2.2.2, h.1.1, h.1.2.1⟩, h.2.symm⟩

theorem angle_trans (A O B A' O' B' A'' O'' B'' : Point Real)
    (first : AngleCong A O B A' O' B') (second : AngleCong A' O' B' A'' O'' B'') :
    AngleCong A O B A'' O'' B'' := by
  obtain ⟨⟨hA, hB, hA', hB'⟩, h1⟩ := first
  obtain ⟨⟨_, _, hA'', hB''⟩, h2⟩ := second
  refine ⟨⟨hA, hB, hA'', hB''⟩, ?_⟩
  refine OrderedField.mul_right_cancel (arms_ne_zero hA' hB') ?_
  generalize dist O A * dist O B = n1 at h1 ⊢
  generalize dist O' A' * dist O' B' = n2 at h1 h2 ⊢
  generalize dist O'' A'' * dist O'' B'' = n3 at h2 ⊢
  grind

theorem angle_swap (A O B : Point Real) (hA : A ≠ O) (hB : B ≠ O) :
    AngleCong A O B B O A := by
  refine ⟨⟨hA, hB, hB, hA⟩, ?_⟩
  simp only [dot]
  grind

theorem angle_ray (l : Line) (o a a' : Real) (B : Point Real)
    (side : 0 < (a - o) * (a' - o)) (hB : B ≠ pt l o) :
    AngleCong (pt l a) (pt l o) B (pt l a') (pt l o) B := by
  have ha : a ≠ o := fun e => by
    rw [e, CommRing.sub_self, CommRing.zero_mul] at side
    exact OrderedField.lt_irrefl 0 side
  have ha' : a' ≠ o := fun e => by
    rw [e, CommRing.sub_self, CommRing.mul_zero] at side
    exact OrderedField.lt_irrefl 0 side
  refine ⟨⟨pt_ne l ha, hB, pt_ne l ha', hB⟩, ?_⟩
  have along : ∀ s, dot (pt l s - pt l o) (B - pt l o) =
      (s - o) * dot l.dir (B - pt l o) := fun s => by
    simp only [dot, sub_x, sub_y, pt]
    grind
  have length : ∀ s, dist (pt l o) (pt l s) = abs (s - o) := fun s => by
    rw [ruler, OrderedField.abs_sub_comm]
  have trade := OrderedField.mul_abs_comm_of_mul_pos side
  rw [along, along, length, length]
  generalize abs (a - o) = p at trade ⊢
  generalize abs (a' - o) = p' at trade ⊢
  grind

/-! ### Similar triangles -/

theorem sas (A O B A' O' B' : Point Real) (k : Real) (hA : A ≠ O) (hB : B ≠ O)
    (hA' : A' ≠ O') (_hB' : B' ≠ O') (hk : 0 < k) (angle : AngleCong A O B A' O' B')
    (sideA : dist O' A' = k * dist O A) (sideB : dist O' B' = k * dist O B) :
    dist A' B' = k * dist A B ∧ (A ≠ B → AngleCong O A B O' A' B') := by
  -- Congruent angles with sides scaled by `k` have dot products scaled by `k²`.
  have dots : dot (A' - O') (B' - O') = k * k * dot (A - O) (B - O) := by
    refine OrderedField.mul_right_cancel (arms_ne_zero hA hB) ?_
    have cosines := angle.2
    rw [sideA, sideB] at cosines
    generalize dist O A = p at cosines ⊢
    generalize dist O B = q at cosines ⊢
    grind
  -- So the law of cosines scales the third side by `k`.
  have third : dist A' B' = k * dist A B := by
    refine Real.sqrt_unique
      (OrderedField.mul_nonneg _ _ (OrderedField.le_of_lt hk) (dist_nonneg A B)) ?_
    have before := law_of_cosines A O B
    have after := law_of_cosines A' O' B'
    rw [← dist_mul_self] at before
    rw [sideA, sideB, dots] at after
    generalize dist O A = p at before after
    generalize dist O B = q at before after
    generalize dist A B = r at before ⊢
    grind
  refine ⟨third, fun hAB => ?_⟩
  have hAB' : A' ≠ B' := fun e => by
    have length := OrderedField.mul_pos hk (dist_pos hAB)
    rw [← third, (dist_eq_zero _ _).mpr e] at length
    exact OrderedField.lt_irrefl 0 length
  refine ⟨⟨Ne.symm hA, Ne.symm hAB, Ne.symm hA', Ne.symm hAB'⟩, ?_⟩
  -- The dot product at the second vertex is `|OA|² - (A - O) · (B - O)`.
  have corner : ∀ X Y Z : Point Real, dot (Y - X) (Z - X) =
      dist Y X * dist Y X - dot (X - Y) (Z - Y) := fun X Y Z => by
    rw [dist_mul_self]
    simp only [distSq, dot, sub_x, sub_y]
    grind
  rw [corner A O B, corner A' O' B', dots, dist_comm A' O', sideA, dist_comm A O, third]
  generalize dist O A = p
  generalize dist A B = r
  grind

/-! ### Right angles -/

/-- The dot product of an arm with an arm along a line, from a point on it. -/
private theorem dot_arm (l : Line) (A : Point Real) (s o : Real) :
    dot (A - pt l o) (pt l s - pt l o) = (s - o) * dot (A - pt l o) l.dir := by
  simp only [dot, sub_x, sub_y, pt]
  grind

/-- An angle is congruent to its supplement, as in `Geometry.RightAngle`, just
when its arms are orthogonal. -/
theorem rightAngle_iff (A O B : Point Real) :
    (∃ l o b, pt l o = O ∧ pt l b = B ∧ b ≠ o ∧ AngleCong A O B A O (pt l (o + o - b))) ↔
      A ≠ O ∧ B ≠ O ∧ dot (A - O) (B - O) = 0 := by
  constructor
  · rintro ⟨l, o, b, rfl, rfl, _, ⟨⟨hA, hB, _, _⟩, cosines⟩⟩
    refine ⟨hA, hB, ?_⟩
    -- The arm to the reflected point has the same length and the opposite cosine.
    have opposite : dot (A - pt l o) (pt l (o + o - b) - pt l o) =
        -dot (A - pt l o) (pt l b - pt l o) := by
      rw [dot_arm, dot_arm, CommRing.reflect_sub, ← CommRing.neg_sub b o, CommRing.neg_mul]
    have equal : dist (pt l o) (pt l (o + o - b)) = dist (pt l o) (pt l b) := by
      have back : o - (o + o - b) = b - o := by grind
      rw [ruler, ruler, back, OrderedField.abs_sub_comm]
    rw [opposite, equal] at cosines
    refine OrderedField.add_self_eq_zero
      (OrderedField.eq_zero_of_mul_eq_zero (arms_ne_zero hA hB) ?_)
    generalize dist (pt l o) A * dist (pt l o) (pt l b) = n at cosines ⊢
    generalize dot (A - pt l o) (pt l b - pt l o) = c at cosines ⊢
    grind
  · rintro ⟨hA, hB, orthogonal⟩
    have hOB : O ≠ B := Ne.symm hB
    have atO := lineThrough_zero O B hOB
    have atB := lineThrough_dist O B hOB
    have apart : dist O B ≠ 0 := dist_ne_zero hOB
    refine ⟨lineThrough O B hOB, 0, dist O B, atO, atB, apart, ?_⟩
    have reflected : pt (lineThrough O B hOB) (0 + 0 - dist O B) ≠ O := by
      have ne := pt_ne (lineThrough O B hOB) (OrderedField.reflect_ne apart)
      rwa [atO] at ne
    refine ⟨⟨hA, hB, hA, reflected⟩, ?_⟩
    -- Both cosines are zero.
    have along : ∀ s, dot (A - O) (pt (lineThrough O B hOB) s - O) =
        s * dot (A - O) (lineThrough O B hOB).dir := fun s => by
      have h := dot_arm (lineThrough O B hOB) A s 0
      rwa [atO, CommRing.sub_zero] at h
    have to_B := along (dist O B)
    rw [atB, orthogonal] at to_B
    have zero : dot (A - O) (lineThrough O B hOB).dir = 0 :=
      OrderedField.eq_zero_of_mul_eq_zero apart to_B.symm
    rw [orthogonal, along, zero, CommRing.mul_zero, CommRing.zero_mul, CommRing.zero_mul]

end Model

end FromScratch
