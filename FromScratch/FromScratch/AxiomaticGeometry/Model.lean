/-
The coordinate plane over the reals is a model of the Level 3 axioms, so they
do not contradict each other.

Points are the points of Level 2 and the distance is `dist`. A line is a base
point and a direction of length one. Two angles are congruent when their arms
have non-zero length and their cosines agree, compared by cross-multiplying, so
there is no division and no trigonometry.

`grind` does the polynomial identities here, and nothing else.
-/
import FromScratch.AxiomaticGeometry.Pythagorean
import FromScratch.CoordinateGeometry.Distance

namespace FromScratch

namespace Model

/-! ### Letting `grind` use the ring structure of the reals -/

private noncomputable def power (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => power x n * x

/-- The reals as one of `grind`'s commutative rings. Only the ring: `grind`'s
fields need `0⁻¹ = 0`, which `OrderedField` does not promise. -/
noncomputable local instance grindRing : Lean.Grind.CommRing Real where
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

private theorem sub_x (A B : Point Real) : (A - B).x = A.x - B.x := rfl

private theorem sub_y (A B : Point Real) : (A - B).y = A.y - B.y := rfl

private theorem point_ext {A B : Point Real} (hx : A.x = B.x) (hy : A.y = B.y) :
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

private theorem dist_ne_zero {A B : Point Real} (h : A ≠ B) : dist A B ≠ 0 :=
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

/-! ### Lines and the ruler -/

/-- A line: where coordinate `0` is, and a direction of length one. -/
structure Line where
  base : Point Real
  dir : Point Real
  unit : dot dir dir = 1

/-- The point at coordinate `t`. -/
def pt (l : Line) (t : Real) : Point Real :=
  ⟨l.base.x + t * l.dir.x, l.base.y + t * l.dir.y⟩

theorem ruler (l : Line) (s t : Real) : dist (pt l s) (pt l t) = abs (s - t) := by
  have unit : l.dir.x * l.dir.x + l.dir.y * l.dir.y = 1 := l.unit
  have square : distSq (pt l s) (pt l t) = (s - t) * (s - t) := by
    have factor : distSq (pt l s) (pt l t) =
        (s - t) * (s - t) * (l.dir.x * l.dir.x + l.dir.y * l.dir.y) := by
      simp only [distSq, dot, sub_x, sub_y, pt]
      grind
    rw [factor, unit, CommRing.mul_comm, CommRing.one_mul]
  unfold dist
  rw [square]
  exact Real.sqrt_unique (OrderedField.abs_nonneg _) (OrderedField.abs_mul_abs_self _)

theorem pt_ne (l : Line) {s t : Real} (h : s ≠ t) : pt l s ≠ pt l t := fun e => by
  have length := ruler l s t
  rw [e, (dist_eq_zero _ _).mpr rfl] at length
  exact h (CommRing.eq_of_sub_eq_zero (OrderedField.eq_zero_of_abs_eq_zero length.symm))

/-- The line from `A` towards `B`, with coordinate `0` at `A`. -/
noncomputable def lineThrough (A B : Point Real) (h : A ≠ B) : Line where
  base := A
  dir := ⟨(B.x - A.x) * (dist A B)⁻¹, (B.y - A.y) * (dist A B)⁻¹⟩
  unit := by
    have inverse : dist A B * (dist A B)⁻¹ = 1 :=
      OrderedField.mul_inv_cancel _ (dist_ne_zero h)
    have length : dist A B * dist A B =
        (B.x - A.x) * (B.x - A.x) + (B.y - A.y) * (B.y - A.y) := by
      rw [dist_comm, dist_mul_self]
      rfl
    show (B.x - A.x) * (dist A B)⁻¹ * ((B.x - A.x) * (dist A B)⁻¹) +
        (B.y - A.y) * (dist A B)⁻¹ * ((B.y - A.y) * (dist A B)⁻¹) = 1
    generalize (dist A B)⁻¹ = i at inverse ⊢
    generalize dist A B = d at inverse length
    grind

theorem lineThrough_zero (A B : Point Real) (h : A ≠ B) : pt (lineThrough A B h) 0 = A := by
  refine point_ext ?_ ?_
  · show A.x + 0 * _ = A.x
    rw [CommRing.zero_mul, CommRing.add_zero]
  · show A.y + 0 * _ = A.y
    rw [CommRing.zero_mul, CommRing.add_zero]

theorem lineThrough_dist (A B : Point Real) (h : A ≠ B) :
    pt (lineThrough A B h) (dist A B) = B := by
  have inverse : dist A B * (dist A B)⁻¹ = 1 :=
    OrderedField.mul_inv_cancel _ (dist_ne_zero h)
  refine point_ext ?_ ?_
  · show A.x + dist A B * ((B.x - A.x) * (dist A B)⁻¹) = B.x
    generalize (dist A B)⁻¹ = i at inverse ⊢
    generalize dist A B = d at inverse ⊢
    grind
  · show A.y + dist A B * ((B.y - A.y) * (dist A B)⁻¹) = B.y
    generalize (dist A B)⁻¹ = i at inverse ⊢
    generalize dist A B = d at inverse ⊢
    grind

theorem line_exists (A B : Point Real) (h : A ≠ B) :
    ∃ l s t, pt l s = A ∧ pt l t = B :=
  ⟨lineThrough A B h, 0, dist A B, lineThrough_zero A B h, lineThrough_dist A B h⟩

/-- A line through two different points `A` and `B` consists of the points
`A + r (B - A)`. The right hand side does not mention the line. -/
theorem on_line_iff (l : Line) {A B : Point Real} (h : A ≠ B)
    (hA : ∃ s, pt l s = A) (hB : ∃ s, pt l s = B) (P : Point Real) :
    (∃ s, pt l s = P) ↔
      ∃ r, P = ⟨A.x + r * (B.x - A.x), A.y + r * (B.y - A.y)⟩ := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  have apart : b - a ≠ 0 := fun e =>
    h (congrArg (pt l) (CommRing.eq_of_sub_eq_zero e).symm)
  have inverse : (b - a) * (b - a)⁻¹ = 1 := OrderedField.mul_inv_cancel _ apart
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(s - a) * (b - a)⁻¹, point_ext ?_ ?_⟩
    all_goals
      simp only [pt]
      generalize (b - a)⁻¹ = i at inverse ⊢
      grind
  · rintro ⟨r, rfl⟩
    refine ⟨a + r * (b - a), point_ext ?_ ?_⟩
    all_goals
      simp only [pt]
      grind

theorem line_unique (A B : Point Real) (l m : Line) (h : A ≠ B)
    (lA : ∃ s, pt l s = A) (lB : ∃ s, pt l s = B)
    (mA : ∃ s, pt m s = A) (mB : ∃ s, pt m s = B) (P : Point Real) :
    (∃ s, pt l s = P) ↔ (∃ s, pt m s = P) := by
  rw [on_line_iff l h lA lB, on_line_iff m h mA mB]

/-- A point whose offset from the base is parallel to the direction is on the
line, at the coordinate given by the projection. -/
theorem pt_of_cross_eq_zero (l : Line) (P : Point Real)
    (h : cross l.dir (P - l.base) = 0) : pt l (dot (P - l.base) l.dir) = P := by
  have unit : l.dir.x * l.dir.x + l.dir.y * l.dir.y = 1 := l.unit
  simp only [cross, sub_x, sub_y] at h
  refine point_ext ?_ ?_
  all_goals
    simp only [pt, dot, sub_x, sub_y]
    grind

theorem triangle_eq (A B C : Point Real) (hAC : A ≠ C)
    (h : dist A C = dist A B + dist B C) :
    ∃ l a b c, pt l a = A ∧ pt l b = B ∧ pt l c = C := by
  refine ⟨lineThrough A C hAC, 0, _, dist A C, lineThrough_zero A C hAC,
    pt_of_cross_eq_zero _ B ?_, lineThrough_dist A C hAC⟩
  have parallel := cross_eq_zero_of_dist_add h
  simp only [cross, lineThrough, sub_x, sub_y] at parallel ⊢
  generalize (dist A C)⁻¹ = i
  grind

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

/-! ### The model -/

/-- The real coordinate plane, as a geometry in the sense of the axioms. -/
noncomputable def coordinatePlane : Geometry Real where
  Point := Point Real
  Line := Model.Line
  dist := dist
  pt := Model.pt
  angleCong := Model.AngleCong
  dist_nonneg := dist_nonneg
  dist_comm := Model.dist_comm
  dist_eq_zero := Model.dist_eq_zero
  line_exists := Model.line_exists
  line_unique := Model.line_unique
  ruler := Model.ruler
  triangle := Model.triangle
  triangle_eq := Model.triangle_eq
  angle_refl := Model.angle_refl
  angle_symm := Model.angle_symm
  angle_trans := Model.angle_trans
  angle_swap := Model.angle_swap
  angle_ray := Model.angle_ray
  sas := Model.sas

/-- In the coordinate plane, a right angle in the sense of the axioms is exactly
a pair of orthogonal arms, as in Level 1. -/
theorem coordinatePlane_rightAngle_iff (A O B : Point Real) :
    coordinatePlane.RightAngle A O B ↔ A ≠ O ∧ B ≠ O ∧ dot (A - O) (B - O) = 0 :=
  Model.rightAngle_iff A O B

end FromScratch
