/-
Lines of the coordinate plane, each with a ruler. A line is a base point and a
direction of length one.

Builds on `Distance.lean` and `Algebra/AbsoluteValue.lean`.
-/
import FromScratch.Algebra.AbsoluteValue
import FromScratch.AxiomaticGeometry.Model.Distance

namespace FromScratch

namespace Model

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

end Model

end FromScratch
