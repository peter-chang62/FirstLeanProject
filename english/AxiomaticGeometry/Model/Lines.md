# The model: lines and rulers

Source: [Lines.lean](../../../FromScratch/FromScratch/AxiomaticGeometry/Model/Lines.lean)

## Strategy

The [axioms](../Axioms.md) need a set of lines, each with a ruler. In [the model](../Model.md), a line *is* a ruler: a base point P and a direction d of length one. The point at coordinate t is

> P + t d.

Two different pairs (P, d) can trace the same points, for instance with another base point. The axioms allow that.

- **Ruler.** The distance from P + s d to P + t d is \|s − t\| times the length of d, which is 1.
- **A line through A and B.** Take P = A and d = (B − A)/AB. Then A is at coordinate 0 and B at AB.
- **Uniqueness.** A line through A and B consists of the points A + r (B − A). This description does not mention the line, so any two such lines have the same points.
- **The equality case.** If AC = AB + BC, then [the distance file](Distance.md) gives that AB and BC are parallel, and so B is on the line through A and C.

[`grind`](Setup.md) knows nothing about inverses. So where 1/AB appears, the proofs replace it by a letter i and, where they need it, keep the fact AB · i = 1.

## Line by line

[Reading Lean](../../lean-primer.md) explains the syntax and tactics used here.

```lean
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
```

A comment, two imports, the namespaces and a section heading.

### Lines and the ruler

```lean
/-- A line: where coordinate `0` is, and a direction of length one. -/
structure Line where
  base : Point Real
  dir : Point Real
  unit : dot dir dir = 1

/-- The point at coordinate `t`. -/
def pt (l : Line) (t : Real) : Point Real :=
  ⟨l.base.x + t * l.dir.x, l.base.y + t * l.dir.y⟩
```

A `Line` has a `base` point, a direction `dir`, and a proof `unit` that dir · dir = 1. `pt l t` is base + t · dir, written out in coordinates.

```lean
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
```

`ruler`, the axiom: the distance between the points at s and t is \|s − t\|.

- The squared distance is (s − t)² (d.x² + d.y²) (`factor`, an identity), and the second factor is 1.
- The square root of (s − t)² is \|s − t\|, because \|s − t\| is non-negative and its square is (s − t)².

```lean
theorem pt_ne (l : Line) {s t : Real} (h : s ≠ t) : pt l s ≠ pt l t := fun e => by
  have length := ruler l s t
  rw [e, (dist_eq_zero _ _).mpr rfl] at length
  exact h (CommRing.eq_of_sub_eq_zero (OrderedField.eq_zero_of_abs_eq_zero length.symm))
```

`pt_ne`: different coordinates give different points. If the two points were equal, their distance 0 would equal \|s − t\|, so s = t.

```lean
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
```

`lineThrough A B h`, where h says A ≠ B: the line with base A and direction (B − A) times 1/AB.

To be a line it needs a proof that the direction has length one.

- `inverse`: AB · (1/AB) = 1, since AB ≠ 0.
- `length`: AB² is the sum of the squared coordinate differences.
- `show` writes out dir · dir. The two `generalize` lines replace 1/AB by i and AB by d. What is left is: if d · i = 1 and d² = X² + Y², then (X i)² + (Y i)² = 1. `grind` proves it.

```lean
theorem lineThrough_zero (A B : Point Real) (h : A ≠ B) : pt (lineThrough A B h) 0 = A := by
  refine point_ext ?_ ?_
  · show A.x + 0 * _ = A.x
    rw [CommRing.zero_mul, CommRing.add_zero]
  · show A.y + 0 * _ = A.y
    rw [CommRing.zero_mul, CommRing.add_zero]
```

`lineThrough_zero`: at coordinate 0 this line is at A, because A + 0 · (anything) = A. The `_` stands for the direction's coordinate.

```lean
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
```

`lineThrough_dist`: at coordinate AB it is at B. In each coordinate, A.x + AB · ((B.x − A.x) / AB) = B.x, by the same replacement of the inverse.

```lean
theorem line_exists (A B : Point Real) (h : A ≠ B) :
    ∃ l s t, pt l s = A ∧ pt l t = B :=
  ⟨lineThrough A B h, 0, dist A B, lineThrough_zero A B h, lineThrough_dist A B h⟩
```

`line_exists`, the axiom: two different points are on a line, at coordinates 0 and AB.

```lean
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
```

`on_line_iff`: if the line l passes through A and B, with A ≠ B, then P is on l exactly when P = A + r (B − A) for some r.

- `obtain ⟨a, rfl⟩` takes the coordinate a of A and replaces A by `pt l a` everywhere. The same is done for B, at b.
- `apart`: b − a ≠ 0, since A ≠ B. So it has an inverse.

```lean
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
```

- **A point of the line is of that form.** For the point at s, take r = (s − a)/(b − a).
- **A point of that form is on the line.** It is at coordinate a + r (b − a).

In both, the two coordinates are checked by the same commands (`all_goals`).

```lean
theorem line_unique (A B : Point Real) (l m : Line) (h : A ≠ B)
    (lA : ∃ s, pt l s = A) (lB : ∃ s, pt l s = B)
    (mA : ∃ s, pt m s = A) (mB : ∃ s, pt m s = B) (P : Point Real) :
    (∃ s, pt l s = P) ↔ (∃ s, pt m s = P) := by
  rw [on_line_iff l h lA lB, on_line_iff m h mA mB]
```

`line_unique`, the axiom: two lines through A and B have the same points. Both sides of the equivalence are rewritten to the same statement by `on_line_iff`.

```lean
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
```

`pt_of_cross_eq_zero`: if P − base is parallel to the direction (their cross product is 0), then P is on the line, at the coordinate (P − base) · dir, which is the projection of P onto the line.

```lean
theorem triangle_eq (A B C : Point Real) (hAC : A ≠ C)
    (h : dist A C = dist A B + dist B C) :
    ∃ l a b c, pt l a = A ∧ pt l b = B ∧ pt l c = C := by
  refine ⟨lineThrough A C hAC, 0, _, dist A C, lineThrough_zero A C hAC,
    pt_of_cross_eq_zero _ B ?_, lineThrough_dist A C hAC⟩
  have parallel := cross_eq_zero_of_dist_add h
  simp only [cross, lineThrough, sub_x, sub_y] at parallel ⊢
  generalize (dist A C)⁻¹ = i
  grind
```

`triangle_eq`, the axiom: if AC = AB + BC then A, B and C are on one line.

The line is the one through A and C. A is at 0 and C at AC, and B is put at the coordinate given by the projection, which the `_` stands for. The remaining goal `?_` is that B − A is parallel to the direction. `parallel` says (A − B) × (B − C) = 0, from [the distance file](Distance.md). With both unfolded and 1/AC called i, `grind` derives one from the other.

```lean
end Model

end FromScratch
```

Closes the namespaces.
