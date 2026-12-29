# The model: distance

Source: [Distance.lean](../../../FromScratch/FromScratch/AxiomaticGeometry/Model/Distance.lean)

## Strategy

This file proves the [axioms](../Axioms.md) about distance for the real plane: symmetry, AB = 0 only when A = B, and the triangle inequality. (That AB ≥ 0 was already proved with [the distance](../../CoordinateGeometry/Distance.md).) It works with squared distances where it can, since those are polynomials in the coordinates.

**The triangle inequality.** Let u = A − B and v = B − C, so that u + v = A − C.

1. **Cauchy–Schwarz.** By [Lagrange's identity](Setup.md), (u · v)² + (u × v)² = (AB · BC)². So (u · v)² ≤ (AB · BC)², and u · v ≤ AB · BC.
2. **Expanding.** AC² = AB² + BC² + 2 u · v ≤ AB² + BC² + 2 AB · BC = (AB + BC)².
3. Both AC and AB + BC are non-negative, so AC ≤ AB + BC.

**The equality case.** If AC = AB + BC, then step 2 is an equality, so u · v = AB · BC. Then Lagrange's identity leaves (u × v)² = 0: the two sides are parallel. [Model/Lines](Lines.md) turns this into the axiom `triangle_eq`, that A, B and C are on one line.

The file also proves the **law of cosines** in the form AB² + 2 (A − O) · (B − O) = OA² + OB², which [Model/Angles](Angles.md) uses for similar triangles.

## Line by line

[Reading Lean](../../lean-primer.md) explains the syntax and tactics used here.

```lean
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
```

A comment, two imports, the namespaces and a section heading. Inside `namespace Model`, the names `dist_comm` and so on are new ones, `Model.dist_comm` and so on, and `grind` can do algebra with reals.

### Distance

```lean
theorem dist_comm (A B : Point Real) : dist A B = dist B A := by
  have symm : distSq A B = distSq B A := by
    simp only [distSq, dot, sub_x, sub_y]
    grind
  unfold dist
  rw [symm]
```

`dist_comm`: AB = BA. First the squared distances agree (a polynomial identity). Then `unfold dist` shows the square roots, and replacing one squared distance by the other finishes.

```lean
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
```

`dist_eq_zero`, left to right: if AB = 0 then A = B.

- `sum`: the squared distance is AB · AB = 0.
- It is a sum of two squares, each non-negative, so both are 0 (`both`).
- `root`: a real number whose square is 0 is 0. If t ≠ 0, then t · t = 0 would force the second factor t to be 0.
- So both differences of coordinates are 0, and `point_ext` gives A = B.

```lean
  · intro h
    subst h
    refine Real.sqrt_unique (OrderedField.le_refl 0) ?_
    simp only [distSq, dot, sub_x, sub_y]
    grind
```

Right to left: AA = 0. `sqrt_unique` says that the square root of a number is y if y ≥ 0 and y · y is that number. Here y = 0, so it remains to check that 0 · 0 is the squared distance from A to itself.

```lean
theorem dist_pos {A B : Point Real} (h : A ≠ B) : 0 < dist A B :=
  (OrderedField.lt_iff _ _).mpr
    ⟨dist_nonneg A B, fun e => h ((dist_eq_zero A B).mp e.symm)⟩

theorem dist_ne_zero {A B : Point Real} (h : A ≠ B) : dist A B ≠ 0 :=
  fun e => h ((dist_eq_zero A B).mp e)
```

`dist_pos`: different points are at a positive distance. `dist_ne_zero`: in particular not at distance 0.

```lean
/-- The law of cosines, for the angle at `O`. -/
theorem law_of_cosines (A O B : Point Real) :
    distSq A B + (dot (A - O) (B - O) + dot (A - O) (B - O)) =
      dist O A * dist O A + dist O B * dist O B := by
  rw [dist_mul_self, dist_mul_self]
  simp only [distSq, dot, sub_x, sub_y]
  grind
```

`law_of_cosines`, for the angle at O. `rw [dist_mul_self, dist_mul_self]` replaces OA · OA and OB · OB by squared distances, and what remains is an identity of polynomials.

### The triangle inequality

```lean
/-! ### The triangle inequality -/

/-- The Cauchy–Schwarz inequality for two consecutive sides. -/
theorem dot_le (A B C : Point Real) : dot (A - B) (B - C) ≤ dist A B * dist B C := by
  refine OrderedField.le_of_mul_self_le
    (OrderedField.mul_nonneg _ _ (dist_nonneg A B) (dist_nonneg B C)) ?_
```

`dot_le`: (A − B) · (B − C) ≤ AB · BC. The right side is non-negative, so it is enough to compare squares (`le_of_mul_self_le`): that is the new goal.

```lean
  have square : dist A B * dist B C * (dist A B * dist B C) =
      dot (A - B) (B - C) * dot (A - B) (B - C) +
        cross (A - B) (B - C) * cross (A - B) (B - C) := by
    have h1 : dist A B * dist A B = dot (A - B) (A - B) := dist_mul_self A B
    have h2 : dist B C * dist B C = dot (B - C) (B - C) := dist_mul_self B C
    rw [lagrange, ← h1, ← h2]
    grind
```

`square`: (AB · BC)² = (u · v)² + (u × v)². `h1` and `h2` say AB · AB = u · u and BC · BC = v · v. After `lagrange` rewrites the right side as (u · u)(v · v), and `h1`, `h2` are used backwards, both sides are the product of AB, AB, BC and BC.

```lean
  rw [square]
  have bigger := OrderedField.add_le_add_left 0 _
    (OrderedField.mul_self_nonneg (cross (A - B) (B - C)))
    (dot (A - B) (B - C) * dot (A - B) (B - C))
  rwa [CommRing.add_zero] at bigger
```

`bigger`: adding the square (u × v)² does not make (u · v)² smaller. So (u · v)² ≤ (u · v)² + (u × v)², which is (AB · BC)².

```lean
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
```

Two identities used twice below.

- `split_side`: AC² = AB² + BC² + 2 (A − B) · (B − C).
- `sum_square`: (p + q)² = p² + q² + 2pq.

```lean
theorem triangle (A B C : Point Real) : dist A C ≤ dist A B + dist B C := by
  refine OrderedField.le_of_mul_self_le
    (OrderedField.add_nonneg (dist_nonneg A B) (dist_nonneg B C)) ?_
  rw [split_side A B C, sum_square]
  exact OrderedField.add_le_add_left _ _
    (OrderedField.add_le_add (dot_le A B C) (dot_le A B C)) _
```

`triangle`: AC ≤ AB + BC. It is enough to compare squares. After expanding both, the two sides differ only in that one has 2 u · v where the other has 2 AB · BC, and `dot_le` compares these.

### The equality case

```lean
/-- In the equality case of the triangle inequality the two sides are parallel. -/
theorem cross_eq_zero_of_dist_add {A B C : Point Real}
    (h : dist A C = dist A B + dist B C) : cross (A - B) (B - C) = 0 := by
  -- Both expansions of `|AC|²` agree, so `(A - B) · (B - C) = |AB| |BC|`.
  have twice : dot (A - B) (B - C) + dot (A - B) (B - C) =
      dist A B * dist B C + dist A B * dist B C := by
    have expand := split_side A B C
    rw [h, sum_square] at expand
    exact (CommRing.add_left_cancel expand).symm
```

`cross_eq_zero_of_dist_add`: if AC = AB + BC then (A − B) × (B − C) = 0.

`twice`: 2 u · v = 2 AB · BC. In `split_side`, AC is replaced by AB + BC and expanded. The squares cancel from both sides (`add_left_cancel`).

```lean
  have once : dot (A - B) (B - C) = dist A B * dist B C := by
    refine CommRing.eq_of_sub_eq_zero (OrderedField.add_self_eq_zero ?_)
    grind
```

`once`: u · v = AB · BC. The difference added to itself is 0, so the difference is 0 (`add_self_eq_zero`).

```lean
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
```

- `square`: (u × v)² = 0. In Lagrange's identity, u · v is replaced by AB · BC, and u · u, v · v by AB², BC². Then both sides have the term (AB · BC)², and what is left says (u × v)² = 0.
- A real number whose square is 0 is 0, so u × v = 0.

The last lines close the namespaces.
