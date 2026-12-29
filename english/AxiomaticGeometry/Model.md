# The model: the axioms hold in the coordinate plane

Source: [Model.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Model.lean)

## Strategy

**Why this is needed.** The [axioms](Axioms.md) are only assumed. If no geometry with a right triangle satisfied them, [the theorem](Pythagorean.md) would be about nothing. The way to rule that out is to exhibit a geometry that satisfies them all and has right triangles.

Avoiding a contradiction alone would be cheap: a geometry with no points and no lines satisfies every axiom. The model below is a real plane, and by the last statement on this page any two orthogonal non-zero arms in it form a right angle.

**The geometry.** The points are pairs of real numbers, with the project's own [reals](../Reals/Definition.md). The distance is the usual [distance](../CoordinateGeometry/Distance.md).

| Object | In the model | Its axioms are proved in |
| --- | --- | --- |
| point | a pair (x, y) | |
| distance | √((x − x')² + (y − y')²) | [Distance](../CoordinateGeometry/Distance.md) (`dist_nonneg`), [Model/Distance](Model/Distance.md) |
| line with its ruler | a base point and a direction of length 1 | [Model/Lines](Model/Lines.md), which also has `triangle_eq` |
| angle congruence | equal cosines | [Model/Angles](Model/Angles.md) |

[Model/Setup](Model/Setup.md) prepares the algebra that those proofs use.

**The two right angles agree.** The model also shows that the definition from the axioms means what it should. In this plane, "∠AOB is congruent to its supplement" holds exactly when A and B differ from O and the arms are orthogonal, (A − O) · (B − O) = 0, which is the hypothesis of [the coordinate theorem](../CoordinateGeometry/PythagoreanSq.md).

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax used here.

```lean
/-
The coordinate plane over the reals is a model of the axioms of `Axioms.lean`,
so they do not contradict each other.

Points are the points of `CoordinateGeometry/` and the distance is `dist`. The
proofs of the axioms are in `Model/`; this file puts them together.

Builds on `Axioms.lean` and `Model/`.
-/
import FromScratch.AxiomaticGeometry.Axioms
import FromScratch.AxiomaticGeometry.Model.Angles

namespace FromScratch
```

A comment, two imports (the axioms, and the last of the four files in `Model/`, which imports the others), and the namespace.

```lean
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
```

`coordinatePlane : Geometry Real` is a geometry whose lengths are real numbers. The `where` block gives every part of the structure: first the five objects, then a proof of each axiom, in the order of [Axioms.lean](Axioms.md).

Each line reads "this part is that declaration". Lean accepts a line only if the declaration proves exactly the axiom, stated for these objects, so this definition is where the consistency claim is checked. `noncomputable` is there because the distance is a square root that cannot be run as a program.

```lean
/-- In the coordinate plane, a right angle in the sense of the axioms is exactly
a pair of orthogonal arms, as in `pythagorean_sq`. -/
theorem coordinatePlane_rightAngle_iff (A O B : Point Real) :
    coordinatePlane.RightAngle A O B ↔ A ≠ O ∧ B ≠ O ∧ dot (A - O) (B - O) = 0 :=
  Model.rightAngle_iff A O B

end FromScratch
```

`coordinatePlane_rightAngle_iff`: for points of the real plane,

> ∠AOB is right (in the sense of the axioms) if and only if A ≠ O, B ≠ O and (A − O) · (B − O) = 0.

The proof is `Model.rightAngle_iff`, from [Model/Angles](Model/Angles.md). The last line closes the namespace.
