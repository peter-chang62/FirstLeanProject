# The axioms of plane geometry

Source: [Axioms.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Axioms.lean)

## Strategy

The [coordinate proof](../CoordinateGeometry/PythagoreanSq.md) says what a right angle is with a formula in coordinates. This file starts again without coordinates: it says what a plane geometry is by listing what its points, lines, distances and angles must satisfy. A theorem proved from the list, as [this one](Pythagorean.md) is, holds in every geometry satisfying it.

The system is in the style of Birkhoff and SMSG: distances are numbers, taken from any [ordered field](../Algebra/OrderedField.md) F, and similar triangles are assumed outright.

**The objects.** Points; lines; a distance between two points, in F; a *ruler* on each line, giving the point at each coordinate t in F; and a relation ∠AOB ≅ ∠A'O'B' between angles. An angle is just three points, with vertex O and arms to A and B. There are no angle measures.

**The axioms.** Below, "on the line l" means "the point at some coordinate of l".

| Name | Says |
| --- | --- |
| `dist_nonneg` | AB ≥ 0 |
| `dist_comm` | AB = BA |
| `dist_eq_zero` | AB = 0 exactly when A = B |
| `line_exists` | two different points are on a common line |
| `line_unique` | two lines through the same two different points consist of the same points |
| `ruler` | the distance between the points at coordinates s and t of a line is \|s − t\| |
| `triangle` | AC ≤ AB + BC |
| `triangle_eq` | if A ≠ C and AC = AB + BC, then A, B and C are on one line |
| `angle_refl` | ∠AOB ≅ ∠AOB, when A and B are not O |
| `angle_symm`, `angle_trans` | congruence is symmetric and transitive |
| `angle_swap` | ∠AOB ≅ ∠BOA, when A and B are not O |
| `angle_ray` | moving A along its ray from O does not change ∠AOB, when B is not O |
| `sas` | two triangles with a congruent angle and the two sides at it in the same ratio k are similar |

**Similar triangles** carry the weight. The case k = 1 is the usual side-angle-side congruence, and the freedom to choose k is what makes the geometry Euclidean: in hyperbolic geometry there are no similar triangles of different sizes. No parallel postulate is listed separately.

**What is not assumed.** No axiom fixes the dimension. Nothing says that there are three points not on one line, or that all points lie in one plane. The theorem about a right triangle does not need either.

**Right angles.** The definition is Euclid's: an angle is right when it is congruent to its supplement. To get the supplement of ∠AOB, reflect B through O on the line OB.

```
            A
            |
            |
   B' ------O------ B        ∠AOB is right when ∠AOB ≅ ∠AOB'
```

**Is the theorem about anything?** A geometry with no points and no lines satisfies every axiom, so the list does not contradict itself, but that is no comfort. [Model.lean](Model.md) shows more: the real coordinate plane satisfies the axioms, so there are geometries with right triangles for the theorem to speak of.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax used here.

```lean
/-
Axioms for plane geometry in the style of Birkhoff and SMSG: points, lines,
lengths as numbers from an ordered field, and similar triangles. There are no
coordinates. This is not Euclid's or Hilbert's original system, which has no
numbers.

A theorem from contradictory axioms proves nothing, so `Model.lean` builds
these on the real coordinate plane.

Builds on `Algebra/` only.
-/
import FromScratch.Algebra.AbsoluteValue

namespace FromScratch
```

A comment describing the file, one import (the [absolute value](../Algebra/AbsoluteValue.md), which brings ordered fields with it), and the namespace.

```lean
/-- A plane geometry whose lengths are numbers in `F`. -/
structure Geometry (F : Type) [OrderedField F] where
  Point : Type
  Line : Type
  dist : Point → Point → F
  /-- The ruler on a line: the point at each coordinate. -/
  pt : Line → F → Point
  /-- `angleCong A O B A' O' B'` says `∠AOB ≅ ∠A'O'B'`. -/
  angleCong : Point → Point → Point → Point → Point → Point → Prop
```

A `Geometry F` is a bundle of the following. F is an ordered field, and the lengths are its elements.

- `Point` and `Line`: two sets. Nothing is said about what their elements are. In particular a line is not defined to be a set of points.
- `dist A B`: an element of F, for any two points.
- `pt l t`: the point of the line l at coordinate t.
- `angleCong`: a statement about six points, read as ∠AOB ≅ ∠A'O'B'.

The remaining parts of the bundle are the axioms. To have a `Geometry F` is to have the objects together with a proof of each.

```lean
  -- distance
  dist_nonneg : ∀ A B, 0 ≤ dist A B
  dist_comm : ∀ A B, dist A B = dist B A
  dist_eq_zero : ∀ A B, dist A B = 0 ↔ A = B
```

Distance is non-negative and symmetric, and it is zero only between a point and itself.

```lean
  -- lines and ruler
  line_exists : ∀ A B, A ≠ B → ∃ l s t, pt l s = A ∧ pt l t = B
  line_unique : ∀ A B l m, A ≠ B → (∃ s, pt l s = A) → (∃ s, pt l s = B) →
    (∃ s, pt m s = A) → (∃ s, pt m s = B) → ∀ P, (∃ s, pt l s = P) ↔ (∃ s, pt m s = P)
  ruler : ∀ l s t, dist (pt l s) (pt l t) = abs (s - t)
```

- `line_exists`: if A ≠ B, there are a line l and coordinates s and t at which l has A and B.
- `line_unique`: suppose A ≠ B and both l and m pass through A and B. Then every point P is on l exactly when it is on m. This does not say l = m: two lines of the structure may have the same points, with different rulers.
- `ruler`: the distance between two points of a line is the absolute value of the difference of their coordinates. So each line is a copy of F: every element of F names a point, and different elements name different points.

```lean
  triangle : ∀ A B C, dist A C ≤ dist A B + dist B C
  triangle_eq : ∀ A B C, A ≠ C → dist A C = dist A B + dist B C →
    ∃ l a b c, pt l a = A ∧ pt l b = B ∧ pt l c = C
```

- `triangle`: the triangle inequality.
- `triangle_eq`: the equality case. If A ≠ C and AC = AB + BC, one line passes through all of A, B and C.

```lean
  -- angles
  angle_refl : ∀ A O B, A ≠ O → B ≠ O → angleCong A O B A O B
  angle_symm : ∀ A O B A' O' B', angleCong A O B A' O' B' → angleCong A' O' B' A O B
  angle_trans : ∀ A O B A' O' B' A'' O'' B'', angleCong A O B A' O' B' →
    angleCong A' O' B' A'' O'' B'' → angleCong A O B A'' O'' B''
  angle_swap : ∀ A O B, A ≠ O → B ≠ O → angleCong A O B B O A
  angle_ray : ∀ l o a a' B, 0 < (a - o) * (a' - o) → B ≠ pt l o →
    angleCong (pt l a) (pt l o) B (pt l a') (pt l o) B
```

- `angle_refl`, `angle_symm`, `angle_trans`: congruence is an equivalence relation on angles whose two arms have different ends from the vertex.
- `angle_swap`: an angle is congruent to itself read the other way round.
- `angle_ray`: take a line l, a vertex at coordinate o, two coordinates a and a', and a point B other than the vertex. The condition `0 < (a - o) * (a' - o)` says that a and a' are on the same side of o. Writing (a) for the point of l at coordinate a, the conclusion is ∠(a) O B ≅ ∠(a') O B. So an angle depends on the ray an arm lies on, not on which point of the ray is used. The axiom moves the first arm only; [Basics.lean](Basics.md) derives the same for the second.

```lean
  -- similar triangles
  sas : ∀ A O B A' O' B' k, A ≠ O → B ≠ O → A' ≠ O' → B' ≠ O' → 0 < k →
    angleCong A O B A' O' B' → dist O' A' = k * dist O A → dist O' B' = k * dist O B →
    dist A' B' = k * dist A B ∧ (A ≠ B → angleCong O A B O' A' B')
```

`sas` takes two triples A, O, B and A', O', B' and a factor k. The hypotheses are:

- A and B differ from O, and A' and B' from O';
- k > 0;
- ∠AOB ≅ ∠A'O'B';
- O'A' = k · OA and O'B' = k · OB.

The conclusions are that the third side scales too, A'B' = k · AB, and that, if A ≠ B, ∠OAB ≅ ∠O'A'B'. There is no condition that the three points are off a common line.

The last angle, at B, is not mentioned. Using the axiom with A and B exchanged gives it.

```lean
/-- Euclid's Definition 10: the angle is congruent to its supplement. -/
def Geometry.RightAngle {F : Type} [OrderedField F] (G : Geometry F) (A O B : G.Point) : Prop :=
  ∃ l o b, G.pt l o = O ∧ G.pt l b = B ∧ b ≠ o ∧ G.angleCong A O B A O (G.pt l (o + o - b))

end FromScratch
```

`G.RightAngle A O B` says: there are a line l and coordinates o and b such that

- the point at o is O and the point at b is B,
- b ≠ o, so B ≠ O,
- ∠AOB ≅ ∠AOB', where B' is at coordinate o + o − b, the reflection of b through o.

The definition does not require A ≠ O, so theorems that need it ask for it separately. The last line closes the namespace.
