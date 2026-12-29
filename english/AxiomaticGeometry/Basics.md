# Points, distances and rays

Source: [Basics.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Basics.lean)

## Strategy

This file draws the first consequences of [the axioms](Axioms.md). Most of them come from one idea: the ruler turns a line into a copy of the field F, so a question about points of one line is a question about numbers.

- Different coordinates give different points.
- Different points are at a positive distance.
- A point and its reflection are equally far from the centre.
- On a ray there is a point at any positive distance.
- A point can be moved along its ray in the second arm of an angle too, not only in the first.

Throughout, the *reflection* of the coordinate x through o is o + o − x, and x and y are *on the same side* of o when (x − o)(y − o) > 0.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
First consequences of the axioms: points on a line, distances and rays.

Builds on `Axioms.lean`.
-/
import FromScratch.AxiomaticGeometry.Axioms

namespace FromScratch

open OrderedField

namespace Geometry

variable {F : Type} [OrderedField F] (G : Geometry F)

/-- `P` lies on the line `l`. -/
def On (P : G.Point) (l : G.Line) : Prop := ∃ s, G.pt l s = P

/-! ### Points, distances and rays -/
```

A comment, the import of the axioms, and the namespaces. `open OrderedField` lets the facts about ordered fields be named without that prefix. `namespace Geometry` means that `pt_inj` below is really `Geometry.pt_inj`, so it can be written `G.pt_inj`. The `variable` line gives every theorem a field F and a geometry G over it.

`G.On P l` defines "P lies on l": some coordinate of l gives P.

```lean
theorem pt_inj {l : G.Line} {s t : F} (h : G.pt l s = G.pt l t) : s = t := by
  have zero : G.dist (G.pt l s) (G.pt l t) = 0 := (G.dist_eq_zero _ _).mpr h
  rw [G.ruler] at zero
  exact CommRing.eq_of_sub_eq_zero (eq_zero_of_abs_eq_zero zero)

theorem pt_ne {l : G.Line} {s t : F} (h : s ≠ t) : G.pt l s ≠ G.pt l t :=
  fun e => h (G.pt_inj e)
```

`pt_inj`: if the points at coordinates s and t of a line are equal, then s = t.

- `zero`: equal points are at distance 0 (axiom `dist_eq_zero`).
- By the `ruler` axiom that distance is |s − t|, so |s − t| = 0.
- Hence s − t = 0, and s = t.

`pt_ne` is the contrapositive: different coordinates give different points.

```lean
theorem dist_pos {A B : G.Point} (h : A ≠ B) : 0 < G.dist A B :=
  (lt_iff _ _).mpr ⟨G.dist_nonneg A B, fun e => h ((G.dist_eq_zero A B).mp e.symm)⟩
```

`dist_pos`: if A ≠ B then 0 < AB. In an ordered field, 0 < d means 0 ≤ d and 0 ≠ d. The first is an axiom. For the second, 0 = AB would give A = B, contradicting `h`.

```lean
/-- A point and its reflection are equally far from the centre. -/
theorem dist_reflect (l : G.Line) (x o : F) :
    G.dist (G.pt l o) (G.pt l (o + o - x)) = G.dist (G.pt l o) (G.pt l x) := by
  rw [G.ruler, G.ruler, abs_sub_comm, CommRing.reflect_sub]
```

`dist_reflect`: the point at o is as far from the reflection of x as from x. The ruler turns both sides into absolute values, |o − (o + o − x)| and |o − x|. Swapping the order inside the first gives |(o + o − x) − o|, and `reflect_sub` says that what is inside is o − x.

```lean
/-- On the ray from `o` through `t` there is a point at any positive distance. -/
theorem exists_on_ray (l : G.Line) {o t r : F} (h : t ≠ o) (hr : 0 < r) :
    ∃ t', 0 < (t - o) * (t' - o) ∧ G.dist (G.pt l o) (G.pt l t') = r := by
  have ne : t - o ≠ 0 := fun e => h (CommRing.eq_of_sub_eq_zero e)
```

`exists_on_ray`: take coordinates t ≠ o on a line and a length r > 0. There is a coordinate t', on the same side of o as t, whose point is at distance r from the point at o. `ne` records that t − o ≠ 0.

```lean
  cases pos_or_neg_pos ne with
  | inl pos =>
    refine ⟨o + r, ?_, ?_⟩
    · rw [CommRing.add_sub_cancel_left]
      exact mul_pos pos hr
    · rw [G.ruler, CommRing.sub_add_cancel_left, abs_neg, abs_of_nonneg (le_of_lt hr)]
  | inr neg =>
    refine ⟨o + -r, ?_, ?_⟩
    · rw [CommRing.add_sub_cancel_left, CommRing.mul_neg, ← CommRing.neg_mul]
      exact mul_pos neg hr
    · rw [G.ruler, CommRing.sub_add_cancel_left, CommRing.neg_neg,
        abs_of_nonneg (le_of_lt hr)]
```

The proof takes t' = o + r or o − r, according to the sign of t − o (`pos_or_neg_pos`: it or its negative is positive). `⟨o + r, ?_, ?_⟩` offers the witness and leaves its two properties as goals.

- **t − o positive**, t' = o + r. Then t' − o = r, so the product (t − o) · r is positive. The distance is |o − (o + r)| = |−r| = |r| = r.
- **t − o negative**, t' = o − r, written `o + -r`. Then the product is (t − o)(−r) = (−(t − o)) · r, a product of two positive numbers. The distance is |−(−r)| = r.

```lean
/-- `angle_ray` for the second arm. -/
theorem angle_ray_right (l : G.Line) {o b b' : F} {A : G.Point}
    (h : 0 < (b - o) * (b' - o)) (hA : A ≠ G.pt l o) :
    G.angleCong A (G.pt l o) (G.pt l b) A (G.pt l o) (G.pt l b') := by
```

`angle_ray_right`: the second arm of an angle may also be moved along its ray. A is any point other than the vertex O, which is at o, and b and b' are on the same side of o. Writing (b) for the point of the line at coordinate b, the conclusion is ∠A O (b) ≅ ∠A O (b').

```lean
  have hb : b ≠ o := fun e => by
    rw [e, CommRing.sub_self, CommRing.zero_mul] at h
    exact lt_irrefl 0 h
  have hb' : b' ≠ o := fun e => by
    rw [e, CommRing.sub_self, CommRing.mul_zero] at h
    exact lt_irrefl 0 h
```

Neither b nor b' is o: if one were, the product (b − o)(b' − o) would be 0, and `h` would say 0 < 0.

```lean
  exact G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_swap _ _ _ hA (G.pt_ne hb))
    (G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_ray l o b b' A h hA)
      (G.angle_swap _ _ _ (G.pt_ne hb') hA))
```

The angle is turned over, moved with `angle_ray`, and turned back:

∠A O (b) ≅ ∠(b) O A ≅ ∠(b') O A ≅ ∠A O (b').

`angle_trans` chains two congruences. Its nine `_` are the points of the three angles, which Lean works out.

```lean
end Geometry

end FromScratch
```

Closes the two namespaces.
