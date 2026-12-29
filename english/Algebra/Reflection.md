# Reflections and positions on a line

Source: [Reflection.lean](../../FromScratch/FromScratch/Algebra/Reflection.lean)

## Strategy

In the [geometry from axioms](../AxiomaticGeometry/Axioms.md), the points of a line are numbered by elements of an [ordered field](OrderedField.md). Statements about positions on a line then become algebra about these coordinates. This file collects that algebra.

- **Reflection.** The reflection of x through y is y + y − x. If x ≠ y, it differs from y and from x, and it lies on the other side of y.
- **Sides.** "a and c are on opposite sides of o" is expressed by (a − o)(c − o) < 0, and "on the same side" by a positive product.
- **Meeting.** If going a fraction t from β towards α reaches the same number as going a fraction s from α towards β, then s + t = 1.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
Reflecting a number through another in an ordered field, which side of a
number others lie on, and when two ways of measuring along a segment meet. The
proofs about the geometry axioms use these on the coordinates of a line.

Builds on `OrderedField.lean`.
-/
import FromScratch.Algebra.OrderedField

namespace FromScratch

namespace OrderedField

variable {F : Type} [OrderedField F]

/-! ### Reflecting a number through another

The *reflection* of `x` through `y` is `y + y - x`. -/
```

A comment describing the file, the import of ordered fields, the two namespaces, the standing assumption that F is an ordered field, and a section heading defining reflection.

```lean
theorem reflect_ne {x y : F} (h : x ≠ y) : y + y - x ≠ y := fun e => by
  have gap := CommRing.reflect_sub x y
  rw [e, CommRing.sub_self] at gap
  exact h (CommRing.eq_of_sub_eq_zero (by rw [← CommRing.neg_sub, ← gap, CommRing.neg_zero]))
```

If x ≠ y, the reflection of x through y is not y.

- `fun e => by`: suppose y + y − x = y, and find a contradiction.
- `gap` is the identity (y + y − x) − y = y − x from [CommRing.lean](CommRing.md).
- Putting `e` into it gives y − y = y − x, that is 0 = y − x.
- Hence x − y = −(y − x) = −0 = 0, so x = y, contradicting `h`.

```lean
/-- A number other than the centre is not its own reflection. -/
theorem ne_reflect {x y : F} (h : x ≠ y) : x ≠ y + y - x := fun e => by
  have gap := CommRing.reflect_sub x y
  rw [← e] at gap
```

If x ≠ y, then x is not its own reflection. Suppose x = y + y − x. Putting this into the same identity, backwards (`← e`), gives x − y = y − x.

```lean
  -- Now `x - y = y - x = -(x - y)`, so `x - y` is zero.
  have zero : (x - y) + (x - y) = 0 := by
    have step : (x - y) + (x - y) = (x - y) + (y - x) := congrArg ((x - y) + ·) gap
    rw [step, CommRing.sub_add_sub_cancel, CommRing.sub_self]
  exact h (CommRing.eq_of_sub_eq_zero (add_self_eq_zero zero))
```

- `zero`: (x − y) + (x − y) = 0. In `step` the second x − y is replaced by y − x, and then (x − y) + (y − x) = x − x = 0.
- A number that is its own negative is 0 (`add_self_eq_zero`), so x − y = 0 and x = y. Contradiction.

```lean
/-- A coordinate and its reflection are on opposite sides of the centre. -/
theorem reflect_opposite {x o : F} (h : x ≠ o) : (x - o) * (o + o - x - o) < 0 := by
  rw [CommRing.reflect_sub, ← CommRing.neg_sub x o, CommRing.mul_neg]
  have square := mul_self_pos (a := x - o) fun e => h (CommRing.eq_of_sub_eq_zero e)
```

x and its reflection are on opposite sides of o: (x − o) · (reflection − o) < 0.

- The `rw` simplifies the second factor to o − x, writes it as −(x − o), and pulls the minus sign out: the goal is −((x − o)²) < 0.
- `square`: (x − o)² > 0, because x − o ≠ 0.

```lean
  have negated := neg_le_neg (le_of_lt square)
  rw [CommRing.neg_zero] at negated
  refine (lt_iff _ _).mpr ⟨negated, fun e => ne_of_lt square ?_⟩
  rw [← CommRing.neg_neg ((x - o) * (x - o)), e, CommRing.neg_zero]
```

- Negating the inequality gives −((x − o)²) ≤ −0 = 0.
- For the strict version it remains to exclude equality: if −((x − o)²) = 0, then (x − o)² = 0, contradicting `square`.

```lean
/-- If `o` is between `a` and `c`, then `o` and `c` are on the same side of `a`. -/
theorem same_side_of_between {a o c : F} (h : (a - o) * (c - o) < 0) :
    0 < (o - a) * (c - a) := by
  have expand : (o - a) * (c - a) =
      -((a - o) * (c - o)) + (a - o) * (a - o) := by
    rw [← CommRing.neg_sub a o, ← CommRing.sub_sub_sub_cancel c a o,
      CommRing.sub_eq_add_neg (c - o), CommRing.neg_mul, CommRing.mul_add,
      CommRing.mul_neg, CommRing.neg_add, CommRing.neg_neg]
```

If o is between a and c (that is, a − o and c − o have opposite signs), then o and c are on the same side of a.

- `expand` is the identity (o − a)(c − a) = −((a − o)(c − o)) + (a − o)².
- The `rw` proves it: it writes o − a as −(a − o) and c − a as (c − o) − (a − o), and multiplies out.

```lean
  rw [expand]
  have bigger := add_le_add_left 0 _ (mul_self_nonneg (a - o)) (-((a - o) * (c - o)))
  rw [CommRing.add_zero] at bigger
  exact lt_of_lt_of_le (neg_pos_of_neg h) bigger
```

- The first term is positive, by hypothesis.
- `bigger`: adding the square, which is ≥ 0, does not make it smaller.
- So 0 < −((a − o)(c − o)) ≤ (o − a)(c − a).

```lean
/-- A product that is not zero is positive, or becomes so when one factor is
replaced by the reflected one. -/
theorem same_or_opposite {e x o : F} (he : e ≠ o) (hx : x ≠ o) :
    0 < (x - o) * (e - o) ∨ 0 < (o + o - x - o) * (e - o) := by
```

Let e ≠ o and x ≠ o. Then either x is on the same side of o as e, or the reflection of x is.

```lean
  have xo : x - o ≠ 0 := fun h => hx (CommRing.eq_of_sub_eq_zero h)
  have eo : e - o ≠ 0 := fun h => he (CommRing.eq_of_sub_eq_zero h)
  have product : (x - o) * (e - o) ≠ 0 := fun h => eo (eq_zero_of_mul_eq_zero xo h)
  cases pos_or_neg_pos product with
  | inl h => exact Or.inl h
  | inr h =>
    refine Or.inr ?_
    rwa [CommRing.reflect_sub, ← CommRing.neg_sub x o, CommRing.neg_mul]
```

- x − o, e − o and their product are all non-zero.
- So the product or its negative is positive (`pos_or_neg_pos`). In the first case (`inl`) we are done.
- In the second, the reflected factor is o − x = −(x − o), so the new product is that negative.

```lean
/-- If going `t` of the way from `β` to `α` reaches the same number as going
`s` of the way from `α` to `β`, then `s + t = 1`. -/
theorem add_eq_one_of_meet {α β s t : F} (h : α ≠ β)
    (meet : β + t * (α - β) = α + s * (β - α)) : s + t = 1 := by
```

Let α ≠ β, and suppose β + t(α − β) = α + s(β − α). Then s + t = 1.

```lean
  have shifted : α + ((β - α) + -(t * (β - α))) = α + s * (β - α) := by
    rw [← CommRing.add_assoc, CommRing.add_sub_cancel, ← CommRing.mul_neg, CommRing.neg_sub]
    exact meet
```

`shifted` rewrites the left side of `meet` so that it starts with α: it equals α + ((β − α) − t(β − α)).

```lean
  have cancelled := CommRing.add_left_cancel shifted
  refine mul_right_cancel (c := β - α)
    (fun e => h (CommRing.eq_of_sub_eq_zero e).symm) ?_
  rw [CommRing.add_mul, CommRing.one_mul, ← cancelled, CommRing.add_assoc,
    CommRing.neg_add_cancel, CommRing.add_zero]
```

- Cancelling α gives (β − α) − t(β − α) = s(β − α).
- `mul_right_cancel`: since β − α ≠ 0, it is enough to show (s + t)(β − α) = 1 · (β − α).
- The last `rw` expands the left side and uses the previous line: s(β − α) + t(β − α) = β − α.

```lean
end OrderedField

end FromScratch
```

Closes the two namespaces.
