# The Pythagorean theorem for squared distances

Source: [PythagoreanSq.lean](../../FromScratch/FromScratch/CoordinateGeometry/PythagoreanSq.lean)

## Strategy

**What it proves.** Take three points A, B, C in the coordinate plane with a right angle at C. Then

> (squared distance from A to B) = (squared distance from A to C) + (squared distance from B to C).

The coordinates can come from any commutative ring: the integers, the rationals, or the real numbers built elsewhere in this project. Using *squared* distances means that no square roots are needed. Actual lengths come later, in `PythagoreanDist.lean`.

**What it builds on.**

- [Point.lean](../../FromScratch/FromScratch/CoordinateGeometry/Point.lean) defines a point as a pair (x, y). The same pair also serves as a vector, and `A - B` is the vector from B to A. It defines the dot product `dot u v` = u.x·v.x + u.y·v.y, and the squared distance `distSq A B` = `dot (A - B) (A - B)`.
- [CommRing.lean](../../FromScratch/FromScratch/Algebra/CommRing.lean) defines commutative rings and proves the algebra facts used here.

"Right angle at C" means that the two legs are orthogonal: `dot (A - C) (B - C) = 0`.

**Idea of the proof.** Call the legs u = A − C and v = B − C. The hypotenuse A − B equals u − v. For any two vectors,

> |u − v|² + 2 (u · v) = |u|² + |v|².

Here u · v = 0, so the middle term vanishes and the theorem is what remains. The identity is checked one coordinate at a time, using the school identity (a − b)² + 2ab = a² + b².

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

### Header

```lean
/-
The Pythagorean theorem for squared distances, over any commutative ring.

Builds on `Point.lean`.
-/
import FromScratch.CoordinateGeometry.Point

namespace FromScratch
```

- The first lines, between `/-` and `-/`, are a comment describing the file.
- `import` loads another file, here `Point.lean`, so that its definitions can be used. It also brings in everything that file imports, including `CommRing.lean`.
- `namespace FromScratch` gives everything declared below a common prefix, so the full name of the theorem is `FromScratch.pythagorean_sq`.

### The statement

```lean
/-- **Pythagorean theorem for squared distances.** If the legs `C → A` and `C → B` of the
triangle `A B C` are orthogonal, then the squared length of `AB` is the sum of
the squared lengths of `AC` and `BC`. -/
theorem pythagorean_sq {R : Type} [CommRing R] (A B C : Point R)
    (right : dot (A - C) (B - C) = 0) :
    distSq A B = distSq A C + distSq B C := by
```

- The part between `/--` and `-/` documents the theorem in words.
- `theorem pythagorean_sq` starts a theorem with that name.
- `{R : Type} [CommRing R]`: let R be a commutative ring. Neither is written by whoever uses the theorem; Lean works them out from the points.
- `(A B C : Point R)`: three points with coordinates in R.
- `(right : dot (A - C) (B - C) = 0)` is the hypothesis. It is given the name `right`, and says that the legs are orthogonal.
- After the last `:` comes the conclusion, and `:= by` starts its proof.

### The hypotenuse in terms of the legs

```lean
  -- Call the legs `u = A - C` and `v = B - C`.
  -- Each coordinate of the hypotenuse is a difference of the legs.
  have legs_x : A.x - B.x = (A.x - C.x) - (B.x - C.x) :=
    (CommRing.sub_sub_sub_cancel A.x B.x C.x).symm
  have legs_y : A.y - B.y = (A.y - C.y) - (B.y - C.y) :=
    (CommRing.sub_sub_sub_cancel A.y B.y C.y).symm
```

- The lines starting with `--` are comments.
- `have legs_x : ... := ...` proves a small fact on the way and remembers it under the name `legs_x`. Before the `:=` is the statement, after it the proof.
- `A.x` is the x coordinate of A. So `legs_x` says A.x − B.x = (A.x − C.x) − (B.x − C.x): subtracting C from both ends does not change a difference.
- `CommRing.sub_sub_sub_cancel a b c` is an already proved fact: (a − c) − (b − c) = a − b. Its sides are the other way round from what is wanted, and `.symm` swaps them.
- `legs_y` is the same for the y coordinate.

### The main identity

```lean
  -- `|u - v|² + 2 (u · v) = |u|² + |v|²`, one coordinate at a time.
  have expand : distSq A B + (dot (A - C) (B - C) + dot (A - C) (B - C)) =
      distSq A C + distSq B C := by
```

- This announces a second intermediate fact, `expand`: the identity |u − v|² + 2(u · v) = |u|² + |v|². The "2 (u · v)" is written as `dot ... + dot ...`, because these rings have no built-in symbol for the number 2.
- The `by` at the end starts the proof of `expand`. The indented lines below belong to it, and for them the goal is this identity.

```lean
    show (A.x - B.x) * (A.x - B.x) + (A.y - B.y) * (A.y - B.y) +
          (((A.x - C.x) * (B.x - C.x) + (A.y - C.y) * (B.y - C.y)) +
            ((A.x - C.x) * (B.x - C.x) + (A.y - C.y) * (B.y - C.y))) =
        ((A.x - C.x) * (A.x - C.x) + (A.y - C.y) * (A.y - C.y)) +
          ((B.x - C.x) * (B.x - C.x) + (B.y - C.y) * (B.y - C.y))
```

- `show` rewrites the goal in another form that means the same thing by definition. Here it replaces `distSq` and `dot` with their formulas, so that the coordinates are visible. Nothing is being proved yet.

```lean
    rw [legs_x, legs_y]
```

- `rw` (rewrite) takes an equation and replaces its left side with its right side in the goal. So A.x − B.x becomes (A.x − C.x) − (B.x − C.x), and likewise for y. The goal now mentions only the legs.

Write u = (a, c) and v = (b, d). The goal is now

> (a − b)² + (c − d)² + ((ab + cd) + (ab + cd)) = (a² + c²) + (b² + d²).

```lean
    -- Group the terms by coordinate, apply the identity, and regroup.
    have by_coordinate : ∀ p q r s t w : R,
        p + q + ((r + s) + (t + w)) = (p + (r + t)) + (q + (s + w)) := by
      intros; ac_rfl
```

- `by_coordinate` is a pure reshuffling rule: for all (`∀`) six numbers, the two ways of adding them up agree.
- `intros` says "take any p, q, r, s, t, w". The `;` separates two tactics on one line.
- `ac_rfl` proves an equation whose two sides differ only in the order and bracketing of the terms. ("ac" stands for associativity and commutativity.)

```lean
    rw [by_coordinate, CommRing.sub_mul_self_add, CommRing.sub_mul_self_add]
    ac_rfl
```

Three rewrites in a row:

1. `by_coordinate` groups the left side into an x part and a y part: ((a − b)² + (ab + ab)) + ((c − d)² + (cd + cd)).
2. `CommRing.sub_mul_self_add` is the fact (a − b)² + (ab + ab) = a² + b². The first use turns the x part into a² + b².
3. The second use turns the y part into c² + d².

The goal is now (a² + b²) + (c² + d²) = (a² + c²) + (b² + d²). Both sides have the same four terms in a different order, so `ac_rfl` finishes, and `expand` is proved.

### Using the right angle

```lean
  -- The legs are orthogonal, so the extra term is zero.
  rw [right, CommRing.add_zero, CommRing.add_zero] at expand
  exact expand

end FromScratch
```

- `at expand` means that the rewriting is done in the known fact `expand`, not in the goal.
- `right` is the hypothesis u · v = 0, so both copies of the dot product become 0. The fact reads `distSq A B + (0 + 0) = ...`.
- `CommRing.add_zero` is the rule x + 0 = x. The first use turns 0 + 0 into 0, and the second removes the remaining `+ 0`.
- `expand` now says exactly what the theorem claims, and `exact expand` means "this fact is the goal". The proof is complete.
- `end FromScratch` closes the namespace opened at the top.
