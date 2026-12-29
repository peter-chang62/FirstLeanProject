# The model: angles and similar triangles

Source: [Angles.lean](../../../FromScratch/FromScratch/AxiomaticGeometry/Model/Angles.lean)

## Strategy

The [axioms](../Axioms.md) use only *congruence* of angles, never a measure. In [the model](../Model.md) two angles are congruent when their cosines are equal. With u = A − O and v = B − O, and primes for the second angle, that is

> (u · v) / (\|u\| \|v\|) = (u' · v') / (\|u'\| \|v'\|),

written without division as (u · v) (\|u'\| \|v'\|) = (u' · v') (\|u\| \|v\|). So no inverses and no trigonometry are needed. All four arms are required to be non-zero, since otherwise the equation would hold for meaningless reasons.

- **Equivalence, swapping.** Reflexivity, symmetry and swapping the arms are immediate. Transitivity cancels the middle product \|u'\| \|v'\|.
- **Rays.** Moving A along its ray multiplies u · v and \|u\| by the same positive number, so the cosine stays.
- **SAS.** If the angles are congruent and \|u'\| = k \|u\|, \|v'\| = k \|v\|, then u' · v' = k² (u · v). The law of cosines then gives A'B' = k · AB, and the same equations give the congruence of the angle at A.
- **Right angles.** Reflecting B through O changes the sign of u · v and keeps the lengths. So the angle is congruent to its supplement exactly when u · v = −(u · v), that is u · v = 0.

## Line by line

[Reading Lean](../../lean-primer.md) explains the syntax and tactics used here.

```lean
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
```

A comment, two imports, the namespaces and a section heading.

### Angles

```lean
/-- `∠AOB ≅ ∠A'O'B'`: all four arms have non-zero length, and the cosines
agree, compared by cross-multiplying. -/
def AngleCong (A O B A' O' B' : Point Real) : Prop :=
  (A ≠ O ∧ B ≠ O ∧ A' ≠ O' ∧ B' ≠ O') ∧
    dot (A - O) (B - O) * (dist O' A' * dist O' B') =
      dot (A' - O') (B' - O') * (dist O A * dist O B)
```

`AngleCong A O B A' O' B'`: A and B differ from O, and A' and B' from O', and the two cosines agree, cross-multiplied.

```lean
/-- The product of the lengths of two proper arms is not zero. -/
private theorem arms_ne_zero {A O B : Point Real} (hA : A ≠ O) (hB : B ≠ O) :
    dist O A * dist O B ≠ 0 :=
  (OrderedField.ne_of_lt
    (OrderedField.mul_pos (dist_pos (Ne.symm hA)) (dist_pos (Ne.symm hB)))).symm
```

`arms_ne_zero`: the product OA · OB is not 0, when A and B differ from O. It is positive, as a product of two positive distances.

```lean
theorem angle_refl (A O B : Point Real) (hA : A ≠ O) (hB : B ≠ O) :
    AngleCong A O B A O B :=
  ⟨⟨hA, hB, hA, hB⟩, rfl⟩

theorem angle_symm (A O B A' O' B' : Point Real) (h : AngleCong A O B A' O' B') :
    AngleCong A' O' B' A O B :=
  ⟨⟨h.1.2.2.1, h.1.2.2.2, h.1.1, h.1.2.1⟩, h.2.symm⟩
```

`angle_refl` and `angle_symm`, the axioms. For reflexivity the two sides of the equation are the same. For symmetry the four "differs from the vertex" facts are reordered (`h.1.2.2.1` and so on pick them out) and the equation is turned round.

```lean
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
```

`angle_trans`. Write c, c', c'' for the three dot products and n1, n2, n3 for the three products of lengths. Given c · n2 = c' · n1 and c' · n3 = c'' · n2, we want c · n3 = c'' · n1.

`mul_right_cancel` says it is enough to prove this after multiplying both sides by n2, which is not 0. The `generalize` lines give the products their short names, and `grind` does the algebra.

```lean
theorem angle_swap (A O B : Point Real) (hA : A ≠ O) (hB : B ≠ O) :
    AngleCong A O B B O A := by
  refine ⟨⟨hA, hB, hB, hA⟩, ?_⟩
  simp only [dot]
  grind
```

`angle_swap`: ∠AOB ≅ ∠BOA. Both the dot product and the product of the lengths are unchanged when A and B are exchanged.

```lean
theorem angle_ray (l : Line) (o a a' : Real) (B : Point Real)
    (side : 0 < (a - o) * (a' - o)) (hB : B ≠ pt l o) :
    AngleCong (pt l a) (pt l o) B (pt l a') (pt l o) B := by
  have ha : a ≠ o := fun e => by
    rw [e, CommRing.sub_self, CommRing.zero_mul] at side
    exact OrderedField.lt_irrefl 0 side
  have ha' : a' ≠ o := fun e => by
    rw [e, CommRing.sub_self, CommRing.mul_zero] at side
    exact OrderedField.lt_irrefl 0 side
```

`angle_ray`, the axiom: if a and a' are on the same side of o on a line, and B is not the point at o, the point at a can be replaced by the point at a' in the first arm. First, a ≠ o and a' ≠ o.

```lean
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
```

- The four arms are non-zero.
- `along`: the dot product of the arm to the point at s with the other arm is (s − o) times a number that does not depend on s.
- `length`: the arm's length is \|s − o\|.
- `trade`: for numbers with a positive product, x \|y\| = y \|x\|. Here (a − o) \|a' − o\| = (a' − o) \|a − o\|, which is exactly what the cross-multiplied equation needs.

### Similar triangles

```lean
/-! ### Similar triangles -/

theorem sas (A O B A' O' B' : Point Real) (k : Real) (hA : A ≠ O) (hB : B ≠ O)
    (hA' : A' ≠ O') (_hB' : B' ≠ O') (hk : 0 < k) (angle : AngleCong A O B A' O' B')
    (sideA : dist O' A' = k * dist O A) (sideB : dist O' B' = k * dist O B) :
    dist A' B' = k * dist A B ∧ (A ≠ B → AngleCong O A B O' A' B') := by
```

`sas`, the axiom, with its hypotheses and two conclusions as in [Axioms.lean](../Axioms.md). `_hB'` starts with an underscore because the proof does not use it: B' ≠ O' is already part of `angle`.

```lean
  -- Congruent angles with sides scaled by `k` have dot products scaled by `k²`.
  have dots : dot (A' - O') (B' - O') = k * k * dot (A - O) (B - O) := by
    refine OrderedField.mul_right_cancel (arms_ne_zero hA hB) ?_
    have cosines := angle.2
    rw [sideA, sideB] at cosines
    generalize dist O A = p at cosines ⊢
    generalize dist O B = q at cosines ⊢
    grind
```

`dots`: u' · v' = k² (u · v). In the equation of cosines, replace \|u'\| by k p and \|v'\| by k q, where p = \|u\| and q = \|v\|. It says (u · v) k² p q = (u' · v') p q, and p q ≠ 0 can be cancelled.

```lean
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
```

`third`: A'B' = k · AB. By `sqrt_unique` it is enough that k · AB ≥ 0 and that its square is the squared distance from A' to B'.

- `before` is the law of cosines for the triangle AOB, and `after` for A'O'B'.
- In `after`, the sides are k p and k q and the dot product is k² (u · v). So its right side and dot product term are k² times those of `before`, and hence A'B'² = k² AB².

```lean
  refine ⟨third, fun hAB => ?_⟩
  have hAB' : A' ≠ B' := fun e => by
    have length := OrderedField.mul_pos hk (dist_pos hAB)
    rw [← third, (dist_eq_zero _ _).mpr e] at length
    exact OrderedField.lt_irrefl 0 length
```

The first conclusion is `third`. For the second, suppose A ≠ B. Then A' ≠ B', since A'B' = k · AB > 0.

```lean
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
```

The second conclusion is ∠OAB ≅ ∠O'A'B', the angle at A.

- The four arms at A and A' are non-zero.
- `corner`: for any three points, (Y − X) · (Z − X) = XY² − (X − Y) · (Z − Y). It expresses the dot product at X through the one at Y.
- After rewriting with `corner`, `dots` and the two primed lengths O'A' = k · OA and A'B' = k · AB, both sides are expressions in p = OA, r = AB, k and u · v, and `grind` checks that they are equal.

### Right angles

```lean
/-! ### Right angles -/

/-- The dot product of an arm with an arm along a line, from a point on it. -/
private theorem dot_arm (l : Line) (A : Point Real) (s o : Real) :
    dot (A - pt l o) (pt l s - pt l o) = (s - o) * dot (A - pt l o) l.dir := by
  simp only [dot, sub_x, sub_y, pt]
  grind
```

`dot_arm`: the dot product of any arm with an arm running along a line, from the point at o to the point at s, is (s − o) times the dot product with the line's direction.

```lean
/-- An angle is congruent to its supplement, as in `Geometry.RightAngle`, just
when its arms are orthogonal. -/
theorem rightAngle_iff (A O B : Point Real) :
    (∃ l o b, pt l o = O ∧ pt l b = B ∧ b ≠ o ∧ AngleCong A O B A O (pt l (o + o - b))) ↔
      A ≠ O ∧ B ≠ O ∧ dot (A - O) (B - O) = 0 := by
```

`rightAngle_iff`: the definition of a right angle in [Axioms.lean](../Axioms.md), spelled out for the model, holds exactly when A ≠ O, B ≠ O and (A − O) · (B − O) = 0.

```lean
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
```

**If the angle is congruent to its supplement, the arms are orthogonal.** `rintro` takes the hypothesis apart: a line l with O at o and B at b, and the congruence with the reflected point B'. Let c = (A − O) · (B − O) and n = OA · OB.

- `opposite`: (A − O) · (B' − O) = −c.
- `equal`: OB' = OB.
- So the equation of cosines says c · n = −c · n. Hence n (c + c) = 0, then c + c = 0 as n ≠ 0, then c = 0.

```lean
  · rintro ⟨hA, hB, orthogonal⟩
    have hOB : O ≠ B := Ne.symm hB
    have atO := lineThrough_zero O B hOB
    have atB := lineThrough_dist O B hOB
    have apart : dist O B ≠ 0 := dist_ne_zero hOB
    refine ⟨lineThrough O B hOB, 0, dist O B, atO, atB, apart, ?_⟩
    have reflected : pt (lineThrough O B hOB) (0 + 0 - dist O B) ≠ O := by
      have ne := pt_ne (lineThrough O B hOB) (OrderedField.reflect_ne apart)
      rwa [atO] at ne
```

**If the arms are orthogonal, the angle is congruent to its supplement.** The line to use is the one from O to B, with O at 0 and B at OB. `reflected` says that the reflected point, at 0 + 0 − OB, is not O.

```lean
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
```

It remains to check the equation of cosines, and both its dot products are 0.

- `along`: (A − O) · (point at s − O) = s · ((A − O) · direction).
- At s = OB the point is B, and the left side is 0 by assumption. Since OB ≠ 0, (A − O) · direction = 0 (`zero`).
- So the dot product with the reflected arm is 0 too.

```lean
end Model

end FromScratch
```

Closes the namespaces.
