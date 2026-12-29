# Supplements of congruent angles are congruent

Source: [Supplement.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Supplement.lean)

## Strategy

The [axioms](Axioms.md) say nothing about two angles that together make a straight line. This file proves the basic fact about them: if ∠AOB ≅ ∠A'O'B', their supplements ∠COB and ∠C'O'B' are congruent too. [RightAngle.lean](RightAngle.md) uses it.

```
              B
             /|\
            / | \
           /  |  \
          A---O---C        O is between A and C, and B is off the line
```

The primed figure is the same with A', O', B', C'.

**Equal arms first.** Suppose O'A' = OA, O'B' = OB, O'C' = OC and A'C' = AC. The proof is Hilbert's, with three pairs of triangles. Each pair is shown similar with factor 1 by `sas`, and each result feeds the next.

| Pair | Known going in | Gives |
| --- | --- | --- |
| AOB, A'O'B' | angle at O, and both its sides | A'B' = AB and the angle at A |
| CAB, C'A'B' | angle at A, and both its sides | C'B' = CB and the angle at C |
| OCB, O'C'B' | angle at C, and both its sides | the angle at O: ∠COB ≅ ∠C'O'B' |

The angle carries from the first pair to the second because ∠OAB and ∠CAB are the same angle: O and C are on the same ray from A. In the same way ∠ACB and ∠OCB are the same angle.

**Then any arms.** The lengths of the primed arms can be anything. By `angle_ray`, each primed point can be slid along its ray without changing the angles. So move A', B', C' until the lengths match, apply the case above, and move them back.

On a line, A, O and C are given by coordinates a, o and c. "O is between A and C" is written (a − o)(c − o) < 0: the two differences have opposite signs.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
Supplements of congruent angles are congruent, by Hilbert's three similar
triangles.

Builds on `Basics.lean` and `Algebra/Reflection.lean`.
-/
import FromScratch.Algebra.Reflection
import FromScratch.AxiomaticGeometry.Basics

namespace FromScratch

open OrderedField

namespace Geometry

variable {F : Type} [OrderedField F] (G : Geometry F)

/-! ### Supplements of congruent angles are congruent -/
```

A comment, two imports (the [algebra of positions on a line](../Algebra/Reflection.md) and [Basics.lean](Basics.md)), namespaces, the standing geometry G, and a section heading.

### Equal arms

```lean
/-- Hilbert's three similar triangles, for angles whose arms already have equal
lengths. `o` is between `a` and `c`, and `o'` between `a'` and `c'`. -/
theorem supplement_of_equal_arms (l l' : G.Line) {a o c a' o' c' : F} {B B' : G.Point}
    (hac : (a - o) * (c - o) < 0) (hac' : (a' - o') * (c' - o') < 0)
    (hB : ¬ G.On B l) (hB' : B' ≠ G.pt l' o')
    (dA : G.dist (G.pt l' o') (G.pt l' a') = G.dist (G.pt l o) (G.pt l a))
    (dB : G.dist (G.pt l' o') B' = G.dist (G.pt l o) B)
    (dAC : G.dist (G.pt l' a') (G.pt l' c') = G.dist (G.pt l a) (G.pt l c))
    (dC : G.dist (G.pt l' c') (G.pt l' o') = G.dist (G.pt l c) (G.pt l o))
    (h : G.angleCong (G.pt l a) (G.pt l o) B (G.pt l' a') (G.pt l' o') B') :
    G.angleCong (G.pt l c) (G.pt l o) B (G.pt l' c') (G.pt l' o') B' := by
```

`supplement_of_equal_arms`. The lines l and l' carry A, O, C (at a, o, c) and A', O', C' (at a', o', c').

- `hac`, `hac'`: O is between A and C, and O' between A' and C'.
- `hB`: B is not on l. `hB'`: B' is not O'.
- `dA`, `dB`, `dAC`, `dC`: O'A' = OA, O'B' = OB, A'C' = AC, C'O' = CO.
- `h`: ∠AOB ≅ ∠A'O'B'.

The conclusion is ∠COB ≅ ∠C'O'B'.

```lean
  -- The points on each line are distinct.
  have apart : ∀ {x y z : F}, (x - y) * (z - y) < 0 → x ≠ y ∧ z ≠ y ∧ x ≠ z := by
    intro x y z h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rw [e, CommRing.sub_self, CommRing.zero_mul] at h
      exact lt_irrefl 0 h
    · rw [e, CommRing.sub_self, CommRing.mul_zero] at h
      exact lt_irrefl 0 h
    · rw [e] at h
      exact lt_irrefl _ (lt_of_le_of_lt (mul_self_nonneg _) h)
  obtain ⟨ha, hc, ac⟩ := apart hac
  obtain ⟨ha', hc', ac'⟩ := apart hac'
  have swapped : ∀ {x y z : F}, (x - y) * (z - y) < 0 → (z - y) * (x - y) < 0 :=
    fun h => by rwa [CommRing.mul_comm]
```

- `apart`: if (x − y)(z − y) < 0 then x ≠ y, z ≠ y and x ≠ z. If x = y or z = y, the product is 0, and 0 < 0 is false. If x = z, the product is a square, which is at least 0.
- The two `obtain` lines apply this to both lines. So a ≠ o (`ha`), c ≠ o (`hc`), a ≠ c (`ac`), and the same with primes.
- `swapped`: the two factors may be exchanged.

```lean
  have BA : B ≠ G.pt l a := fun e => hB ⟨a, e.symm⟩
  have BO : B ≠ G.pt l o := fun e => hB ⟨o, e.symm⟩
  have BC : B ≠ G.pt l c := fun e => hB ⟨c, e.symm⟩
  have AC : G.pt l a ≠ G.pt l c := G.pt_ne ac
  have AO : G.pt l a ≠ G.pt l o := G.pt_ne ha
  have CO : G.pt l c ≠ G.pt l o := G.pt_ne hc
  have A'O' : G.pt l' a' ≠ G.pt l' o' := G.pt_ne ha'
  -- Distances carry over, so the primed points are distinct too.
  have distinct : ∀ {P Q P' Q' : G.Point}, P ≠ Q → G.dist P' Q' = G.dist P Q → P' ≠ Q' := by
    intro P Q P' Q' ne eq same
    rw [(G.dist_eq_zero _ _).mpr same] at eq
    exact ne ((G.dist_eq_zero _ _).mp eq.symm)
  have one : ∀ {x y : F}, x = y → x = 1 * y := fun e => by rw [CommRing.one_mul, e]
```

- `BA`, `BO`, `BC`: B differs from A, O and C, since it is not on l and they are.
- `AC`, `AO`, `CO`, `A'O'`: these points differ because their coordinates do.
- `distinct`: if P ≠ Q and P'Q' = PQ, then P' ≠ Q'. Otherwise P'Q' = 0, so PQ = 0.
- `one`: an equation x = y can be read as x = 1 · y, the form that `sas` asks for with k = 1.

```lean
  -- First triangle: `AOB`.
  have first := G.sas _ _ _ _ _ _ 1 AO BO A'O' hB' zero_lt_one h (one dA) (one dB)
  have dAB : G.dist (G.pt l' a') B' = G.dist (G.pt l a) B := by
    rw [first.1, CommRing.one_mul]
  have A'B' : B' ≠ G.pt l' a' := distinct BA (by rw [G.dist_comm, dAB, G.dist_comm])
```

**First pair.** `first` is `sas` for AOB and A'O'B' with k = 1. The six `_` are the six points, and the inputs after `1` are its hypotheses in order: the four arms are non-trivial, 0 < 1, the angles at O are congruent, and the two sides match.

- `first.1` gives A'B' = 1 · AB, so `dAB`: A'B' = AB.
- Since A ≠ B, `distinct` then gives B' ≠ A'. `dist_comm` turns the distances round to match.

```lean
  -- Second triangle: `CAB`, with the same angle at `A`.
  have angleA : G.angleCong (G.pt l c) (G.pt l a) B (G.pt l' c') (G.pt l' a') B' :=
    G.angle_trans _ _ _ _ _ _ _ _ _
      (G.angle_symm _ _ _ _ _ _
        (G.angle_ray l a o c B (same_side_of_between hac) BA))
      (G.angle_trans _ _ _ _ _ _ _ _ _ (first.2 (Ne.symm BA))
        (G.angle_ray l' a' o' c' B' (same_side_of_between hac') A'B'))
  have C'A' : G.pt l' c' ≠ G.pt l' a' :=
    distinct (Ne.symm AC) (by rw [G.dist_comm, dAC, G.dist_comm])
  have second := G.sas _ _ _ _ _ _ 1 (Ne.symm AC) BA C'A' A'B' zero_lt_one angleA
    (one dAC) (one dAB)
  have dCB : G.dist (G.pt l' c') B' = G.dist (G.pt l c) B := by
    rw [second.1, CommRing.one_mul]
  have B'C' : B' ≠ G.pt l' c' := distinct BC (by rw [G.dist_comm, dCB, G.dist_comm])
```

**Second pair.** `angleA` is ∠CAB ≅ ∠C'A'B', in three links:

∠CAB ≅ ∠OAB ≅ ∠O'A'B' ≅ ∠C'A'B'.

- The first and last links are `angle_ray` at the vertex A, or A'. `same_side_of_between` says that if O is between A and C, then O and C are on the same side of A.
- The middle link is `first.2`, the angle from the first pair.

`second` is `sas` again, now with vertex A and arms to C and B. It gives C'B' = CB (`dCB`), and `B'C'` records that B' ≠ C'. Its second half, used below, is ∠ACB ≅ ∠A'C'B'.

```lean
  -- Third triangle: `OCB`, with the same angle at `C`.
  have angleC : G.angleCong (G.pt l o) (G.pt l c) B (G.pt l' o') (G.pt l' c') B' :=
    G.angle_trans _ _ _ _ _ _ _ _ _
      (G.angle_symm _ _ _ _ _ _
        (G.angle_ray l c a o B
          (by rw [CommRing.mul_comm]; exact same_side_of_between (swapped hac)) BC))
      (G.angle_trans _ _ _ _ _ _ _ _ _ (second.2 (Ne.symm BC))
        (G.angle_ray l' c' a' o' B'
          (by rw [CommRing.mul_comm]; exact same_side_of_between (swapped hac')) B'C'))
  have O'C' : G.pt l' o' ≠ G.pt l' c' :=
    distinct (Ne.symm CO) (by rw [G.dist_comm, dC, G.dist_comm])
  exact (G.sas _ _ _ _ _ _ 1 (Ne.symm CO) BC O'C' B'C' zero_lt_one angleC
    (one dC) (one dCB)).2 (Ne.symm BO)
```

**Third pair.** `angleC` is ∠OCB ≅ ∠O'C'B', by the same pattern at the vertex C:

∠OCB ≅ ∠ACB ≅ ∠A'C'B' ≅ ∠O'C'B'.

Here O is on the same side of C as A. `swapped` turns `hac` round so that `same_side_of_between` applies from C's end, and `mul_comm` puts the factors in the order `angle_ray` expects.

The final `sas` has vertex C and arms to O and B. The second half of its conclusion is the angle at O: ∠COB ≅ ∠C'O'B'.

### Any arms

```lean
/-- Supplements of congruent angles are congruent. `∠AOB` has its supplement
`∠COB`, with `o` between `a` and `c`, and likewise for the primed angle. -/
theorem supplement (l l' : G.Line) {a o c a' o' c' : F} {B B' : G.Point}
    (hac : (a - o) * (c - o) < 0) (hac' : (a' - o') * (c' - o') < 0)
    (hB : ¬ G.On B l) (hB' : B' ≠ G.pt l' o')
    (h : G.angleCong (G.pt l a) (G.pt l o) B (G.pt l' a') (G.pt l' o') B') :
    G.angleCong (G.pt l c) (G.pt l o) B (G.pt l' c') (G.pt l' o') B' := by
```

`supplement`: the same conclusion with no hypothesis about lengths.

```lean
  have BO : B ≠ G.pt l o := fun e => hB ⟨o, e.symm⟩
  have ha : a - o ≠ 0 := fun e => by
    rw [e, CommRing.zero_mul] at hac
    exact lt_irrefl 0 hac
  have ha' : a' - o' ≠ 0 := fun e => by
    rw [e, CommRing.zero_mul] at hac'
    exact lt_irrefl 0 hac'
```

B ≠ O, since B is off the line. a − o and a' − o' are not 0, since otherwise the products in `hac` and `hac'` would be 0.

```lean
  -- Move `B'` along its ray until `O'B' = OB`.
  obtain ⟨n, s, t, nO, nB⟩ := G.line_exists _ _ (Ne.symm hB')
  have ts : t ≠ s := fun e => hB' (by rw [← nB, ← nO, e])
  obtain ⟨t', sameB, distB⟩ := G.exists_on_ray n ts (G.dist_pos (Ne.symm BO))
  have t's : t' ≠ s := fun e => by
    rw [e, CommRing.sub_self, CommRing.mul_zero] at sameB
    exact lt_irrefl 0 sameB
  have B''O' : G.pt n t' ≠ G.pt l' o' := by
    rw [← nO]
    exact G.pt_ne t's
```

**Moving B'.** `n` is a line through O' and B', at coordinates s and t. By `exists_on_ray`, there is t' on the same side of s as t with the point at t' at distance OB from O' (`sameB`, `distB`). Call that point B''. It differs from O'.

```lean
  -- Move `a'` and `c'` to the offsets `p` and `q` from `o'`, of the right lengths.
  have offsets : ∃ p q : F, 0 < (a' - o') * p ∧ p * q = (a - o) * (c - o) ∧
      abs p = abs (a - o) ∧ abs q = abs (c - o) ∧ abs (p - q) = abs (a - c) := by
    have product : (a' - o') * (a - o) ≠ 0 := fun e => ha (eq_zero_of_mul_eq_zero ha' e)
    have gap : (a - o) - (c - o) = a - c := CommRing.sub_sub_sub_cancel _ _ _
    cases pos_or_neg_pos product with
    | inl same => exact ⟨a - o, c - o, same, rfl, rfl, rfl, by rw [gap]⟩
    | inr opposite =>
      refine ⟨-(a - o), -(c - o), by rwa [CommRing.mul_neg], ?_, abs_neg _, abs_neg _, ?_⟩
      · rw [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg]
      · rw [CommRing.sub_eq_add_neg, ← CommRing.neg_add, abs_neg,
          ← CommRing.sub_eq_add_neg, gap]
  obtain ⟨p, q, sameA, pq, absp, absq, abspq⟩ := offsets
```

**Choosing offsets for A' and C'.** The new points A'' and C'' will be at o' + p and o' + q. `offsets` asks for p and q such that

- p points the same way as a' − o', so that A'' is on the ray O'A',
- p q = (a − o)(c − o), so that they are still on opposite sides,
- |p| = |a − o|, |q| = |c − o| and |p − q| = |a − c|, so that the three lengths match.

If a − o has the same sign as a' − o', take p = a − o and q = c − o. Otherwise take both with the sign changed, which leaves the product and the absolute values alone. The two bullets prove this for the product and for |p − q|.

```lean
  have a'' : o' + p - o' = p := CommRing.add_sub_cancel_left _ _
  have c'' : o' + q - o' = q := CommRing.add_sub_cancel_left _ _
  have opposite'' : (o' + p - o') * (o' + q - o') < 0 := by rwa [a'', c'', pq]
  have sameC : 0 < (c' - o') * (o' + q - o') := by
    rw [c'']
    apply pos_of_mul_pos_left sameA
    have regroup : (a' - o') * p * ((c' - o') * q) =
        ((a' - o') * (c' - o')) * (p * q) := by ac_rfl
    have negatives := mul_pos (neg_pos_of_neg hac')
      (neg_pos_of_neg (show p * q < 0 by rwa [pq]))
    rw [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg] at negatives
    rwa [regroup]
```

- `a''`, `c''`: the offset of o' + p from o' is p, and that of o' + q is q.
- `opposite''`: O' is between A'' and C''.
- `sameC`: C'' is on the same side of O' as C'. Both (a' − o') p and the product of (a' − o')(c' − o') with p q are positive, the latter as a product of two negative numbers. `pos_of_mul_pos_left` concludes that the other factor, (c' − o') q, is positive.

```lean
  have moved : G.angleCong (G.pt l' a') (G.pt l' o') B'
      (G.pt l' (o' + p)) (G.pt l' o') (G.pt n t') := by
    refine G.angle_trans _ _ _ (G.pt l' a') (G.pt l' o') (G.pt n t') _ _ _ ?_ ?_
    · have A'O' : G.pt l' a' ≠ G.pt n s := by
        rw [nO]
        exact G.pt_ne fun e => ha' (by rw [e, CommRing.sub_self])
      have ray := G.angle_ray_right n sameB A'O'
      rwa [nO, nB] at ray
    · exact G.angle_ray l' o' a' (o' + p) _ (by rwa [a'']) B''O'
```

`moved`: ∠A'O'B' ≅ ∠A''O'B'', in two links through ∠A'O'B''. The first moves B' along its ray (`angle_ray_right`, rewritten with `nO` and `nB` to name the points O' and B'). The second moves A' along its ray (`angle_ray`).

```lean
  have core := G.supplement_of_equal_arms l l' (a' := o' + p) (o' := o') (c' := o' + q)
    (B' := G.pt n t') hac opposite'' hB B''O'
    (by rw [G.ruler, G.ruler, CommRing.sub_add_cancel_left, abs_neg, absp, abs_sub_comm])
    (by rw [← nO, distB])
    (by rw [G.ruler, G.ruler, CommRing.add_sub_add_left, abspq])
    (by rw [G.ruler, G.ruler, c'', absq])
    (G.angle_trans _ _ _ _ _ _ _ _ _ h moved)
```

`core` is the equal-arms theorem for A'', O', C'' and B''. Lean is told the new coordinates and point by name. The four bracketed proofs are the four lengths. Three are computed with the ruler; the second, O'B'' = OB, is how B'' was chosen (`distB`). The last input is ∠AOB ≅ ∠A''O'B''. So ∠COB ≅ ∠C''O'B''.

```lean
  -- Then move both points back.
  refine G.angle_trans _ _ _ _ _ _ _ _ _ core
    (G.angle_trans _ _ _ (G.pt l' c') (G.pt l' o') (G.pt n t') _ _ _ ?_ ?_)
  · exact G.angle_ray l' o' (o' + q) c' _ (by rwa [CommRing.mul_comm]) B''O'
  · have C'O' : G.pt l' c' ≠ G.pt n s := by
      rw [nO]
      refine G.pt_ne fun e => ?_
      rw [e, CommRing.sub_self, CommRing.mul_zero] at hac'
      exact lt_irrefl 0 hac'
    have ray := G.angle_ray_right n (b := t') (b' := t)
      (by rwa [CommRing.mul_comm]) C'O'
    rwa [nO, nB] at ray
```

**Moving back.** ∠C''O'B'' ≅ ∠C'O'B'' ≅ ∠C'O'B': first C'' goes back to C' along its ray, then B'' to B'. Each `rwa [CommRing.mul_comm]` turns a "same side" fact round.

```lean
end Geometry

end FromScratch
```

Closes the namespaces.
