# Facts about right angles

Source: [RightAngle.lean](../../FromScratch/FromScratch/AxiomaticGeometry/RightAngle.lean)

## Strategy

A right angle is defined in [Axioms.lean](Axioms.md) as an angle congruent to its supplement, obtained by reflecting the *second* arm. The [theorem](Pythagorean.md) needs two things that this definition does not say outright.

1. **A right triangle is a real triangle.** If ∠ACB is right and A ≠ C, then A is not on the line CB. Suppose it were, and let B' be the reflection of B through C. If A is on the ray from C through B, then B can stand in for A, which turns the hypothesis into ∠BCB ≅ ∠BCB'. If A is on the opposite ray, B' stands in for A, giving the same kind of statement with B and B' exchanged: ∠B'CB' ≅ ∠B'CB. Either way similar triangles give B = B', which is false.

2. **The arms can be swapped.** If ∠ACB is right, and A and B differ from C, then ∠BCA is right. This is the harder one, because the definition now asks to reflect A instead of B. The supplement theorem of [Supplement.lean](Supplement.md) does it: the angle between B and the line CA is compared with the given right angle, and then their supplements are compared.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
Facts about right angles: the two arms are not on one line, and the arms can be
swapped.

Below, the *reflection* of `pt l x` through `pt l y` is `pt l (y + y - x)`.

Builds on `Supplement.lean`.
-/
import FromScratch.AxiomaticGeometry.Supplement

namespace FromScratch

open OrderedField

namespace Geometry

variable {F : Type} [OrderedField F] (G : Geometry F)

/-! ### The arms of a right angle are not collinear -/
```

A comment, the import of the supplement theorem, namespaces, the standing geometry G, and a section heading.

### The arms are not on one line

```lean
/-- If `∠XOX` were congruent to `∠XOX'`, with `X'` the reflection of `X`, then
similar triangles would make `X` and `X'` the same point. -/
theorem not_angleCong_reflect (l : G.Line) {x o : F} (hx : x ≠ o) :
    ¬ G.angleCong (G.pt l x) (G.pt l o) (G.pt l x)
      (G.pt l x) (G.pt l o) (G.pt l (o + o - x)) := by
```

`not_angleCong_reflect`: with X at x and the vertex O at o, x ≠ o, it is not the case that ∠XOX ≅ ∠XOX', where X' is the reflection of X.

```lean
  intro h
  have X : G.pt l x ≠ G.pt l o := G.pt_ne hx
  have X' : G.pt l (o + o - x) ≠ G.pt l o := G.pt_ne (reflect_ne hx)
  have similar := (G.sas _ _ _ _ _ _ 1 X X X X' zero_lt_one h
    (by rw [CommRing.one_mul]) (by rw [CommRing.one_mul, dist_reflect])).1
  rw [CommRing.one_mul, (G.dist_eq_zero _ _).mpr rfl, G.dist_eq_zero] at similar
  exact ne_reflect hx (G.pt_inj similar)
```

- Suppose it were (`h`). `X` and `X'` record that X and X' differ from O.
- `similar` is `sas` for the triangles XOX and XOX' with factor 1. The two sides match, the second because a point and its reflection are equally far from the centre (`dist_reflect`). Its first conclusion is XX' = 1 · XX.
- XX = 0, so XX' = 0, so X = X'. Then x would be its own reflection, which `ne_reflect` rules out.

```lean
/-- In a right angle `∠ACB`, the point `A` is not on the line `CB`. -/
theorem not_on_of_rightAngle {A C B : G.Point} (right : G.RightAngle A C B)
    (hA : A ≠ C) {l : G.Line} (hC : G.On C l) (hB : G.On B l) : ¬ G.On A l := by
```

`not_on_of_rightAngle`: let ∠ACB be right and A ≠ C. If a line l passes through C and B, then A is not on l.

```lean
  intro onA
  obtain ⟨m, c, b, mC, mB, hbc, cong⟩ := right
  have CB : C ≠ B := by
    rw [← mC, ← mB]
    exact G.pt_ne (Ne.symm hbc)
  -- The line `l` through `C` and `B` is the line `m` of the right angle.
  have onm := (G.line_unique C B l m CB hC hB ⟨c, mC⟩ ⟨b, mB⟩ A).mp onA
  obtain ⟨a, mA⟩ := onm
  rw [← mA, ← mC, ← mB] at cong
  rw [← mA, ← mC] at hA
  have hac : a ≠ c := fun e => hA (by rw [e])
  have B_ne : G.pt m b ≠ G.pt m c := G.pt_ne hbc
  have B'_ne : G.pt m (c + c - b) ≠ G.pt m c := G.pt_ne (reflect_ne hbc)
```

- Suppose A is on l. Opening the right angle gives a line m with C at c and B at b, b ≠ c, and `cong`: ∠ACB ≅ ∠ACB', where B' is at c + c − b.
- C ≠ B, so by `line_unique` the lines l and m have the same points. So A is on m, at some coordinate a.
- The `rw` lines replace A, C, B by points of m. Now the whole figure is on one line.
- a ≠ c since A ≠ C. `B_ne` and `B'_ne` record that B and B' differ from C.

```lean
  cases same_or_opposite hac hbc with
  | inl same =>
    -- `A` is on the side of `B`, so `B` can stand in for it.
    have move := fun P (hP : P ≠ G.pt m c) => G.angle_ray m c b a P same hP
    exact G.not_angleCong_reflect m hbc
      (G.angle_trans _ _ _ _ _ _ _ _ _ (move _ B_ne)
        (G.angle_trans _ _ _ _ _ _ _ _ _ cong
          (G.angle_symm _ _ _ _ _ _ (move _ B'_ne))))
```

By `same_or_opposite`, a is on the same side of c as b, or as the reflection of b.

**Same side as b.** `move P` says ∠BCP ≅ ∠ACP, for any point P other than C: B and A are on one ray. Then

∠BCB ≅ ∠ACB ≅ ∠ACB' ≅ ∠BCB',

using `move` for B, the hypothesis `cong`, and `move` for B' backwards. This is what `not_angleCong_reflect` forbids.

```lean
  | inr opposite =>
    -- `A` is on the other side, so the reflection of `B` can stand in for it.
    have move := fun P (hP : P ≠ G.pt m c) =>
      G.angle_ray m c (c + c - b) a P opposite hP
    have back : c + c - (c + c - b) = b := CommRing.sub_sub_self _ _
    apply G.not_angleCong_reflect m (reflect_ne hbc)
    rw [back]
    exact G.angle_trans _ _ _ _ _ _ _ _ _ (move _ B'_ne)
      (G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_symm _ _ _ _ _ _ cong)
        (G.angle_symm _ _ _ _ _ _ (move _ B_ne)))
```

**Same side as the reflection.** Now `move P` says ∠B'CP ≅ ∠ACP. Apply `not_angleCong_reflect` to B' in place of B. Its reflection is B again (`back`), so what has to be shown is ∠B'CB' ≅ ∠B'CB:

∠B'CB' ≅ ∠ACB' ≅ ∠ACB ≅ ∠B'CB.

### Swapping the arms

```lean
/-! ### Right angles -/

/-- If `∠XYZ` is congruent to a right angle, with `X` and `Y` on the line `m`
and `Z` off it, then `∠ZYX` is congruent to its own supplement. -/
theorem angleCong_supplement_of_rightAngle (m : G.Line) {x y : F} {Z A C B : G.Point}
    (hxy : x ≠ y) (hZ : ¬ G.On Z m) (right : G.RightAngle A C B) (hA : A ≠ C)
    (h : G.angleCong (G.pt m x) (G.pt m y) Z A C B) :
    G.angleCong Z (G.pt m y) (G.pt m x) Z (G.pt m y) (G.pt m (y + y - x)) := by
```

`angleCong_supplement_of_rightAngle`. Take X and Y on a line m, at x ≠ y, a point Z off m, and a right angle ∠ACB with A ≠ C. If ∠XYZ ≅ ∠ACB, then ∠ZYX ≅ ∠ZYX', where X' is the reflection of X through Y. In words: if an angle XYZ with its first arm on a line is congruent to a right angle, then the same angle read the other way round, ∠ZYX, is itself right.

```lean
  obtain ⟨l, c, b, lC, lB, hbc, cong⟩ := right
  subst lC lB
  have ZY : Z ≠ G.pt m y := fun e => hZ ⟨y, e.symm⟩
  have B_ne : G.pt l b ≠ G.pt l c := G.pt_ne hbc
  have B'_ne : G.pt l (c + c - b) ≠ G.pt l c := G.pt_ne (reflect_ne hbc)
  have supplements := G.supplement m l (reflect_opposite hxy) (reflect_opposite hbc) hZ hA
    (G.angle_trans _ _ _ _ _ _ _ _ _ h (G.angle_swap _ _ _ hA B_ne))
```

- Opening the right angle gives the line l through C (at c) and B (at b). `subst` replaces C and B everywhere by these points.
- `ZY`, `B_ne`, `B'_ne`: three pairs of different points.
- `supplements` is the [supplement theorem](Supplement.md). On the line m, Y is between X and X'; on the line l, C is between B and B'. The input angle is ∠XYZ ≅ ∠BCA, which is the hypothesis followed by `angle_swap`. The result is ∠X'YZ ≅ ∠B'CA.

```lean
  have equal : G.angleCong (G.pt m x) (G.pt m y) Z (G.pt m (y + y - x)) (G.pt m y) Z :=
    G.angle_symm _ _ _ _ _ _
      (G.angle_trans _ _ _ _ _ _ _ _ _ supplements
        (G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_swap _ _ _ B'_ne hA)
          (G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_symm _ _ _ _ _ _ cong)
            (G.angle_symm _ _ _ _ _ _ h))))
  exact G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_swap _ _ _ ZY (G.pt_ne hxy))
    (G.angle_trans _ _ _ _ _ _ _ _ _ equal
      (G.angle_swap _ _ _ (G.pt_ne (reflect_ne hxy)) ZY))
```

`equal`: ∠XYZ ≅ ∠X'YZ. It is proved backwards and then turned round:

∠X'YZ ≅ ∠B'CA ≅ ∠ACB' ≅ ∠ACB ≅ ∠XYZ.

The third link is the definition of the right angle, ∠ACB ≅ ∠ACB'. Finally both sides are turned over with `angle_swap`, giving ∠ZYX ≅ ∠ZYX'.

```lean
/-- A right angle stays right when its arms are swapped. -/
theorem rightAngle_symm {A C B : G.Point} (right : G.RightAngle A C B)
    (hA : A ≠ C) (hB : B ≠ C) : G.RightAngle B C A := by
```

`rightAngle_symm`: if ∠ACB is right, and A and B differ from C, then ∠BCA is right.

```lean
  obtain ⟨n, c, a, nC, nA⟩ := G.line_exists C A (Ne.symm hA)
  have ca : a ≠ c := fun e => hA (by rw [← nA, ← nC, e])
  have offB : ¬ G.On B n := fun onB =>
    G.not_on_of_rightAngle right hA ⟨c, nC⟩ onB ⟨a, nA⟩
  have cong : G.angleCong (G.pt n a) (G.pt n c) B A C B := by
    rw [nA, nC]
    exact G.angle_refl _ _ _ hA hB
  have supplement := G.angleCong_supplement_of_rightAngle n ca offB right hA cong
  rw [← nC, ← nA]
  exact ⟨n, c, a, rfl, rfl, ca, supplement⟩
```

- `n` is a line through C (at c) and A (at a), with a ≠ c.
- `offB`: B is not on n. Otherwise n would pass through C and B and also contain A, contradicting `not_on_of_rightAngle`.
- `cong`: ∠ACB ≅ ∠ACB, by `angle_refl`, with the left side written in terms of n.
- The lemma above, with X = A, Y = C and Z = B, gives ∠BCA ≅ ∠BCA', where A' is the reflection of A.
- That is the definition of ∠BCA being right, witnessed by n, c and a.

```lean
end Geometry

end FromScratch
```

Closes the namespaces.
