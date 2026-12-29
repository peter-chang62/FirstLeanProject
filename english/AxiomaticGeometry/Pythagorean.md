# The Pythagorean theorem from the axioms

Source: [Pythagorean.lean](../../FromScratch/FromScratch/AxiomaticGeometry/Pythagorean.lean)

## Strategy

**What it proves.** In every geometry satisfying [the axioms](Axioms.md): if the angle at C of the triangle ABC is right, and A and B differ from C, then

> AB · AB = AC · AC + BC · BC.

**Idea of the proof.** This is the classical proof by similar triangles. Write a = BC, b = AC, c = AB, and drop the altitude from C onto AB.

```
              C
             /|\
          b / | \ a
           /  |  \
          A---D---B
          |---c---|
```

The small triangle ADC is similar to the whole triangle ACB, with factor k = b/c. So AD = k · b = b²/c. The same from the other end gives BD = a²/c. Adding, c = b²/c + a²/c.

**What the axioms make us do.** There is no axiom that drops a perpendicular. So the foot is *constructed*: D is simply placed on AB at distance b²/c from A, and similar triangles then show that the angle at D is right. Doing the same from B gives a point E, at distance a²/c from B. Nothing says yet that D and E are the same point, so that has to be proved:

1. Both perpendiculars have the same length, CD = CE = ab/c.
2. Suppose E ≠ D. Reflect C through D to C'. Because the angle at D is right, EC' = EC.
3. Then CE + EC' = CD + CD = CC', so by the equality case of the triangle inequality E is on the line CC'.
4. But E is on the line AB, which meets the line CD only at D.

Finally, D = E says that going b²/c² of the way from A to B reaches the same place as going a²/c² of the way from B to A. So b²/c² + a²/c² = 1.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
The Pythagorean theorem from the axioms of `Axioms.lean`.

Drop the altitude from the right angle `C` onto the hypotenuse `AB`. Similar
triangles give the foot twice, at distance `b²/c` from `A` and at distance
`a²/c` from `B`. The two are the same point, so `b²/c + a²/c = c`.

Below, the *reflection* of `pt l x` through `pt l y` is `pt l (y + y - x)`.

Builds on `RightAngle.lean`.
-/
import FromScratch.AxiomaticGeometry.RightAngle

namespace FromScratch

open OrderedField

namespace Geometry

variable {F : Type} [OrderedField F] (G : Geometry F)

/-! ### The foot of the altitude -/
```

A comment summarising the proof, the import of [RightAngle.lean](RightAngle.md), namespaces, the standing geometry G, and a section heading.

### The foot of the altitude

```lean
/-- Let `∠ACB` be right, with `A` and `B` at `α` and `β` on the line `m`, and let
`k = AC / AB`. The point `D` of `AB` with `AD = k · AC` is the foot of the
altitude from `C`: similar triangles give `DC = k · CB`, and the angle `CDA` is
right. -/
theorem foot (m : G.Line) {α β : F} {C : G.Point} (hαβ : α ≠ β)
    (right : G.RightAngle (G.pt m α) C (G.pt m β))
    (hA : G.pt m α ≠ C) :
    ∃ k d : F,
      k = G.dist (G.pt m α) C * (G.dist (G.pt m α) (G.pt m β))⁻¹ ∧
      k * G.dist (G.pt m α) (G.pt m β) = G.dist (G.pt m α) C ∧
      d = α + k * k * (β - α) ∧
      G.dist (G.pt m d) C = k * G.dist C (G.pt m β) ∧
      α ≠ d ∧
      G.angleCong C (G.pt m d) (G.pt m α) C (G.pt m d) (G.pt m (d + d - α)) := by
```

`foot`. The hypotheses: A and B are the points at α and β on the line m, α ≠ β, ∠ACB is right, and A ≠ C. It concludes that there are numbers k and d such that

- k = AC / AB, written with an inverse, and k · AB = AC;
- d = α + k² (β − α), the coordinate of the foot D;
- DC = k · CB;
- D is not A (α ≠ d);
- ∠CDA ≅ ∠CDA', where A' is the reflection of A through D. That is, the angle at D is right.

```lean
  have offC : ¬ G.On C m := fun onC =>
    G.not_on_of_rightAngle right hA onC ⟨β, rfl⟩ ⟨α, rfl⟩
  have AB : G.pt m α ≠ G.pt m β := G.pt_ne hαβ
  have cpos := G.dist_pos AB
  let k := G.dist (G.pt m α) C * (G.dist (G.pt m α) (G.pt m β))⁻¹
  have kpos : 0 < k := mul_pos (G.dist_pos hA) (inv_pos cpos)
  have kc : k * G.dist (G.pt m α) (G.pt m β) = G.dist (G.pt m α) C := by
    show G.dist (G.pt m α) C * (G.dist (G.pt m α) (G.pt m β))⁻¹ *
      G.dist (G.pt m α) (G.pt m β) = _
    rw [CommRing.mul_assoc, CommRing.mul_comm (G.dist (G.pt m α) (G.pt m β))⁻¹,
      mul_inv_cancel _ (Ne.symm (ne_of_lt cpos)), CommRing.mul_comm, CommRing.one_mul]
```

- `offC`: C is not on the line m, since a right triangle is a real triangle ([`not_on_of_rightAngle`](RightAngle.md)).
- `AB`, `cpos`: A ≠ B, so AB > 0.
- `let k := ...` names AC · AB⁻¹, and `kpos` says it is positive.
- `kc`: k · AB = AC. `show` writes k out, and the `rw` regroups until AB⁻¹ and AB cancel.

```lean
  let d := α + k * k * (β - α)
  have offset : d - α = k * k * (β - α) := CommRing.add_sub_cancel_left _ _
  have kk : 0 < k * k := mul_pos kpos kpos
  have side : β - α ≠ 0 := fun e => hαβ (CommRing.eq_of_sub_eq_zero e).symm
  have same : 0 < (β - α) * (d - α) := by
    have regroup : (β - α) * (k * k * (β - α)) = k * k * ((β - α) * (β - α)) := by ac_rfl
    rw [offset, regroup]
    exact mul_pos kk (mul_self_pos side)
  have αd : α ≠ d := fun e => by
    rw [← e, CommRing.sub_self, CommRing.mul_zero] at same
    exact lt_irrefl 0 same
  have AD : G.dist (G.pt m α) (G.pt m d) = k * G.dist (G.pt m α) C := by
    rw [G.ruler, abs_sub_comm, offset, abs_mul_of_nonneg (le_of_lt kk), abs_sub_comm,
      ← G.ruler m, CommRing.mul_assoc, kc]
```

- `let d := α + k * k * (β - α)`, so d − α = k² (β − α) (`offset`).
- `same`: (β − α)(d − α) > 0, so D is on the same side of A as B. It also gives α ≠ d (`αd`).
- `AD`: by the ruler, AD = |d − α| = k² · |β − α| = k² · AB, which is k · AC.

```lean
  -- Triangle `ADC` is similar to triangle `ACB`.
  have CA : C ≠ G.pt m α := Ne.symm hA
  have angle : G.angleCong C (G.pt m α) (G.pt m β) (G.pt m d) (G.pt m α) C :=
    G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_swap _ _ _ CA (Ne.symm AB))
      (G.angle_ray m α β d C same CA)
  have similar := G.sas _ _ _ _ _ _ k CA (Ne.symm AB) (G.pt_ne (Ne.symm αd)) CA kpos
    angle AD kc.symm
  have atD : G.angleCong (G.pt m α) (G.pt m d) C (G.pt m α) C (G.pt m β) :=
    G.angle_symm _ _ _ _ _ _ (similar.2 fun e => offC ⟨β, e.symm⟩)
  exact ⟨k, d, rfl, kc, rfl, similar.1, αd,
    G.angleCong_supplement_of_rightAngle m αd offC right hA atD⟩
```

**Similar triangles.** The angle at A is shared: ∠CAB ≅ ∠DAC, because B and D are on one ray from A. The sides at it are in the ratio k: AD = k · AC and AC = k · AB. So `sas` gives:

- `similar.1`: DC = k · CB;
- `similar.2`: ∠ACB ≅ ∠ADC, using C ≠ B.

`atD` turns the second round: ∠ADC is congruent to the right angle ∠ACB. By [`angleCong_supplement_of_rightAngle`](RightAngle.md), the angle CDA is then right itself. The last lines collect all the claims. The two `rfl` are the definitions of k and d.

```lean
/-- The reflection of `s` through `t` is twice as far from `s` as `t` is. -/
theorem dist_reflect_double (l : G.Line) (s t : F) :
    G.dist (G.pt l s) (G.pt l (t + t - s)) =
      G.dist (G.pt l s) (G.pt l t) + G.dist (G.pt l s) (G.pt l t) := by
  have double : t + t - s - s = (t - s) + (t - s) := by
    simp only [CommRing.sub_eq_add_neg]
    ac_rfl
  rw [G.ruler, G.ruler, abs_sub_comm, double, abs_add_self, abs_sub_comm t]

end Geometry
```

`dist_reflect_double`: if s' is the reflection of s through t, the distance from s to s' is twice the distance from s to t. `double` is the identity (t + t − s) − s = (t − s) + (t − s), and the ruler turns it into the statement about distances. `end Geometry` closes that namespace, so the theorem below is not inside it.

### The theorem

```lean
/-! ### The theorem -/

/-- **Pythagorean theorem from the axioms.** In any geometry satisfying the axioms, if
the angle at `C` of the triangle `A B C` is right, then the square of `AB` is the
sum of the squares of `AC` and `BC`. -/
theorem pythagorean_axiomatic {F : Type} [OrderedField F] (G : Geometry F) (A B C : G.Point)
    (hA : A ≠ C) (hB : B ≠ C) (right : G.RightAngle A C B) :
    G.dist A B * G.dist A B = G.dist A C * G.dist A C + G.dist B C * G.dist B C := by
```

`pythagorean_axiomatic`: for any ordered field F, geometry G over it, and points A, B, C with A ≠ C, B ≠ C and a right angle at C, the equation holds. Squares are written as products.

```lean
  -- `A` and `B` differ, so they span a line `m`.
  have AB : A ≠ B := fun e => by
    obtain ⟨l, c, b, lC, lB⟩ := G.line_exists C B (Ne.symm hB)
    exact G.not_on_of_rightAngle right hA ⟨c, lC⟩ ⟨b, lB⟩ ⟨b, by rw [lB, e]⟩
  obtain ⟨m, α, β, mA, mB⟩ := G.line_exists A B AB
  subst mA mB
  have αβ : α ≠ β := fun e => AB (by rw [e])
```

- `AB`: A ≠ B. Otherwise A would be on a line through C and B, which `not_on_of_rightAngle` forbids.
- So there is a line m through A and B, at α and β. `subst` replaces A and B by those points throughout, and α ≠ β.

```lean
  -- Drop the altitude from `C`, once measuring from `A` and once from `B`.
  obtain ⟨k, d, kval, kc, dval, hD, αd, rightD⟩ := G.foot m αβ right hA
  obtain ⟨j, e, jval, jc, eval, hE, -, -⟩ :=
    G.foot m (Ne.symm αβ) (G.rightAngle_symm right hA hB) hB
  have offC : ¬ G.On C m := fun onC =>
    G.not_on_of_rightAngle right hA onC ⟨β, rfl⟩ ⟨α, rfl⟩
```

`foot` is used twice. From A it gives k = AC / AB and D. From B, with α and β exchanged and the right angle read as ∠BCA (`rightAngle_symm`), it gives j = BC / BA and E. The two `-` discard the parts about E that are not needed. `offC` again says that C is off m.

```lean
  -- Both altitudes have length `AC · BC / AB`.
  have heights : G.dist (G.pt m e) C = G.dist (G.pt m d) C := by
    rw [hD, hE, kval, jval, G.dist_comm C, G.dist_comm C,
      G.dist_comm (G.pt m β) (G.pt m α)]
    ac_rfl
```

`heights`: CE = CD. Replacing DC and EC by what `foot` says, and k and j by their values, both sides become the product AC · BC · AB⁻¹ in different orders. The `dist_comm` rewrites turn the distances the same way round.

### The two feet are one point

```lean
  -- So the two feet are the same point.
  have feet : G.pt m e = G.pt m d := by
    apply Classical.byContradiction
    intro differ
    have ed : e ≠ d := fun h => differ (by rw [h])
    have CD : C ≠ G.pt m d := fun h => offC ⟨d, h.symm⟩
    obtain ⟨n, s, t, nC, nD⟩ := G.line_exists _ _ CD
    have st : s ≠ t := fun h => CD (by rw [← nC, ← nD, h])
    have offE : ¬ G.On (G.pt m e) n := fun onE =>
      offC ((G.line_unique _ _ n m (Ne.symm differ) ⟨t, nD⟩ onE ⟨d, rfl⟩ ⟨e, rfl⟩ C).mp
        ⟨s, nC⟩)
```

- `byContradiction`: suppose E ≠ D (`differ`), and derive a contradiction.
- So e ≠ d, and C ≠ D because C is off m. Let n be the line through C (at s) and D (at t).
- `offE`: E is not on n. If it were, n and m would both contain the two points D and E, so by `line_unique` they would have the same points, and C would be on m.

```lean
    -- The angle at `D` is right whichever side of `D` the point `E` is on.
    have toE : G.angleCong C (G.pt m d) (G.pt m e) C (G.pt m d) (G.pt m α) := by
      cases same_or_opposite ed αd with
      | inl same =>
        exact G.angle_symm _ _ _ _ _ _ (G.angle_ray_right m same CD)
      | inr opposite =>
        exact G.angle_trans _ _ _ _ _ _ _ _ _
          (G.angle_symm _ _ _ _ _ _ (G.angle_ray_right m opposite CD))
          (G.angle_symm _ _ _ _ _ _ rightD)
```

`toE`: ∠CDE ≅ ∠CDA. The point E is on the line AB on one side of D or the other. If it is on the side of A, this is `angle_ray_right`. If it is on the side of the reflection A', then ∠CDE ≅ ∠CDA', and the right angle at D gives ∠CDA' ≅ ∠CDA.

```lean
    -- Reflect `C` through `D` to `C'`. Then `EC' = EC`.
    have supplement := G.angleCong_supplement_of_rightAngle n st offE
      (A := C) (C := G.pt m d) (B := G.pt m α)
      ⟨m, d, α, rfl, rfl, αd, rightD⟩ CD (by rw [nC, nD]; exact toE)
    rw [nC, nD] at supplement
    have ED : G.pt m e ≠ G.pt m d := differ
    have C'D : G.pt n (t + t - s) ≠ G.pt m d := by
      rw [← nD]
      exact G.pt_ne (reflect_ne st)
```

Let C' be the point at t + t − s on n, the reflection of C through D. The angle ∠CDE is congruent to the right angle ∠CDA, so by the lemma used before it is right from the side of E too: `supplement` says ∠EDC ≅ ∠EDC'. The arguments `(A := C)`, `(C := G.pt m d)` and `(B := G.pt m α)` tell Lean which right angle is meant, and the bracket `⟨m, d, α, ...⟩` is the proof that it is right. `ED` and `C'D` record that E and C' differ from D.

```lean
    have angle : G.angleCong C (G.pt m d) (G.pt m e)
        (G.pt n (t + t - s)) (G.pt m d) (G.pt m e) :=
      G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_swap _ _ _ CD ED)
        (G.angle_trans _ _ _ _ _ _ _ _ _ supplement (G.angle_swap _ _ _ ED C'D))
    have mirrored := (G.sas _ _ _ _ _ _ 1 CD ED C'D ED zero_lt_one angle
      (by rw [CommRing.one_mul, ← nD, G.dist_reflect, nC])
      (by rw [CommRing.one_mul])).1
    rw [CommRing.one_mul] at mirrored
```

- `angle`: ∠CDE ≅ ∠C'DE, by turning `supplement` over on both sides.
- `mirrored`: `sas` with factor 1 for the triangles CDE and C'DE. The sides match, DC' = DC by reflection and DE = DE. So C'E = CE.

```lean
    -- So `CC' = CE + EC'`, which puts `E` on the line `CD`.
    have CE : G.dist C (G.pt m e) = G.dist C (G.pt m d) := by
      rw [G.dist_comm, heights, G.dist_comm]
    have CC' : C ≠ G.pt n (t + t - s) := by
      rw [← nC]
      exact G.pt_ne (ne_reflect st)
    have straight : G.dist C (G.pt n (t + t - s)) =
        G.dist C (G.pt m e) + G.dist (G.pt m e) (G.pt n (t + t - s)) := by
      rw [G.dist_comm (G.pt m e) (G.pt n _), mirrored, CE, ← nC, ← nD, G.dist_reflect_double]
    obtain ⟨p, u, v, w, pC, pE, pC'⟩ := G.triangle_eq _ _ _ CC' straight
    exact offE ((G.line_unique _ _ p n CC' ⟨u, pC⟩ ⟨w, pC'⟩ ⟨s, nC⟩ ⟨_, rfl⟩ _).mp ⟨v, pE⟩)
```

- `CE`: CE = CD, by `heights`.
- `CC'`: C is not its own reflection.
- `straight`: CC' = CE + EC'. Both terms on the right equal CD, and the reflection is twice as far.
- By `triangle_eq`, a line p passes through C, E and C'. It shares C and C' with n, so they have the same points, and E is on n. That contradicts `offE`.

### The end of the proof

```lean
  -- Equal points have equal coordinates, so `k² + j² = 1`.
  have coordinates := G.pt_inj feet
  rw [dval, eval] at coordinates
  have one := add_eq_one_of_meet αβ coordinates
  rw [G.dist_comm (G.pt m β) (G.pt m α)] at jc
```

- The points D and E are equal, so their coordinates are: e = d.
- Written out, β + j² (α − β) = α + k² (β − α). By [`add_eq_one_of_meet`](../Algebra/Reflection.md), k² + j² = 1 (`one`).
- The last `rw` changes BA to AB in `jc`, which now says j · AB = BC.

```lean
  calc G.dist (G.pt m α) (G.pt m β) * G.dist (G.pt m α) (G.pt m β)
      = (k * k + j * j) *
          (G.dist (G.pt m α) (G.pt m β) * G.dist (G.pt m α) (G.pt m β)) := by
        rw [one, CommRing.one_mul]
    _ = (k * G.dist (G.pt m α) (G.pt m β)) * (k * G.dist (G.pt m α) (G.pt m β)) +
          (j * G.dist (G.pt m α) (G.pt m β)) * (j * G.dist (G.pt m α) (G.pt m β)) := by
        rw [CommRing.add_mul]
        congr 1 <;> ac_rfl
    _ = G.dist (G.pt m α) C * G.dist (G.pt m α) C +
          G.dist (G.pt m β) C * G.dist (G.pt m β) C := by
        rw [kc, jc]

end FromScratch
```

A `calc` chain, each step with its proof:

1. AB · AB = (k² + j²) · AB · AB, since the factor is 1.
2. = (k · AB)(k · AB) + (j · AB)(j · AB), by distributing. `congr 1` splits the equality of two sums into one goal for each term, and `ac_rfl` reorders the factors.
3. = AC · AC + BC · BC, since k · AB = AC (`kc`) and j · AB = BC (`jc`).

That is the Pythagorean theorem, with no coordinates for the plane (only the rulers on lines) and no square roots. The last line closes the namespace.
