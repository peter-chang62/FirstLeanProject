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

/-- The reflection of `s` through `t` is twice as far from `s` as `t` is. -/
theorem dist_reflect_double (l : G.Line) (s t : F) :
    G.dist (G.pt l s) (G.pt l (t + t - s)) =
      G.dist (G.pt l s) (G.pt l t) + G.dist (G.pt l s) (G.pt l t) := by
  have double : t + t - s - s = (t - s) + (t - s) := by
    simp only [CommRing.sub_eq_add_neg]
    ac_rfl
  rw [G.ruler, G.ruler, abs_sub_comm, double, abs_add_self, abs_sub_comm t]

end Geometry

/-! ### The theorem -/

/-- **Pythagorean theorem from the axioms.** In any geometry satisfying the axioms, if
the angle at `C` of the triangle `A B C` is right, then the square of `AB` is the
sum of the squares of `AC` and `BC`. -/
theorem pythagorean_axiomatic {F : Type} [OrderedField F] (G : Geometry F) (A B C : G.Point)
    (hA : A ≠ C) (hB : B ≠ C) (right : G.RightAngle A C B) :
    G.dist A B * G.dist A B = G.dist A C * G.dist A C + G.dist B C * G.dist B C := by
  -- `A` and `B` differ, so they span a line `m`.
  have AB : A ≠ B := fun e => by
    obtain ⟨l, c, b, lC, lB⟩ := G.line_exists C B (Ne.symm hB)
    exact G.not_on_of_rightAngle right hA ⟨c, lC⟩ ⟨b, lB⟩ ⟨b, by rw [lB, e]⟩
  obtain ⟨m, α, β, mA, mB⟩ := G.line_exists A B AB
  subst mA mB
  have αβ : α ≠ β := fun e => AB (by rw [e])
  -- Drop the altitude from `C`, once measuring from `A` and once from `B`.
  obtain ⟨k, d, kval, kc, dval, hD, αd, rightD⟩ := G.foot m αβ right hA
  obtain ⟨j, e, jval, jc, eval, hE, -, -⟩ :=
    G.foot m (Ne.symm αβ) (G.rightAngle_symm right hA hB) hB
  have offC : ¬ G.On C m := fun onC =>
    G.not_on_of_rightAngle right hA onC ⟨β, rfl⟩ ⟨α, rfl⟩
  -- Both altitudes have length `AC · BC / AB`.
  have heights : G.dist (G.pt m e) C = G.dist (G.pt m d) C := by
    rw [hD, hE, kval, jval, G.dist_comm C, G.dist_comm C,
      G.dist_comm (G.pt m β) (G.pt m α)]
    ac_rfl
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
    -- The angle at `D` is right whichever side of `D` the point `E` is on.
    have toE : G.angleCong C (G.pt m d) (G.pt m e) C (G.pt m d) (G.pt m α) := by
      cases same_or_opposite ed αd with
      | inl same =>
        exact G.angle_symm _ _ _ _ _ _ (G.angle_ray_right m same CD)
      | inr opposite =>
        exact G.angle_trans _ _ _ _ _ _ _ _ _
          (G.angle_symm _ _ _ _ _ _ (G.angle_ray_right m opposite CD))
          (G.angle_symm _ _ _ _ _ _ rightD)
    -- Reflect `C` through `D` to `C'`. Then `EC' = EC`.
    have supplement := G.angleCong_supplement_of_rightAngle n st offE
      (A := C) (C := G.pt m d) (B := G.pt m α)
      ⟨m, d, α, rfl, rfl, αd, rightD⟩ CD (by rw [nC, nD]; exact toE)
    rw [nC, nD] at supplement
    have ED : G.pt m e ≠ G.pt m d := differ
    have C'D : G.pt n (t + t - s) ≠ G.pt m d := by
      rw [← nD]
      exact G.pt_ne (reflect_ne st)
    have angle : G.angleCong C (G.pt m d) (G.pt m e)
        (G.pt n (t + t - s)) (G.pt m d) (G.pt m e) :=
      G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_swap _ _ _ CD ED)
        (G.angle_trans _ _ _ _ _ _ _ _ _ supplement (G.angle_swap _ _ _ ED C'D))
    have mirrored := (G.sas _ _ _ _ _ _ 1 CD ED C'D ED zero_lt_one angle
      (by rw [CommRing.one_mul, ← nD, G.dist_reflect, nC])
      (by rw [CommRing.one_mul])).1
    rw [CommRing.one_mul] at mirrored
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
  -- Equal points have equal coordinates, so `k² + j² = 1`.
  have coordinates := G.pt_inj feet
  rw [dval, eval] at coordinates
  have one := add_eq_one_of_meet αβ coordinates
  rw [G.dist_comm (G.pt m β) (G.pt m α)] at jc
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
