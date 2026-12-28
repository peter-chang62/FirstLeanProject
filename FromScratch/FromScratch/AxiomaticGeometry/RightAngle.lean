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

/-- If `∠XOX` were congruent to `∠XOX'`, with `X'` the reflection of `X`, then
similar triangles would make `X` and `X'` the same point. -/
theorem not_angleCong_reflect (l : G.Line) {x o : F} (hx : x ≠ o) :
    ¬ G.angleCong (G.pt l x) (G.pt l o) (G.pt l x)
      (G.pt l x) (G.pt l o) (G.pt l (o + o - x)) := by
  intro h
  have X : G.pt l x ≠ G.pt l o := G.pt_ne hx
  have X' : G.pt l (o + o - x) ≠ G.pt l o := G.pt_ne (reflect_ne hx)
  have similar := (G.sas _ _ _ _ _ _ 1 X X X X' zero_lt_one h
    (by rw [CommRing.one_mul]) (by rw [CommRing.one_mul, dist_reflect])).1
  rw [CommRing.one_mul, (G.dist_eq_zero _ _).mpr rfl, G.dist_eq_zero] at similar
  exact ne_reflect hx (G.pt_inj similar)

/-- In a right angle `∠ACB`, the point `A` is not on the line `CB`. -/
theorem not_on_of_rightAngle {A C B : G.Point} (right : G.RightAngle A C B)
    (hA : A ≠ C) {l : G.Line} (hC : G.On C l) (hB : G.On B l) : ¬ G.On A l := by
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
  cases same_or_opposite hac hbc with
  | inl same =>
    -- `A` is on the side of `B`, so `B` can stand in for it.
    have move := fun P (hP : P ≠ G.pt m c) => G.angle_ray m c b a P same hP
    exact G.not_angleCong_reflect m hbc
      (G.angle_trans _ _ _ _ _ _ _ _ _ (move _ B_ne)
        (G.angle_trans _ _ _ _ _ _ _ _ _ cong
          (G.angle_symm _ _ _ _ _ _ (move _ B'_ne))))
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

/-! ### Right angles -/

/-- If `∠XYZ` is congruent to a right angle, with `X` and `Y` on the line `m`
and `Z` off it, then `∠ZYX` is congruent to its own supplement. -/
theorem angleCong_supplement_of_rightAngle (m : G.Line) {x y : F} {Z A C B : G.Point}
    (hxy : x ≠ y) (hZ : ¬ G.On Z m) (right : G.RightAngle A C B) (hA : A ≠ C)
    (h : G.angleCong (G.pt m x) (G.pt m y) Z A C B) :
    G.angleCong Z (G.pt m y) (G.pt m x) Z (G.pt m y) (G.pt m (y + y - x)) := by
  obtain ⟨l, c, b, lC, lB, hbc, cong⟩ := right
  subst lC lB
  have ZY : Z ≠ G.pt m y := fun e => hZ ⟨y, e.symm⟩
  have B_ne : G.pt l b ≠ G.pt l c := G.pt_ne hbc
  have B'_ne : G.pt l (c + c - b) ≠ G.pt l c := G.pt_ne (reflect_ne hbc)
  have supplements := G.supplement m l (reflect_opposite hxy) (reflect_opposite hbc) hZ hA
    (G.angle_trans _ _ _ _ _ _ _ _ _ h (G.angle_swap _ _ _ hA B_ne))
  have equal : G.angleCong (G.pt m x) (G.pt m y) Z (G.pt m (y + y - x)) (G.pt m y) Z :=
    G.angle_symm _ _ _ _ _ _
      (G.angle_trans _ _ _ _ _ _ _ _ _ supplements
        (G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_swap _ _ _ B'_ne hA)
          (G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_symm _ _ _ _ _ _ cong)
            (G.angle_symm _ _ _ _ _ _ h))))
  exact G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_swap _ _ _ ZY (G.pt_ne hxy))
    (G.angle_trans _ _ _ _ _ _ _ _ _ equal
      (G.angle_swap _ _ _ (G.pt_ne (reflect_ne hxy)) ZY))

/-- A right angle stays right when its arms are swapped. -/
theorem rightAngle_symm {A C B : G.Point} (right : G.RightAngle A C B)
    (hA : A ≠ C) (hB : B ≠ C) : G.RightAngle B C A := by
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

end Geometry

end FromScratch
