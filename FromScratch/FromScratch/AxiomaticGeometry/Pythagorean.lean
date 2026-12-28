/-
The Pythagorean theorem from the axioms of `Axioms.lean`.

Drop the altitude from the right angle `C` onto the hypotenuse `AB`. Similar
triangles give the foot twice, at distance `b²/c` from `A` and at distance
`a²/c` from `B`. The two are the same point, so `b²/c + a²/c = c`.

Below, the *reflection* of `pt l x` through `pt l y` is `pt l (y + y - x)`.
-/
import FromScratch.AxiomaticGeometry.Axioms

namespace FromScratch

open OrderedField

namespace Geometry

variable {F : Type} [OrderedField F] (G : Geometry F)

/-- `P` lies on the line `l`. -/
def On (P : G.Point) (l : G.Line) : Prop := ∃ s, G.pt l s = P

/-! ### Points, distances and rays -/

theorem pt_inj {l : G.Line} {s t : F} (h : G.pt l s = G.pt l t) : s = t := by
  have zero : G.dist (G.pt l s) (G.pt l t) = 0 := (G.dist_eq_zero _ _).mpr h
  rw [G.ruler] at zero
  exact CommRing.eq_of_sub_eq_zero (eq_zero_of_abs_eq_zero zero)

theorem pt_ne {l : G.Line} {s t : F} (h : s ≠ t) : G.pt l s ≠ G.pt l t :=
  fun e => h (G.pt_inj e)

theorem dist_pos {A B : G.Point} (h : A ≠ B) : 0 < G.dist A B :=
  (lt_iff _ _).mpr ⟨G.dist_nonneg A B, fun e => h ((G.dist_eq_zero A B).mp e.symm)⟩

/-- A point and its reflection are equally far from the centre. -/
theorem dist_reflect (l : G.Line) (x o : F) :
    G.dist (G.pt l o) (G.pt l (o + o - x)) = G.dist (G.pt l o) (G.pt l x) := by
  rw [G.ruler, G.ruler, abs_sub_comm, CommRing.reflect_sub]

/-- On the ray from `o` through `t` there is a point at any positive distance. -/
theorem exists_on_ray (l : G.Line) {o t r : F} (h : t ≠ o) (hr : 0 < r) :
    ∃ t', 0 < (t - o) * (t' - o) ∧ G.dist (G.pt l o) (G.pt l t') = r := by
  have ne : t - o ≠ 0 := fun e => h (CommRing.eq_of_sub_eq_zero e)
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

/-- `angle_ray` for the second arm. -/
theorem angle_ray_right (l : G.Line) {o b b' : F} {A : G.Point}
    (h : 0 < (b - o) * (b' - o)) (hA : A ≠ G.pt l o) :
    G.angleCong A (G.pt l o) (G.pt l b) A (G.pt l o) (G.pt l b') := by
  have hb : b ≠ o := fun e => by
    rw [e, CommRing.sub_self, CommRing.zero_mul] at h
    exact lt_irrefl 0 h
  have hb' : b' ≠ o := fun e => by
    rw [e, CommRing.sub_self, CommRing.mul_zero] at h
    exact lt_irrefl 0 h
  exact G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_swap _ _ _ hA (G.pt_ne hb))
    (G.angle_trans _ _ _ _ _ _ _ _ _ (G.angle_ray l o b b' A h hA)
      (G.angle_swap _ _ _ (G.pt_ne hb') hA))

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

/-! ### Supplements of congruent angles are congruent -/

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
  -- First triangle: `AOB`.
  have first := G.sas _ _ _ _ _ _ 1 AO BO A'O' hB' zero_lt_one h (one dA) (one dB)
  have dAB : G.dist (G.pt l' a') B' = G.dist (G.pt l a) B := by
    rw [first.1, CommRing.one_mul]
  have A'B' : B' ≠ G.pt l' a' := distinct BA (by rw [G.dist_comm, dAB, G.dist_comm])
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

/-- Supplements of congruent angles are congruent. `∠AOB` has its supplement
`∠COB`, with `o` between `a` and `c`, and likewise for the primed angle. -/
theorem supplement (l l' : G.Line) {a o c a' o' c' : F} {B B' : G.Point}
    (hac : (a - o) * (c - o) < 0) (hac' : (a' - o') * (c' - o') < 0)
    (hB : ¬ G.On B l) (hB' : B' ≠ G.pt l' o')
    (h : G.angleCong (G.pt l a) (G.pt l o) B (G.pt l' a') (G.pt l' o') B') :
    G.angleCong (G.pt l c) (G.pt l o) B (G.pt l' c') (G.pt l' o') B' := by
  have BO : B ≠ G.pt l o := fun e => hB ⟨o, e.symm⟩
  have ha : a - o ≠ 0 := fun e => by
    rw [e, CommRing.zero_mul] at hac
    exact lt_irrefl 0 hac
  have ha' : a' - o' ≠ 0 := fun e => by
    rw [e, CommRing.zero_mul] at hac'
    exact lt_irrefl 0 hac'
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
  have moved : G.angleCong (G.pt l' a') (G.pt l' o') B'
      (G.pt l' (o' + p)) (G.pt l' o') (G.pt n t') := by
    refine G.angle_trans _ _ _ (G.pt l' a') (G.pt l' o') (G.pt n t') _ _ _ ?_ ?_
    · have A'O' : G.pt l' a' ≠ G.pt n s := by
        rw [nO]
        exact G.pt_ne fun e => ha' (by rw [e, CommRing.sub_self])
      have ray := G.angle_ray_right n sameB A'O'
      rwa [nO, nB] at ray
    · exact G.angle_ray l' o' a' (o' + p) _ (by rwa [a'']) B''O'
  have core := G.supplement_of_equal_arms l l' (a' := o' + p) (o' := o') (c' := o' + q)
    (B' := G.pt n t') hac opposite'' hB B''O'
    (by rw [G.ruler, G.ruler, CommRing.sub_add_cancel_left, abs_neg, absp, abs_sub_comm])
    (by rw [← nO, distB])
    (by rw [G.ruler, G.ruler, CommRing.add_sub_add_left, abspq])
    (by rw [G.ruler, G.ruler, c'', absq])
    (G.angle_trans _ _ _ _ _ _ _ _ _ h moved)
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

/-- **Pythagorean theorem, Level 3.** In any geometry satisfying the axioms, if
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
