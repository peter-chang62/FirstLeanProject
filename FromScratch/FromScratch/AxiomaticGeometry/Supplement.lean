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

end Geometry

end FromScratch
