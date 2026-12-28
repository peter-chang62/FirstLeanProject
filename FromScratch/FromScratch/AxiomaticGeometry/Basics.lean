/-
First consequences of the axioms: points on a line, distances and rays.

Builds on `Axioms.lean`.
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

end Geometry

end FromScratch
