/-
Axioms for plane geometry in the style of Birkhoff and SMSG: points, lines,
lengths as numbers from an ordered field, and similar triangles. There are no
coordinates. This is not Euclid's or Hilbert's original system, which has no
numbers.

A theorem from contradictory axioms proves nothing, so `Model.lean` builds
these on the real coordinate plane.

Builds on `Algebra/` only.
-/
import FromScratch.Algebra.AbsoluteValue

namespace FromScratch

/-- A plane geometry whose lengths are numbers in `F`. -/
structure Geometry (F : Type) [OrderedField F] where
  Point : Type
  Line : Type
  dist : Point → Point → F
  /-- The ruler on a line: the point at each coordinate. -/
  pt : Line → F → Point
  /-- `angleCong A O B A' O' B'` says `∠AOB ≅ ∠A'O'B'`. -/
  angleCong : Point → Point → Point → Point → Point → Point → Prop
  -- distance
  dist_nonneg : ∀ A B, 0 ≤ dist A B
  dist_comm : ∀ A B, dist A B = dist B A
  dist_eq_zero : ∀ A B, dist A B = 0 ↔ A = B
  -- lines and ruler
  line_exists : ∀ A B, A ≠ B → ∃ l s t, pt l s = A ∧ pt l t = B
  line_unique : ∀ A B l m, A ≠ B → (∃ s, pt l s = A) → (∃ s, pt l s = B) →
    (∃ s, pt m s = A) → (∃ s, pt m s = B) → ∀ P, (∃ s, pt l s = P) ↔ (∃ s, pt m s = P)
  ruler : ∀ l s t, dist (pt l s) (pt l t) = abs (s - t)
  triangle : ∀ A B C, dist A C ≤ dist A B + dist B C
  triangle_eq : ∀ A B C, A ≠ C → dist A C = dist A B + dist B C →
    ∃ l a b c, pt l a = A ∧ pt l b = B ∧ pt l c = C
  -- angles
  angle_refl : ∀ A O B, A ≠ O → B ≠ O → angleCong A O B A O B
  angle_symm : ∀ A O B A' O' B', angleCong A O B A' O' B' → angleCong A' O' B' A O B
  angle_trans : ∀ A O B A' O' B' A'' O'' B'', angleCong A O B A' O' B' →
    angleCong A' O' B' A'' O'' B'' → angleCong A O B A'' O'' B''
  angle_swap : ∀ A O B, A ≠ O → B ≠ O → angleCong A O B B O A
  angle_ray : ∀ l o a a' B, 0 < (a - o) * (a' - o) → B ≠ pt l o →
    angleCong (pt l a) (pt l o) B (pt l a') (pt l o) B
  -- similar triangles
  sas : ∀ A O B A' O' B' k, A ≠ O → B ≠ O → A' ≠ O' → B' ≠ O' → 0 < k →
    angleCong A O B A' O' B' → dist O' A' = k * dist O A → dist O' B' = k * dist O B →
    dist A' B' = k * dist A B ∧ (A ≠ B → angleCong O A B O' A' B')

/-- Euclid's Definition 10: the angle is congruent to its supplement. -/
def Geometry.RightAngle {F : Type} [OrderedField F] (G : Geometry F) (A O B : G.Point) : Prop :=
  ∃ l o b, G.pt l o = O ∧ G.pt l b = B ∧ b ≠ o ∧ G.angleCong A O B A O (G.pt l (o + o - b))

end FromScratch
