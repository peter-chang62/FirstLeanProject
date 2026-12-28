/-
Tests for Level 3. Every check runs at compile time,
so `lake test` fails if any of them stops holding.

There is no model of the axioms yet (roadmap S7), so nothing here is an example
of a geometry. These tests pin the statements.
-/
import FromScratch.Level3.Pythagorean

open FromScratch

/-! ### The axioms, restated -/

-- `Geometry.mk` takes exactly these fields. Adding, removing or changing one
-- stops this from compiling.
example {F : Type} [OrderedField F]
    (Point Line : Type)
    (dist : Point → Point → F)
    (pt : Line → F → Point)
    (angleCong : Point → Point → Point → Point → Point → Point → Prop)
    (dist_nonneg : ∀ A B, 0 ≤ dist A B)
    (dist_comm : ∀ A B, dist A B = dist B A)
    (dist_eq_zero : ∀ A B, dist A B = 0 ↔ A = B)
    (line_exists : ∀ A B, A ≠ B → ∃ l s t, pt l s = A ∧ pt l t = B)
    (line_unique : ∀ A B l m, A ≠ B → (∃ s, pt l s = A) → (∃ s, pt l s = B) →
      (∃ s, pt m s = A) → (∃ s, pt m s = B) → ∀ P, (∃ s, pt l s = P) ↔ (∃ s, pt m s = P))
    (ruler : ∀ l s t, dist (pt l s) (pt l t) = FromScratch.abs (s - t))
    (triangle : ∀ A B C, dist A C ≤ dist A B + dist B C)
    (triangle_eq : ∀ A B C, A ≠ C → dist A C = dist A B + dist B C →
      ∃ l a b c, pt l a = A ∧ pt l b = B ∧ pt l c = C)
    (angle_refl : ∀ A O B, A ≠ O → B ≠ O → angleCong A O B A O B)
    (angle_symm : ∀ A O B A' O' B', angleCong A O B A' O' B' → angleCong A' O' B' A O B)
    (angle_trans : ∀ A O B A' O' B' A'' O'' B'', angleCong A O B A' O' B' →
      angleCong A' O' B' A'' O'' B'' → angleCong A O B A'' O'' B'')
    (angle_swap : ∀ A O B, A ≠ O → B ≠ O → angleCong A O B B O A)
    (angle_ray : ∀ l o a a' B, 0 < (a - o) * (a' - o) → B ≠ pt l o →
      angleCong (pt l a) (pt l o) B (pt l a') (pt l o) B)
    (sas : ∀ A O B A' O' B' k, A ≠ O → B ≠ O → A' ≠ O' → B' ≠ O' → 0 < k →
      angleCong A O B A' O' B' → dist O' A' = k * dist O A → dist O' B' = k * dist O B →
      dist A' B' = k * dist A B ∧ (A ≠ B → angleCong O A B O' A' B')) :
    Geometry F :=
  Geometry.mk Point Line dist pt angleCong dist_nonneg dist_comm dist_eq_zero line_exists
    line_unique ruler triangle triangle_eq angle_refl angle_symm angle_trans angle_swap
    angle_ray sas

/-! ### A right angle is one congruent to its supplement -/

example {F : Type} [OrderedField F] (G : Geometry F) (A O B : G.Point) :
    G.RightAngle A O B ↔
      ∃ l o b, G.pt l o = O ∧ G.pt l b = B ∧ b ≠ o ∧
        G.angleCong A O B A O (G.pt l (o + o - b)) :=
  Iff.rfl

/-! ### The headline statement, restated -/

-- If the theorem is weakened, this stops compiling.
example {F : Type} [OrderedField F] (G : Geometry F) (A B C : G.Point)
    (hA : A ≠ C) (hB : B ≠ C) (right : G.RightAngle A C B) :
    G.dist A B * G.dist A B = G.dist A C * G.dist A C + G.dist B C * G.dist B C :=
  pythagorean_synthetic G A B C hA hB right

/-! ### No `sorry`, no extra axioms -/

/-- info: 'FromScratch.pythagorean_synthetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pythagorean_synthetic
