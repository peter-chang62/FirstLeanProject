/-
Tests for the geometry from axioms, and for its coordinate model.

Every check runs at compile time, so `lake test` fails if any of them stops
holding. The first half pins the statements. The second pins the coordinate
model, which shows that the axioms are consistent, and checks examples in it.

Builds on `FromScratch/AxiomaticGeometry/`.
-/
import FromScratch.AxiomaticGeometry.Model
import FromScratch.AxiomaticGeometry.Pythagorean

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
  pythagorean_axiomatic G A B C hA hB right

/-! ### The coordinate plane is a model -/

noncomputable example : Geometry Real := coordinatePlane

-- It is the real plane with its own distance, not something degenerate.
example : coordinatePlane.Point = Point Real := rfl
example (A B : Point Real) : coordinatePlane.dist A B = dist A B := rfl

-- A line is a base point and a direction of length one.
example : coordinatePlane.Line = Model.Line := rfl
example (base dir : Point Real) (unit : dot dir dir = 1) : Model.Line :=
  Model.Line.mk base dir unit
example (l : Model.Line) (t : Real) :
    coordinatePlane.pt l t =
      (⟨l.base.x + t * l.dir.x, l.base.y + t * l.dir.y⟩ : Point Real) :=
  rfl

-- Angles are congruent when the arms are proper and the cosines agree.
example (A O B A' O' B' : Point Real) :
    coordinatePlane.angleCong A O B A' O' B' ↔
      (A ≠ O ∧ B ≠ O ∧ A' ≠ O' ∧ B' ≠ O') ∧
        dot (A - O) (B - O) * (dist O' A' * dist O' B') =
          dot (A' - O') (B' - O') * (dist O A * dist O B) :=
  Iff.rfl

-- A right angle there is a pair of orthogonal arms.
example (A O B : Point Real) :
    coordinatePlane.RightAngle A O B ↔ A ≠ O ∧ B ≠ O ∧ dot (A - O) (B - O) = 0 :=
  coordinatePlane_rightAngle_iff A O B

/-! ### Examples in the model -/

noncomputable def origin : Point Real := ⟨0, 0⟩
noncomputable def east : Point Real := ⟨1, 0⟩
noncomputable def north : Point Real := ⟨0, 1⟩
noncomputable def northEast : Point Real := ⟨1, 1⟩

theorem east_ne_origin : east ≠ origin := fun e =>
  Real.zero_ne_one (congrArg Point.x e).symm

theorem north_ne_origin : north ≠ origin := fun e =>
  Real.zero_ne_one (congrArg Point.y e).symm

theorem northEast_ne_origin : northEast ≠ origin := fun e =>
  Real.zero_ne_one (congrArg Point.x e).symm

theorem right_east_north : coordinatePlane.RightAngle east origin north := by
  refine (coordinatePlane_rightAngle_iff _ _ _).mpr ⟨east_ne_origin, north_ne_origin, ?_⟩
  show (1 - 0) * (0 - 0) + (0 - 0) * (1 - 0) = (0 : Real)
  rw [CommRing.sub_self, CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero]

-- The angle at the origin between `(1, 0)` and `(1, 1)` is not right.
example : ¬ coordinatePlane.RightAngle east origin northEast := fun h => by
  have orthogonal := ((coordinatePlane_rightAngle_iff _ _ _).mp h).2.2
  change (1 - 0) * (1 - 0) + (0 - 0) * (1 - 0) = (0 : Real) at orthogonal
  rw [CommRing.sub_self, CommRing.sub_zero, CommRing.zero_mul, CommRing.add_zero,
    CommRing.one_mul] at orthogonal
  exact Real.zero_ne_one orthogonal.symm

-- The distance from `(0, 0)` to `(3, 4)` is 5.
example : coordinatePlane.dist (⟨Real.ofRat 0, Real.ofRat 0⟩ : Point Real)
    (⟨Real.ofRat 3, Real.ofRat 4⟩ : Point Real) = Real.ofRat 5 := by
  refine Real.sqrt_unique ?_ ?_
  · rw [← Real.ofRat_zero, Real.ofRat_le]
    decide +kernel
  · show _ = (Real.ofRat 0 - Real.ofRat 3) * (Real.ofRat 0 - Real.ofRat 3) +
      (Real.ofRat 0 - Real.ofRat 4) * (Real.ofRat 0 - Real.ofRat 4)
    rw [← Real.ofRat_sub, ← Real.ofRat_sub, ← Real.ofRat_mul, ← Real.ofRat_mul,
      ← Real.ofRat_mul, ← Real.ofRat_add]
    exact congrArg Real.ofRat (by decide +kernel)

-- The axiomatic theorem applies to the right triangle.
example : coordinatePlane.dist east north * coordinatePlane.dist east north =
    coordinatePlane.dist east origin * coordinatePlane.dist east origin +
      coordinatePlane.dist north origin * coordinatePlane.dist north origin :=
  pythagorean_axiomatic coordinatePlane east north origin east_ne_origin north_ne_origin
    right_east_north

/-! ### No `sorry`, no extra axioms -/

/-- info: 'FromScratch.pythagorean_axiomatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pythagorean_axiomatic

/-- info: 'FromScratch.coordinatePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coordinatePlane

/-- info: 'FromScratch.coordinatePlane_rightAngle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coordinatePlane_rightAngle_iff
