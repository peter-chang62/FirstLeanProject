/-
Tests for Level 2. Every check runs at compile time,
so `lake test` fails if any of them stops holding.

Equality of reals cannot be decided by computing, so the checks are proofs.
-/
import FromScratch.Algebra.Rat
import FromScratch.Level1.Pythagorean
import FromScratch.Real.Field

open FromScratch

/-! ### The reals are a commutative ring -/

example : CommRing Real := inferInstance

/-! ### The absolute value on `Rat` -/

example : (-3 : Rat).abs = 3 := by decide +kernel
example : (3 : Rat).abs = 3 := by decide +kernel

/-! ### Not every sequence is Cauchy -/

def alternating (n : Nat) : Rat := if n % 2 = 0 then 0 else 1

-- Alternating between `0` and `1` never settles down.
example : ¬ IsCauchy alternating := by
  intro h
  obtain ⟨N, hN⟩ := h 1 (by decide)
  have step := hN (2 * N) (2 * N + 1) (by omega) (by omega)
  have even : alternating (2 * N) = 0 := ite_eq_left (by omega)
  have odd : alternating (2 * N + 1) = 1 := ite_eq_right (by omega)
  rw [even, odd] at step
  exact absurd step (by decide +kernel)

-- A constant other than zero does not tend to zero.
example : ¬ TendsZero (fun _ => 1) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 (by decide)
  have one : (1 : Rat).abs < 1 := hN N (Nat.le_refl N)
  exact absurd one (by decide +kernel)

/-! ### Different sequences can be the same real -/

/-- `1, 1/2, 1/3, …` is never zero. -/
def reciprocal (n : Nat) : Rat := 1 / ((n : Rat) + 1)

theorem reciprocal_pos (n : Nat) : 0 < reciprocal n := by
  have : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
  unfold reciprocal
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (by grind)

theorem reciprocal_tendsZero : TendsZero reciprocal := by
  intro ε hε
  -- Any `n` past `1 / ε` will do.
  refine ⟨(1 / ε).ceil.toNat, fun n hn => ?_⟩
  have h1 : 1 / ε ≤ ((1 / ε).ceil : Rat) := Rat.le_ceil
  have h2 : (1 / ε).ceil ≤ (n : Int) := by omega
  have h3 : ((1 / ε).ceil : Rat) ≤ (n : Rat) := by exact_mod_cast h2
  have hn0 : (0 : Rat) < (n : Rat) + 1 := by
    have : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
    grind
  rw [Rat.abs_of_nonneg (Rat.le_of_lt (reciprocal_pos n))]
  apply Rat.lt_of_mul_lt_mul_right (c := (n : Rat) + 1) _ (Rat.le_of_lt hn0)
  have cancel_n : reciprocal n * ((n : Rat) + 1) = 1 := Rat.div_mul_cancel (by grind)
  have cancel_ε : 1 / ε * ε = 1 := Rat.div_mul_cancel (by grind)
  have larger : 1 / ε < (n : Rat) + 1 := by grind
  have := Rat.mul_lt_mul_of_pos_left larger hε
  grind

theorem reciprocal_isCauchy : IsCauchy reciprocal := by
  intro ε hε
  obtain ⟨N, hN⟩ := reciprocal_tendsZero (ε / 2) (by grind)
  refine ⟨N, fun m n hm hn => ?_⟩
  have h1 := hN m hm
  have h2 := hN n hn
  have h3 := Rat.abs_add_le (reciprocal m) (-reciprocal n)
  rw [Rat.abs_neg, ← Rat.sub_eq_add_neg] at h3
  grind

-- So it stands for `0`: the quotient identifies more than equal sequences.
theorem mk_reciprocal : Real.mk ⟨reciprocal, reciprocal_isCauchy⟩ = 0 := by
  refine Real.sound ?_
  have e : (fun n => reciprocal n - 0) = reciprocal := funext fun n => by grind
  show TendsZero (fun n => reciprocal n - 0)
  rw [e]
  exact reciprocal_tendsZero

example : (∀ n, reciprocal n ≠ 0) ∧
    Real.mk ⟨reciprocal, reciprocal_isCauchy⟩ = 0 :=
  ⟨fun n => Rat.ne_of_gt (reciprocal_pos n), mk_reciprocal⟩

/-! ### The embedding of the rationals is faithful -/

example : Real.ofRat (1 / 2) + Real.ofRat (1 / 2) = 1 := by
  rw [← Real.ofRat_add, ← Real.ofRat_one]
  exact congrArg Real.ofRat (by decide +kernel)

example : Real.ofRat (1 / 2) ≠ Real.ofRat (1 / 3) := fun h =>
  absurd (Real.ofRat_injective h) (by decide +kernel)

/-! ### Pythagoras over the reals -/

/-- The point of the real plane with the same coordinates. -/
def realPoint (P : Point Rat) : Point Real := ⟨Real.ofRat P.x, Real.ofRat P.y⟩

-- Squared distances and dot products of such points are those of the rationals.
theorem distSq_realPoint (A B : Point Rat) :
    distSq (realPoint A) (realPoint B) = Real.ofRat (distSq A B) :=
  Real.mk_congr fun _ => by
    -- Real subtraction adds the negative; say the same for the rationals.
    show (A.x + -B.x) * (A.x + -B.x) + (A.y + -B.y) * (A.y + -B.y) =
      (A.x - B.x) * (A.x - B.x) + (A.y - B.y) * (A.y - B.y)
    simp only [Rat.sub_eq_add_neg]

theorem dot_realPoint (A B C : Point Rat) :
    dot (realPoint A - realPoint C) (realPoint B - realPoint C) =
      Real.ofRat (dot (A - C) (B - C)) :=
  Real.mk_congr fun _ => by
    show (A.x + -C.x) * (B.x + -C.x) + (A.y + -C.y) * (B.y + -C.y) =
      (A.x - C.x) * (B.x - C.x) + (A.y - C.y) * (B.y - C.y)
    simp only [Rat.sub_eq_add_neg]

-- A 3-4-5 triangle meets the hypothesis: the angle at `(0, 0)` is right.
theorem right_345 :
    dot (realPoint ⟨3, 0⟩ - realPoint ⟨0, 0⟩)
      (realPoint ⟨0, 4⟩ - realPoint ⟨0, 0⟩) = 0 := by
  rw [dot_realPoint]
  exact congrArg Real.ofRat (by decide +kernel)

-- So the theorem splits the squared hypotenuse into the squared legs.
example : distSq (realPoint ⟨3, 0⟩) (realPoint ⟨0, 4⟩) =
    distSq (realPoint ⟨3, 0⟩) (realPoint ⟨0, 0⟩) +
      distSq (realPoint ⟨0, 4⟩) (realPoint ⟨0, 0⟩) :=
  pythagorean_sq _ _ _ right_345

-- And the squared hypotenuse is 25, which is not 0.
example : distSq (realPoint ⟨3, 0⟩) (realPoint ⟨0, 4⟩) = Real.ofRat 25 := by
  rw [distSq_realPoint]
  exact congrArg Real.ofRat (by decide +kernel)

example : Real.ofRat 25 ≠ 0 := fun h =>
  absurd (Real.ofRat_injective (q := 0) h) (by decide +kernel)

-- Without the right angle the equation is false.
example : distSq (realPoint ⟨1, 0⟩) (realPoint ⟨1, 1⟩) ≠
    distSq (realPoint ⟨1, 0⟩) (realPoint ⟨0, 0⟩) +
      distSq (realPoint ⟨1, 1⟩) (realPoint ⟨0, 0⟩) := by
  rw [distSq_realPoint, distSq_realPoint, distSq_realPoint, ← Real.ofRat_add]
  intro h
  exact absurd (Real.ofRat_injective h) (by decide +kernel)

/-! ### The reals are an ordered field -/

noncomputable example : OrderedField Real := inferInstance

-- There is one ring structure on the reals, not two.
example : (inferInstance : OrderedField Real).toCommRing = Real.instCommRing := rfl

/-! ### The order is the expected one -/

example : (0 : Real) < 1 := by
  rw [← Real.ofRat_zero, ← Real.ofRat_one, Real.ofRat_lt]
  decide +kernel

example : ¬ (1 : Real) < 0 := by
  rw [← Real.ofRat_zero, ← Real.ofRat_one, Real.ofRat_lt]
  decide +kernel

example : Real.ofRat (-1) < 0 := by
  rw [← Real.ofRat_zero, Real.ofRat_lt]
  decide +kernel

example : Real.ofRat (1 / 3) ≤ Real.ofRat (1 / 2) := by
  rw [Real.ofRat_le]
  decide +kernel

-- Every term of `1, 1/2, 1/3, …` is positive, but the real is not.
example : (∀ n, 0 < reciprocal n) ∧
    ¬ (0 : Real) < Real.mk ⟨reciprocal, reciprocal_isCauchy⟩ := by
  refine ⟨reciprocal_pos, fun h => ?_⟩
  rw [mk_reciprocal] at h
  exact ((Real.lt_iff 0 0).mp h).2 rfl

/-! ### Inverses -/

example : (Real.ofRat 2)⁻¹ = Real.ofRat (1 / 2) := by
  rw [← Real.ofRat_inv]
  exact congrArg Real.ofRat (by decide +kernel)

example : Real.ofRat 2 * (Real.ofRat 2)⁻¹ = 1 :=
  OrderedField.mul_inv_cancel _ fun h =>
    absurd (Real.ofRat_injective (q := 0) h) (by decide +kernel)

/-! ### The headline statements, restated -/

-- If any of these is weakened, this stops compiling.
example : Real.ofRat 0 = 0 := Real.ofRat_zero
example : Real.ofRat 1 = 1 := Real.ofRat_one
example (p q : Rat) : Real.ofRat (p + q) = Real.ofRat p + Real.ofRat q :=
  Real.ofRat_add p q
example (p q : Rat) : Real.ofRat (p * q) = Real.ofRat p * Real.ofRat q :=
  Real.ofRat_mul p q
example (q : Rat) : Real.ofRat (-q) = -Real.ofRat q := Real.ofRat_neg q
example (p q : Rat) : Real.ofRat (p - q) = Real.ofRat p - Real.ofRat q :=
  Real.ofRat_sub p q
example (p q : Rat) (h : Real.ofRat p = Real.ofRat q) : p = q :=
  Real.ofRat_injective h
example : (0 : Real) ≠ 1 := Real.zero_ne_one

example (p q : Rat) : Real.ofRat p < Real.ofRat q ↔ p < q := Real.ofRat_lt p q
example (p q : Rat) : Real.ofRat p ≤ Real.ofRat q ↔ p ≤ q := Real.ofRat_le p q
example : (0 : Real)⁻¹ = 0 := Real.inv_zero
example (q : Rat) : Real.ofRat q⁻¹ = (Real.ofRat q)⁻¹ := Real.ofRat_inv q
example (p q : Rat) : Real.ofRat (p / q) = Real.ofRat p / Real.ofRat q :=
  Real.ofRat_div p q
example (x : Real) (ε : Rat) (hε : 0 < ε) :
    ∃ q : Rat, abs (x - Real.ofRat q) < Real.ofRat ε :=
  Real.exists_rat_near x hε
example (x : Real) (hx : 0 < x) : ∃ ε : Rat, 0 < ε ∧ Real.ofRat ε < x :=
  Real.exists_rat_pos_lt hx

example (A B C : Point Real) (right : dot (A - C) (B - C) = 0) :
    distSq A B = distSq A C + distSq B C :=
  pythagorean_sq A B C right

/-! ### No `sorry`, no extra axioms -/

/-- info: 'FromScratch.Real.instCommRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.instCommRing

/-- info: 'FromScratch.Real.ofRat_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_zero

/-- info: 'FromScratch.Real.ofRat_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_one

/-- info: 'FromScratch.Real.ofRat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_add

/-- info: 'FromScratch.Real.ofRat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_mul

/-- info: 'FromScratch.Real.ofRat_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_neg

/-- info: 'FromScratch.Real.ofRat_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_sub

/-- info: 'FromScratch.Real.ofRat_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_injective

/-- info: 'FromScratch.Real.zero_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.zero_ne_one

/-- info: 'FromScratch.Real.instOrderedField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.instOrderedField

/-- info: 'FromScratch.Real.ofRat_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_lt

/-- info: 'FromScratch.Real.ofRat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_le

/-- info: 'FromScratch.Real.inv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.inv_zero

/-- info: 'FromScratch.Real.ofRat_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_inv

/-- info: 'FromScratch.Real.ofRat_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_div

/-- info: 'FromScratch.Real.exists_rat_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.exists_rat_near

/-- info: 'FromScratch.Real.exists_rat_pos_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.exists_rat_pos_lt
