/-
Tests for the construction of the reals: ring, order, inverses, square roots
and completeness.

Every check runs at compile time, so `lake test` fails if any of them stops
holding.

Equality of reals cannot be decided by computing, so the checks are proofs.

Builds on `FromScratch/Reals/`.
-/
import FromScratch.Algebra.Rat
import FromScratch.Reals.Completeness
import FromScratch.Reals.Sqrt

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

-- `reciprocal` is `1, 1/2, 1/3, …`, which is never zero.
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

/-! ### Square roots -/

-- `√2` squares to `2` …
example : Real.sqrt (Real.ofRat 2) * Real.sqrt (Real.ofRat 2) = Real.ofRat 2 := by
  refine Real.sqrt_mul_sqrt ?_
  rw [← Real.ofRat_zero, Real.ofRat_le]
  decide +kernel

-- No square of a natural is twice another, apart from `0`: halve and repeat.
theorem nat_sq_ne_two_mul_sq (a : Nat) : ∀ b, a * a = 2 * (b * b) → b = 0 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    have even : ∀ n m : Nat, n * n = 2 * m → ∃ k, n = 2 * k := by
      intro n m e
      have parity : (n * n) % 2 = 0 := by omega
      rw [Nat.mul_mod] at parity
      refine ⟨n / 2, ?_⟩
      cases Nat.mod_two_eq_zero_or_one n with
      | inl h0 => omega
      | inr h1 =>
        rw [h1] at parity
        exact absurd parity (by decide)
    by_cases ha : a = 0
    · subst ha
      have square : b * b = 0 := by omega
      exact (Nat.mul_eq_zero.mp square).elim id id
    · obtain ⟨k, hk⟩ := even a _ h
      have half : b * b = 2 * (k * k) := by
        have e : a * a = 2 * (2 * (k * k)) := by rw [hk]; ac_rfl
        omega
      obtain ⟨j, hj⟩ := even b _ half
      have again : k * k = 2 * (j * j) := by
        have e : b * b = 2 * (2 * (j * j)) := by rw [hj]; ac_rfl
        omega
      have zero := ih k (by omega) j again
      omega

-- So no rational squares to `2` …
theorem rat_mul_self_ne_two (q : Rat) : q * q ≠ 2 := by
  intro h
  have den_ne : (q.den : Rat) ≠ 0 := by exact_mod_cast q.den_nz
  have numerator : q * (q.den : Rat) = (q.num : Rat) := by
    have e : (q.num : Rat) / (q.den : Rat) = q := by
      rw [← Rat.intCast_natCast, ← Rat.divInt_eq_div, Rat.num_divInt_den]
    have cancel := Rat.div_mul_cancel (a := (q.num : Rat)) den_ne
    rwa [e] at cancel
  -- Clear the denominator: `num² = 2 den²`, first in `Rat`, then in `Nat`.
  have cleared : (q.num : Rat) * (q.num : Rat) =
      2 * ((q.den : Rat) * (q.den : Rat)) := by
    rw [← numerator, ← h]
    grind
  have inInt : q.num * q.num = 2 * ((q.den : Int) * (q.den : Int)) := by
    exact_mod_cast cleared
  have inNat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    have := congrArg Int.natAbs inInt
    simpa [Int.natAbs_mul] using this
  exact q.den_nz (nat_sq_ne_two_mul_sq _ _ inNat)

-- … and `√2` is not a rational.
theorem sqrt_two_irrational (q : Rat) :
    Real.sqrt (Real.ofRat 2) ≠ Real.ofRat q := by
  intro h
  have nonneg : (0 : Real) ≤ Real.ofRat 2 := by
    rw [← Real.ofRat_zero, Real.ofRat_le]
    decide +kernel
  have square := Real.sqrt_mul_sqrt nonneg
  rw [h, ← Real.ofRat_mul] at square
  exact rat_mul_self_ne_two q (Real.ofRat_injective square)

example : Real.sqrt 0 = 0 := Real.sqrt_of_nonpos (Real.le_refl 0)

-- A negative number gets `0`, not a root.
example : Real.sqrt (Real.ofRat (-1)) = 0 := by
  refine Real.sqrt_of_nonpos ?_
  rw [← Real.ofRat_zero, Real.ofRat_le]
  decide +kernel

/-! ### Completeness -/

-- With both definitions written out: every Cauchy sequence has a limit.
example (u : Nat → Real)
    (cauchy : ∀ ε : Rat, 0 < ε →
      ∃ N, ∀ m n, N ≤ m → N ≤ n → abs (u m - u n) < Real.ofRat ε) :
    ∃ x : Real, ∀ ε : Rat, 0 < ε →
      ∃ N, ∀ n, N ≤ n → abs (u n - x) < Real.ofRat ε :=
  Real.complete cauchy

-- Rational tolerances lose nothing: the limit meets every real one too.
example (u : Nat → Real) (cauchy : Real.IsCauchySeq u) :
    ∃ x : Real, ∀ e : Real, 0 < e → ∃ N, ∀ n, N ≤ n → abs (u n - x) < e := by
  obtain ⟨x, limit⟩ := Real.complete cauchy
  refine ⟨x, fun e he => ?_⟩
  obtain ⟨ε, hε, below⟩ := Real.exists_rat_pos_lt he
  obtain ⟨N, hN⟩ := limit ε hε
  exact ⟨N, fun n hn => OrderedField.lt_trans (hN n hn) below⟩

-- `1, 1/2, 1/3, …` tends to `0`.
example : Real.TendsTo (fun n => Real.ofRat (reciprocal n)) 0 := by
  rw [← mk_reciprocal]
  exact Real.tendsTo_mk ⟨reciprocal, reciprocal_isCauchy⟩

-- The rationals are not complete: a Cauchy sequence of them closes in on `√2`,
-- so it has no rational limit.
example : ∃ q : Nat → Rat,
    Real.IsCauchySeq (fun n => Real.ofRat (q n)) ∧
      Real.TendsTo (fun n => Real.ofRat (q n)) (Real.sqrt (Real.ofRat 2)) ∧
      ∀ r : Rat, ¬ Real.TendsTo (fun n => Real.ofRat (q n)) (Real.ofRat r) := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep (Real.sqrt (Real.ofRat 2))
  have root : Real.mk a = Real.sqrt (Real.ofRat 2) := ha
  have limit : Real.TendsTo (fun n => Real.ofRat (a.seq n))
      (Real.sqrt (Real.ofRat 2)) := by
    rw [← root]
    exact Real.tendsTo_mk a
  refine ⟨a.seq, fun ε hε => ?_, limit,
    fun r rational => sqrt_two_irrational r (Real.tendsTo_unique limit rational)⟩
  obtain ⟨N, hN⟩ := a.isCauchy ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  show abs (Real.ofRat (a.seq m) - Real.ofRat (a.seq n)) < Real.ofRat ε
  rw [← Real.ofRat_sub, Real.ofRat_abs, Real.ofRat_lt]
  exact hN m n hm hn

-- Alternating between `0` and `1` is not Cauchy among the reals either.
example : ¬ Real.IsCauchySeq (fun n => Real.ofRat (alternating n)) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 (by decide)
  have step : abs (Real.ofRat (alternating (2 * N)) -
      Real.ofRat (alternating (2 * N + 1))) < Real.ofRat 1 :=
    hN (2 * N) (2 * N + 1) (by omega) (by omega)
  have even : alternating (2 * N) = 0 := ite_eq_left (by omega)
  have odd : alternating (2 * N + 1) = 1 := ite_eq_right (by omega)
  rw [even, odd, ← Real.ofRat_sub, Real.ofRat_abs, Real.ofRat_lt] at step
  exact absurd step (by decide +kernel)

-- A sequence does not tend to just any number.
example : ¬ Real.TendsTo (fun _ => 1) 0 := by
  intro wrong
  have right : Real.TendsTo (fun _ => 1) 1 := Real.tendsTo_mk (CauSeq.const 1)
  exact Real.zero_ne_one (Real.tendsTo_unique wrong right)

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

example (a : CauSeq) (h : ∀ n, 0 ≤ a.seq n) : 0 ≤ Real.mk a := Real.mk_nonneg h

example (x : Real) : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
example (x : Real) (hx : 0 ≤ x) : Real.sqrt x * Real.sqrt x = x :=
  Real.sqrt_mul_sqrt hx
example (x y : Real) (hy : 0 ≤ y) (h : y * y = x) : Real.sqrt x = y :=
  Real.sqrt_unique hy h
example (x : Real) (hx : x ≤ 0) : Real.sqrt x = 0 := Real.sqrt_of_nonpos hx

example (q : Rat) : abs (Real.ofRat q) = Real.ofRat q.abs := Real.ofRat_abs q
example (a : CauSeq) : Real.TendsTo (fun n => Real.ofRat (a.seq n)) (Real.mk a) :=
  Real.tendsTo_mk a
example (u : Nat → Real) (x y : Real) (hx : Real.TendsTo u x)
    (hy : Real.TendsTo u y) : x = y :=
  Real.tendsTo_unique hx hy
example (u : Nat → Real) (cauchy : Real.IsCauchySeq u) :
    ∃ x, Real.TendsTo u x :=
  Real.complete cauchy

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

/-- info: 'FromScratch.Real.mk_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.mk_nonneg

/-- info: 'FromScratch.Real.sqrt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.sqrt_nonneg

/-- info: 'FromScratch.Real.sqrt_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.sqrt_mul_sqrt

/-- info: 'FromScratch.Real.sqrt_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.sqrt_unique

/-- info: 'FromScratch.Real.sqrt_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.sqrt_of_nonpos

/-- info: 'sqrt_two_irrational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_two_irrational

/-- info: 'FromScratch.Real.ofRat_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.ofRat_abs

/-- info: 'FromScratch.Real.tendsTo_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.tendsTo_mk

/-- info: 'FromScratch.Real.tendsTo_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.tendsTo_unique

/-- info: 'FromScratch.Real.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Real.complete
