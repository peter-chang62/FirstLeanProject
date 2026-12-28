/-
Completeness: every Cauchy sequence of reals has a real limit, so repeating
the construction of the reals on them would add nothing. The limit is built
from a rational close to each term.

Builds on `Approximation.lean`.
-/
import FromScratch.Reals.Approximation

namespace FromScratch

namespace Real

/-! ### Cauchy sequences and limits of reals -/

/-- The terms of `u` get and stay arbitrarily close to each other. Rational
tolerances are enough, as some are below every positive real. -/
def IsCauchySeq (u : Nat → Real) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → abs (u m - u n) < ofRat ε

/-- The terms of `u` get and stay arbitrarily close to `x`. -/
def TendsTo (u : Nat → Real) (x : Real) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → abs (u n - x) < ofRat ε

/-- The absolute value of a rational is the same among the reals. -/
theorem ofRat_abs (q : Rat) : abs (ofRat q) = ofRat q.abs := by
  cases Rat.le_total (a := 0) (b := q) with
  | inl h =>
    have h' : 0 ≤ ofRat q := (ofRat_le 0 q).mpr h
    rw [OrderedField.abs_of_nonneg h', Rat.abs_of_nonneg h]
  | inr h =>
    have h' : ofRat q ≤ 0 := (ofRat_le q 0).mpr h
    rw [OrderedField.abs_of_nonpos h', Rat.abs_of_nonpos h, ofRat_neg]

/-- The rationals of a sequence tend to the real that it stands for. -/
theorem tendsTo_mk (a : CauSeq) :
    TendsTo (fun n => ofRat (a.seq n)) (mk a) := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_near_mk a hε
  refine ⟨N, fun n hn => ?_⟩
  rw [OrderedField.abs_sub_comm]
  exact hN n hn

/-- A sequence has at most one limit. -/
theorem tendsTo_unique {u : Nat → Real} {x y : Real} (hx : TendsTo u x)
    (hy : TendsTo u y) : x = y := by
  apply Classical.byContradiction
  intro differ
  -- Otherwise their distance is positive, so some rational is below it.
  have gap : 0 < abs (x - y) := by
    refine (OrderedField.lt_iff _ _).mpr
      ⟨OrderedField.abs_nonneg _, fun e => differ ?_⟩
    exact CommRing.eq_of_sub_eq_zero
      (OrderedField.eq_zero_of_abs_eq_zero e.symm)
  obtain ⟨ε, hε, below⟩ := exists_rat_pos_lt gap
  have half : 0 < ε / 2 := by grind
  obtain ⟨N, hN⟩ := hx (ε / 2) half
  obtain ⟨M, hM⟩ := hy (ε / 2) half
  -- A term far enough along is within `ε / 2` of both.
  have h1 := hN (max N M) (by omega)
  have h2 := hM (max N M) (by omega)
  rw [OrderedField.abs_sub_comm] at h1
  have near := OrderedField.lt_of_le_of_lt
    (OrderedField.abs_sub_le x (u (max N M)) y) (OrderedField.add_lt_add h1 h2)
  have sum : ofRat (ε / 2) + ofRat (ε / 2) = ofRat ε := by
    rw [← ofRat_add]
    exact congrArg ofRat (by grind)
  rw [sum] at near
  have itself := OrderedField.lt_trans near below
  exact ((OrderedField.lt_iff _ _).mp itself).2 rfl

/-! ### Completeness -/

/-- Every Cauchy sequence of reals has a real limit. -/
theorem complete {u : Nat → Real} (hu : IsCauchySeq u) : ∃ x, TendsTo u x := by
  -- Take a rational within `1 / (n + 1)` of the `n`-th term.
  have approx : ∀ n, ∃ q : Rat, abs (u n - ofRat q) < ofRat (reciprocal n) :=
    fun n => exists_rat_near (u n) (reciprocal_pos n)
  let q : Nat → Rat := fun n => Classical.choose (approx n)
  have near : ∀ ε : Rat, 0 < ε →
      ∃ N, ∀ n, N ≤ n → abs (u n - ofRat (q n)) < ofRat ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := reciprocal_tendsZero ε hε
    refine ⟨N, fun n hn => ?_⟩
    have small := hN n hn
    rw [Rat.abs_of_nonneg (Rat.le_of_lt (reciprocal_pos n))] at small
    exact OrderedField.lt_trans (Classical.choose_spec (approx n))
      ((ofRat_lt _ _).mpr small)
  -- These rationals are a Cauchy sequence, as the terms near them are.
  have cauchy : IsCauchy q := by
    intro ε hε
    have third : 0 < ε / 3 := by grind
    obtain ⟨N, hN⟩ := hu (ε / 3) third
    obtain ⟨M, hM⟩ := near (ε / 3) third
    refine ⟨max N M, fun m n hm hn => ?_⟩
    -- Go from `q m` to `u m`, then to `u n`, then to `q n`.
    have h1 := hM m (by omega)
    rw [OrderedField.abs_sub_comm] at h1
    have h2 := hN m n (by omega) (by omega)
    have h3 := hM n (by omega)
    have first := OrderedField.lt_of_le_of_lt
      (OrderedField.abs_sub_le (ofRat (q m)) (u m) (u n))
      (OrderedField.add_lt_add h1 h2)
    have whole := OrderedField.lt_of_le_of_lt
      (OrderedField.abs_sub_le (ofRat (q m)) (u n) (ofRat (q n)))
      (OrderedField.add_lt_add first h3)
    have sum : ofRat (ε / 3) + ofRat (ε / 3) + ofRat (ε / 3) = ofRat ε := by
      rw [← ofRat_add, ← ofRat_add]
      exact congrArg ofRat (by grind)
    rw [sum, ← ofRat_sub, ofRat_abs, ofRat_lt] at whole
    exact whole
  -- The real that they stand for is the limit.
  let a : CauSeq := ⟨q, cauchy⟩
  refine ⟨mk a, fun ε hε => ?_⟩
  have half : 0 < ε / 2 := by grind
  obtain ⟨N, hN⟩ := near (ε / 2) half
  obtain ⟨M, hM⟩ := tendsTo_mk a (ε / 2) half
  refine ⟨max N M, fun n hn => ?_⟩
  have whole := OrderedField.lt_of_le_of_lt
    (OrderedField.abs_sub_le (u n) (ofRat (q n)) (mk a))
    (OrderedField.add_lt_add (hN n (by omega)) (hM n (by omega)))
  have sum : ofRat (ε / 2) + ofRat (ε / 2) = ofRat ε := by
    rw [← ofRat_add]
    exact congrArg ofRat (by grind)
  rwa [sum] at whole

end Real

end FromScratch
