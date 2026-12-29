# Completeness

Source: [Completeness.lean](../../FromScratch/FromScratch/Reals/Completeness.lean)

## Strategy

The reals were made by adding to the rationals the limits that Cauchy sequences "should" have. Could the same happen again: a Cauchy sequence of *reals* with no real limit? No. This file proves that every Cauchy sequence of reals converges. So repeating the construction would add nothing.

No other proof in the project depends on this. It shows that the construction gives the whole real line, and so deserves the name.

1. Define Cauchy sequences and limits of reals, with rational tolerances ([which are enough](Approximation.md)).
2. Show that a sequence has at most one limit.
3. **Completeness.** Let u be a Cauchy sequence of reals.
   - For each n pick a rational q(n) within 1/(n + 1) of u(n).
   - Then q is a Cauchy sequence of rationals: |q(m) − q(n)| ≤ |q(m) − u(m)| + |u(m) − u(n)| + |u(n) − q(n)|.
   - So q stands for a real x, and u tends to x: |u(n) − x| ≤ |u(n) − q(n)| + |q(n) − x|.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here. A sequence of reals is `u : Nat → Real`.

```lean
/-
Completeness: every Cauchy sequence of reals has a real limit, so repeating
the construction of the reals on them would add nothing. The limit is built
from a rational close to each term.

Builds on `Approximation.lean`.
-/
import FromScratch.Reals.Approximation

namespace FromScratch
```

A comment describing the file, the import of [approximation](Approximation.md), and the namespace.

```lean
namespace Real

/-! ### Cauchy sequences and limits of reals -/

/-- The terms of `u` get and stay arbitrarily close to each other. Rational
tolerances are enough, as some are below every positive real. -/
def IsCauchySeq (u : Nat → Real) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → abs (u m - u n) < ofRat ε
```

`IsCauchySeq u`: for every rational ε > 0 there is an N with |u(m) − u(n)| < ε for all m, n ≥ N.

```lean
/-- The terms of `u` get and stay arbitrarily close to `x`. -/
def TendsTo (u : Nat → Real) (x : Real) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → abs (u n - x) < ofRat ε
```

`TendsTo u x`: for every ε > 0 there is an N with |u(n) − x| < ε for all n ≥ N.

```lean
/-- The absolute value of a rational is the same among the reals. -/
theorem ofRat_abs (q : Rat) : abs (ofRat q) = ofRat q.abs := by
  cases Rat.le_total (a := 0) (b := q) with
  | inl h =>
    have h' : 0 ≤ ofRat q := (ofRat_le 0 q).mpr h
    rw [OrderedField.abs_of_nonneg h', Rat.abs_of_nonneg h]
  | inr h =>
    have h' : ofRat q ≤ 0 := (ofRat_le q 0).mpr h
    rw [OrderedField.abs_of_nonpos h', Rat.abs_of_nonpos h, ofRat_neg]
```

The absolute value of a rational is the same whether taken among the rationals or the reals. Split on the sign of q, which is the same in both.

```lean
/-- The rationals of a sequence tend to the real that it stands for. -/
theorem tendsTo_mk (a : CauSeq) :
    TendsTo (fun n => ofRat (a.seq n)) (mk a) := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_near_mk a hε
  refine ⟨N, fun n hn => ?_⟩
  rw [OrderedField.abs_sub_comm]
  exact hN n hn
```

The terms of a sequence a tend to the real that a stands for. This is `eventually_near_mk` with the two sides of the difference swapped.

```lean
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
```

`tendsTo_unique`: if u tends to x and to y, then x = y. By contradiction.

- `gap`: |x − y| > 0. It is ≥ 0, and if it were 0 then x − y would be 0.
- So there is a rational ε with 0 < ε < |x − y|.

```lean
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
```

- Take N and M for the two limits with tolerance ε/2, and look at the term number max(N, M).
- `near`: |x − y| ≤ |x − u| + |u − y| < ε/2 + ε/2.
- `sum`: the two halves make ε. `congrArg ofRat` carries the rational equation over to the reals.
- So |x − y| < ε < |x − y|, a number less than itself, which is impossible.

### Completeness

```lean
/-! ### Completeness -/

/-- Every Cauchy sequence of reals has a real limit. -/
theorem complete {u : Nat → Real} (hu : IsCauchySeq u) : ∃ x, TendsTo u x := by
  -- Take a rational within `1 / (n + 1)` of the `n`-th term.
  have approx : ∀ n, ∃ q : Rat, abs (u n - ofRat q) < ofRat (reciprocal n) :=
    fun n => exists_rat_near (u n) (reciprocal_pos n)
  let q : Nat → Rat := fun n => Classical.choose (approx n)
```

`complete`: every Cauchy sequence u of reals has a limit x.

`approx`: for each n there is a rational within 1/(n + 1) of u(n). q(n) is one such choice.

```lean
  have near : ∀ ε : Rat, 0 < ε →
      ∃ N, ∀ n, N ≤ n → abs (u n - ofRat (q n)) < ofRat ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := reciprocal_tendsZero ε hε
    refine ⟨N, fun n hn => ?_⟩
    have small := hN n hn
    rw [Rat.abs_of_nonneg (Rat.le_of_lt (reciprocal_pos n))] at small
    exact OrderedField.lt_trans (Classical.choose_spec (approx n))
      ((ofRat_lt _ _).mpr small)
```

`near`: |u(n) − q(n)| tends to zero. Past some N, 1/(n + 1) is below ε.

```lean
  -- These rationals are a Cauchy sequence, as the terms near them are.
  have cauchy : IsCauchy q := by
    intro ε hε
    have third : 0 < ε / 3 := by grind
    obtain ⟨N, hN⟩ := hu (ε / 3) third
    obtain ⟨M, hM⟩ := near (ε / 3) third
    refine ⟨max N M, fun m n hm hn => ?_⟩
```

`cauchy`: q is a Cauchy sequence. Given ε, choose N so that u varies by less than ε/3, and M so that q is within ε/3 of u.

```lean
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
```

- `h1`, `h2`, `h3`: the three distances |q(m) − u(m)|, |u(m) − u(n)|, |u(n) − q(n)|, each below ε/3.
- `first` and `whole`: the triangle inequality, used twice, gives |q(m) − q(n)| < ε/3 + ε/3 + ε/3.
- `sum`: that is ε.
- The last rewrite turns the statement about reals into the same statement about rationals: the difference of the reals is the real of the difference, its absolute value likewise, and `ofRat` keeps the order.

```lean
  -- The real that they stand for is the limit.
  let a : CauSeq := ⟨q, cauchy⟩
  refine ⟨mk a, fun ε hε => ?_⟩
  have half : 0 < ε / 2 := by grind
  obtain ⟨N, hN⟩ := near (ε / 2) half
  obtain ⟨M, hM⟩ := tendsTo_mk a (ε / 2) half
  refine ⟨max N M, fun n hn => ?_⟩
```

- a is q as a `CauSeq`, and the limit is the real `mk a`.
- Given ε, take N from `near` and M from `tendsTo_mk`, each with ε/2.

```lean
  have whole := OrderedField.lt_of_le_of_lt
    (OrderedField.abs_sub_le (u n) (ofRat (q n)) (mk a))
    (OrderedField.add_lt_add (hN n (by omega)) (hM n (by omega)))
  have sum : ofRat (ε / 2) + ofRat (ε / 2) = ofRat ε := by
    rw [← ofRat_add]
    exact congrArg ofRat (by grind)
  rwa [sum] at whole

end Real

end FromScratch
```

|u(n) − x| ≤ |u(n) − q(n)| + |q(n) − x| < ε/2 + ε/2 = ε. The last lines close the namespaces.
