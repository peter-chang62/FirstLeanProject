# Square roots

Source: [Sqrt.lean](../../FromScratch/FromScratch/Reals/Sqrt.lean)

## Strategy

Lengths are square roots, so this is what the reals were built for. The goal: every real x ≥ 0 has a unique y ≥ 0 with y² = x.

**Idea.** Let a be a sequence for x. For each n find a *rational* s(n) ≥ 0 whose square is within 1/(n + 1) of the n-th term (or of 0, if that term is negative: see point 3 below). Then show that s is a Cauchy sequence, and that its square is equivalent to a. No completeness is needed.

1. **Rational approximate roots.** For a rational c ≥ 0 and ε > 0 there is a rational s ≥ 0 with |s² − c| ≤ ε. Walk along the multiples of a small step h: 0, h, 2h, … Take the last one, s, whose square is at most c. Then s² ≤ c < (s + h)². These two squares differ by h(2s + h), which is small when h is.
2. **They form a Cauchy sequence.** For s, t ≥ 0 we have |s − t|² ≤ |s² − t²|. So if the squares are a Cauchy sequence, the numbers are too.
3. **Negative terms.** Even when x ≥ 0, some terms a(n) can be negative (for x = 0, say −1, −1/2, −1/3, …). So the roots are taken of max(a(n), 0). This changes less and less, so it does not change the real.
4. **The root function.** `sqrt x` is the chosen root if x ≥ 0, and 0 otherwise.

**The choice of h.** The step satisfies h(2c + 3) ≤ ε. The last multiple s is at most c + 1, since a larger number has a square above c. So, with h ≤ 1, c − s² < h(2s + h) ≤ h(2c + 3) ≤ ε.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
Square roots of reals. The root of `x` is a sequence of non-negative rationals
whose squares close in on the terms of the sequence for `x`. No completeness is
needed: such a sequence is already Cauchy.

Builds on `Inverse.lean`.
-/
import FromScratch.Reals.Inverse

namespace FromScratch
```

A comment describing the file, the import of [inverses](Inverse.md), and the namespace.

### Rational approximations

```lean
/-! ### Rational approximations -/

/-- Among the multiples of a step `h`, there is a last one whose square is at
most `c`, provided some multiple has a larger square. -/
theorem exists_last_multiple {c h : Rat} (hc : 0 ≤ c) (N : Nat)
    (past : c < (N * h) * (N * h)) :
    ∃ m : Nat, (m * h) * (m * h) ≤ c ∧ c < (m * h + h) * (m * h + h) := by
  induction N with
  | zero =>
    have zero : ((0 : Nat) : Rat) * h = 0 := Rat.zero_mul h
    rw [zero, Rat.zero_mul] at past
    grind
```

`exists_last_multiple`: let c ≥ 0, and suppose (N·h)² > c for some natural number N. Then there is an m with (mh)² ≤ c < (mh + h)². The proof is by induction on N.

For N = 0, the assumption says c < (0·h)² = 0, which contradicts c ≥ 0.

```lean
  | succ N ih =>
    by_cases below : c < (N * h) * (N * h)
    · exact ih below
    · have next : ((N + 1 : Nat) : Rat) * h = N * h + h := by
        push_cast
        grind
      rw [next] at past
      exact ⟨N, Rat.not_lt.mp below, past⟩
```

For N + 1:

- if (N·h)² is already above c, the induction hypothesis `ih` applies;
- if not, then m = N is the one sought. `next` records that (N + 1)·h = N·h + h; `push_cast` rewrites "the rational of N + 1" as "the rational of N, plus 1".

```lean
/-- A non-negative rational has rational approximate square roots, as good as
we like. -/
theorem exists_rat_sq_near {c ε : Rat} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ s : Rat, 0 ≤ s ∧ (s * s - c).abs ≤ ε := by
```

`exists_rat_sq_near`: for rationals c ≥ 0 and ε > 0 there is a rational s ≥ 0 with |s² − c| ≤ ε.

```lean
  -- A step `h = 1 / (k + 1)` with `h (2 c + 3) ≤ ε`.
  have bound : (0 : Rat) < 2 * c + 3 := by grind
  have tolerance : 0 < ε / (2 * c + 3) := by
    rw [Rat.div_def]
    exact Rat.mul_pos hε (Rat.inv_pos.mpr bound)
  obtain ⟨k, hk⟩ := reciprocal_tendsZero _ tolerance
  have small := hk k (Nat.le_refl k)
  have hpos := reciprocal_pos k
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hpos)] at small
  have cancel : reciprocal k * ((k : Rat) + 1) = 1 := by
    have : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
    exact Rat.div_mul_cancel (by grind)
  generalize reciprocal k = h at small hpos cancel
```

Choosing the step.

- ε/(2c + 3) is positive.
- The sequence 1/(k + 1) tends to zero, so some term of it is below that. `hk` gives it, and `small`, after dropping the absolute value, says it directly.
- `cancel`: that term times k + 1 is 1.
- `generalize reciprocal k = h` then calls the term `h`, and forgets where it came from beyond what `small`, `hpos` and `cancel` say.

```lean
  have step_bound : h * (2 * c + 3) ≤ ε := by
    have := Rat.mul_lt_mul_of_pos_right small bound
    have e : ε / (2 * c + 3) * (2 * c + 3) = ε := Rat.div_mul_cancel (by grind)
    grind
  have h_le_one : h ≤ 1 := by
    have : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
    have := Rat.mul_le_mul_of_nonneg_left (a := 1) (b := (k : Rat) + 1)
      (by grind) (Rat.le_of_lt hpos)
    grind
```

- `step_bound`: h(2c + 3) ≤ ε, by multiplying `small` by 2c + 3.
- `h_le_one`: h ≤ 1, since h·1 ≤ h·(k + 1) = 1.

```lean
  -- Some multiple of `h` is past `c + 1`, so its square is past `c`.
  have past : ∃ N : Nat, c < (N * h) * (N * h) := by
    refine ⟨(c.ceil.toNat + 1) * (k + 1), ?_⟩
    have ceil_nonneg : (0 : Int) ≤ c.ceil := by
      have : (0 : Rat) ≤ (c.ceil : Rat) := Rat.le_trans hc Rat.le_ceil
      exact_mod_cast this
    have large : c ≤ (c.ceil.toNat : Rat) := by
      have e : (c.ceil.toNat : Int) = c.ceil := Int.toNat_of_nonneg ceil_nonneg
      have e' : (c.ceil.toNat : Rat) = (c.ceil : Rat) := by exact_mod_cast e
      rw [e']
      exact Rat.le_ceil
```

`past`: some multiple of h has a square above c. The multiple is number (⌈c⌉ + 1)(k + 1), where ⌈c⌉ is c rounded up.

- `ceil_nonneg`: ⌈c⌉ ≥ 0, since c ≥ 0.
- `large`: c ≤ ⌈c⌉, where ⌈c⌉ has been turned into a natural number (`toNat`) and back into a rational. The lines `e` and `e'` check that these conversions do not change the value.

```lean
    have value : (((c.ceil.toNat + 1) * (k + 1) : Nat) : Rat) * h =
        (c.ceil.toNat : Rat) + 1 := by
      push_cast
      grind
    rw [value]
    have one_le : (1 : Rat) ≤ (c.ceil.toNat : Rat) + 1 := by grind
    have square := Rat.mul_le_mul_of_nonneg_left one_le
      (c := (c.ceil.toNat : Rat) + 1) (by grind)
    grind
```

- `value`: that multiple of h equals ⌈c⌉ + 1, because h(k + 1) = 1.
- Since ⌈c⌉ + 1 ≥ 1, its square is at least itself (`square`), and so is greater than c.

```lean
  obtain ⟨N, hN⟩ := past
  obtain ⟨m, low, high⟩ := exists_last_multiple hc N hN
  have m_nonneg : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
  have s_nonneg : 0 ≤ (m : Rat) * h := Rat.mul_nonneg m_nonneg (Rat.le_of_lt hpos)
  generalize (m : Rat) * h = s at low high s_nonneg
  refine ⟨s, s_nonneg, ?_⟩
```

- `exists_last_multiple` gives the m.
- s = m·h is non-negative. `generalize` renames it `s`, keeping the two inequalities `low` and `high` and the fact s ≥ 0.

```lean
  have s_le : s ≤ c + 1 := by
    apply Classical.byContradiction
    intro big
    have larger : c + 1 ≤ s := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left larger s_nonneg
    have h2 := Rat.mul_le_mul_of_nonneg_right larger (c := c + 1) (by grind)
    have h3 := Rat.mul_le_mul_of_nonneg_left (a := 1) (b := c + 1) (c := c + 1)
      (by grind) (by grind)
    grind
```

`s_le`: s ≤ c + 1. By contradiction (`Classical.byContradiction`): if not, then s ≥ c + 1, and `h1`, `h2`, `h3` chain to c + 1 ≤ (c + 1)² ≤ s(c + 1) ≤ s². But s² ≤ c.

```lean
  -- `(s + h)² - s² = h (2 s + h) ≤ h (2 c + 3) ≤ ε`.
  have gap : h * (2 * s + h) ≤ h * (2 * c + 3) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hpos)
  have nonpos : s * s - c ≤ 0 := by grind
  rw [Rat.abs_of_nonpos nonpos]
  grind
```

- `gap`: h(2s + h) ≤ h(2c + 3).
- s² − c ≤ 0, so |s² − c| = c − s².
- And c − s² < (s + h)² − s² = h(2s + h) ≤ ε.

### Why the roots form a Cauchy sequence

```lean
theorem IsCauchy.max_zero {f : Nat → Rat} (hf : IsCauchy f) :
    IsCauchy (fun n => max (f n) 0) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  have h1 := Rat.abs_max_zero_sub_le (f m) (f n)
  have h2 := hN m n hm hn
  grind
```

If f is Cauchy, so is max(f, 0), since cutting off brings numbers no [further apart](RatAbs.md).

```lean
/-- Non-negative terms whose squares follow a Cauchy sequence are Cauchy
themselves, because `|a - b|² ≤ |a² - b²|` when `a, b ≥ 0`. -/
theorem IsCauchy.of_sq_near {s c : Nat → Rat} (hc : IsCauchy c)
    (hs : ∀ n, 0 ≤ s n) (near : TendsZero (fun n => s n * s n - c n)) :
    IsCauchy s := by
  intro ε hε
  have third : 0 < ε * ε / 3 := by
    have := Rat.mul_pos hε hε
    grind
  obtain ⟨N, hN⟩ := hc (ε * ε / 3) third
  obtain ⟨M, hM⟩ := near (ε * ε / 3) third
  refine ⟨max N M, fun m n hm hn => ?_⟩
```

`IsCauchy.of_sq_near`: suppose c is Cauchy, every s(n) ≥ 0, and s(n)² − c(n) tends to zero. Then s is Cauchy.

Given ε, take N and M so that both the variation of c and the distance from s² to c are below ε²/3, and go past both.

```lean
  -- The squares of the two terms are within `ε²` of each other.
  have h1 := Rat.bounds_of_abs_lt (hN m n (by omega) (by omega))
  have h2 := Rat.bounds_of_abs_lt (hM m (by omega))
  have h3 := Rat.bounds_of_abs_lt (hM n (by omega))
  have hm0 := hs m
  have hn0 := hs n
  -- So the terms are within `ε`: otherwise their squares are too far apart.
  have apart : ∀ x y : Rat, 0 ≤ y → ε ≤ x - y → ε * ε ≤ x * x - y * y := by
    intro x y hy gap
    have h4 := Rat.mul_le_mul_of_nonneg_left gap (Rat.le_of_lt hε)
    have h5 := Rat.mul_le_mul_of_nonneg_right (a := ε) (b := x + y) (c := x - y)
      (by grind) (by grind)
    grind
```

- `h1`, `h2`, `h3`: the bounds on c(m) − c(n), s(m)² − c(m) and s(n)² − c(n). Added up, they give |s(m)² − s(n)²| < ε².
- `apart`: if y ≥ 0 and x − y ≥ ε, then x² − y² ≥ ε². The reason: x² − y² = (x + y)(x − y) ≥ ε(x − y) ≥ ε².

```lean
  apply Classical.byContradiction
  intro far
  unfold Rat.abs at far
  split at far
  · have := apart (s m) (s n) hn0 (by grind)
    grind
  · have := apart (s n) (s m) hm0 (by grind)
    grind
```

By contradiction: suppose |s(m) − s(n)| ≥ ε (`far`). Depending on the sign, s(m) − s(n) ≥ ε or s(n) − s(m) ≥ ε. In either case `apart` says the squares differ by at least ε², against the bounds above.

### Square roots

```lean
namespace Real

/-! ### Square roots -/

/-- Every non-negative real has a non-negative square root. -/
theorem exists_sqrt {x : Real} : 0 ≤ x → ∃ y, 0 ≤ y ∧ y * y = x := by
  refine Quotient.inductionOn x fun a hx => ?_
  -- The `n`-th term squares to within `1 / (n + 1)` of `max (a n) 0`.
  have approx : ∀ n, ∃ s : Rat, 0 ≤ s ∧
      (s * s - max (a.seq n) 0).abs ≤ reciprocal n := by
    intro n
    have nonneg : 0 ≤ max (a.seq n) 0 := by
      have cut : max (a.seq n) 0 = if a.seq n ≤ 0 then 0 else a.seq n := rfl
      rw [cut]
      split <;> grind
    exact exists_rat_sq_near nonneg (reciprocal_pos n)
```

`exists_sqrt`: every real x ≥ 0 has a y ≥ 0 with y · y = x. Take a sequence a for x.

`approx`: for each n there is a rational s ≥ 0 whose square is within 1/(n + 1) of max(a(n), 0). This is `exists_rat_sq_near`; `nonneg` checks that the number whose root is taken is not negative.

```lean
  let s : Nat → Rat := fun n => Classical.choose (approx n)
  have s_nonneg : ∀ n, 0 ≤ s n := fun n => (Classical.choose_spec (approx n)).1
  have near : TendsZero (fun n => s n * s n - max (a.seq n) 0) := by
    intro ε hε
    obtain ⟨N, hN⟩ := reciprocal_tendsZero ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (s n * s n - max (a.seq n) 0).abs ≤ reciprocal n :=
      (Classical.choose_spec (approx n)).2
    have h2 := hN n hn
    rw [Rat.abs_of_nonneg (Rat.le_of_lt (reciprocal_pos n))] at h2
    grind
```

- `s` picks one such rational for each n (`Classical.choose`).
- `s_nonneg`: it is non-negative.
- `near`: s(n)² − max(a(n), 0) tends to zero, since it is at most 1/(n + 1).

```lean
  -- As `x ≥ 0`, cutting off the negative terms changes less and less.
  have cut_off : TendsZero (fun n => max (a.seq n) 0 - a.seq n) := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_neg_lt_of_nonneg hx hε
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    have cut : max (a.seq n) 0 = if a.seq n ≤ 0 then 0 else a.seq n := rfl
    show (max (a.seq n) 0 - a.seq n).abs < ε
    rw [cut]
    unfold Rat.abs
    split <;> split <;> grind
```

`cut_off`: max(a(n), 0) − a(n) tends to zero. As x ≥ 0, eventually a(n) > −ε ([Order.lean](Order.md)). The difference is 0 if a(n) ≥ 0 and −a(n) < ε otherwise.

```lean
  let b : CauSeq := ⟨s, IsCauchy.of_sq_near a.isCauchy.max_zero s_nonneg near⟩
  have square : CauSeq.Equiv (b.mul b) a := by
    have e : (fun n => (b.mul b).seq n - a.seq n) =
        (fun n => (s n * s n - max (a.seq n) 0) +
          (max (a.seq n) 0 - a.seq n)) :=
      funext fun n => by
        show s n * s n - a.seq n = _
        grind
    unfold CauSeq.Equiv
    rw [e]
    exact TendsZero.add near cut_off
  exact ⟨mk b, mk_nonneg s_nonneg, sound square⟩
```

- b is the sequence s, which is Cauchy by `of_sq_near`.
- `square`: b · b is equivalent to a, because s² − a = (s² − max(a, 0)) + (max(a, 0) − a), and both parts tend to zero.
- The root is the class of b. It is ≥ 0 since no term is negative.

```lean
/-- The non-negative square root, and `0` for a negative number. -/
noncomputable def sqrt (x : Real) : Real :=
  open Classical in
  if h : 0 ≤ x then Classical.choose (exists_sqrt h) else 0
```

`sqrt x` is a chosen non-negative root if 0 ≤ x, and 0 otherwise.

```lean
theorem sqrt_nonneg (x : Real) : 0 ≤ sqrt x := by
  unfold sqrt
  split
  · next h => exact (Classical.choose_spec (exists_sqrt h)).1
  · exact le_refl 0
```

`sqrt x` ≥ 0 in both cases. `next h =>` gives the name `h` to the assumption of the first case.

```lean
theorem sqrt_mul_sqrt {x : Real} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  have e : sqrt x = Classical.choose (exists_sqrt hx) := dite_eq_left hx
  rw [e]
  exact (Classical.choose_spec (exists_sqrt hx)).2
```

If x ≥ 0 then √x · √x = x: the first branch applies, and `choose_spec` is the property of the chosen root.

```lean
/-- `sqrt x` is the only non-negative number whose square is `x`. -/
theorem sqrt_unique {x y : Real} (hy : 0 ≤ y) (h : y * y = x) : sqrt x = y := by
  have hx : 0 ≤ x := by
    rw [← h]
    exact OrderedField.mul_self_nonneg y
  refine OrderedField.mul_self_inj (sqrt_nonneg x) hy ?_
  rw [sqrt_mul_sqrt hx, h]
```

If y ≥ 0 and y² = x, then √x = y. First x ≥ 0, being a square. Then √x and y are two non-negative numbers with the same square, so they are equal (`mul_self_inj`, from [ordered fields](../Algebra/OrderedField.md)).

```lean
theorem sqrt_of_nonpos {x : Real} (hx : x ≤ 0) : sqrt x = 0 := by
  by_cases h : 0 ≤ x
  · have zero : x = 0 := le_antisymm hx h
    exact sqrt_unique (le_refl 0) (by rw [zero, CommRing.mul_zero])
  · exact dite_eq_right h

end Real

end FromScratch
```

If x ≤ 0 then √x = 0. Either 0 ≤ x too, so x = 0 and its root is 0; or the second branch of the definition applies. The last lines close the namespaces.
