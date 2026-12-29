# Absolute value of a rational

Source: [RatAbs.lean](../../FromScratch/FromScratch/Reals/RatAbs.lean)

## Strategy

The [real numbers](Definition.md) are built from sequences of rationals, and every statement about those sequences measures a gap with |p − q|. Lean already comes with the rationals (`Rat`) and their absolute value (`Rat.abs`), including some basic properties. This file adds the five facts that are missing:

1. |a + b| ≤ |a| + |b|.
2. |a − c| ≤ |a − b| + |b − c|.
3. If |a| < b then −b < a < b.
4. |ab| = |a| · |b|.
5. |max(a, 0) − max(b, 0)| ≤ |a − b|.

The first, third and fourth are used repeatedly. The fifth is used only for [square roots](Sqrt.md). The second is not used by any proof at present.

This is a different absolute value from the [one for ordered fields](../Algebra/AbsoluteValue.md). That one applies to any ordered field, including the reals once they are one. This one applies to rationals, and is needed *before* the reals exist.

**Method.** |a| is defined by a case distinction on the sign of a. Most proofs split into those cases and let Lean's automation settle each one.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
The few facts about the absolute value of a rational that core does not have.
`Rat.abs` and its basic properties come with Lean.

Builds on nothing else in this package.
-/

namespace FromScratch
```

A comment describing the file, and the namespace. There is no `import`: the file needs only what every Lean file has.

```lean
/-- The triangle inequality. -/
theorem Rat.abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind
```

**Triangle inequality** for rationals.

- `unfold Rat.abs` replaces each absolute value by its definition, "a if 0 ≤ a, else −a".
- There are now three such case distinctions. Each `split` divides on one of them, and `<;>` applies the next command to every case produced. That makes eight cases, and `grind` proves each.

```lean
/-- The triangle inequality for a difference, going through a third point. -/
theorem Rat.abs_sub_le (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h := Rat.abs_add_le (a - b) (b - c)
  have e : a - b + (b - c) = a - c := by grind
  rwa [e] at h
```

|a − c| ≤ |a − b| + |b − c|: the triangle inequality for a − b and b − c. `e` records that these two add up to a − c, and `rwa [e] at h` uses it to turn `h` into the goal.

```lean
/-- A bound on the absolute value bounds the number on both sides. -/
theorem Rat.bounds_of_abs_lt {a b : Rat} (h : a.abs < b) : -b < a ∧ a < b := by
  unfold Rat.abs at h
  split at h <;> grind
```

If |a| < b then both −b < a and a < b. `split at h` divides into the two cases of |a| inside the known fact `h`.

```lean
/-- The absolute value of a product is the product of the absolute values. -/
theorem Rat.abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  -- Both sides ignore the signs, so it is enough to treat non-negative factors.
  have pos : ∀ x y : Rat, 0 ≤ x → 0 ≤ y → (x * y).abs = x.abs * y.abs := by
    intro x y hx hy
    rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy,
      Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
```

|ab| = |a| · |b|. The plan is to prove it for non-negative factors first (`pos`), then reduce every case to that one.

`pos`: if x ≥ 0 and y ≥ 0 then xy ≥ 0, so all three absolute values can be removed, and the two sides are both xy.

```lean
  have flip_left : ∀ x y : Rat, (-x * y).abs = (x * y).abs := by
    intro x y
    rw [Rat.neg_mul, Rat.abs_neg]
  have flip_right : ∀ x y : Rat, (x * -y).abs = (x * y).abs := by
    intro x y
    rw [Rat.mul_neg, Rat.abs_neg]
```

Two helpers: changing the sign of either factor does not change |xy|, since (−x)y = −(xy) and |−q| = |q|.

```lean
  cases Rat.nonneg_total a with
  | inl ha =>
    cases Rat.nonneg_total b with
    | inl hb => exact pos a b ha hb
    | inr hb => simpa only [flip_right, Rat.abs_neg] using pos a (-b) ha hb
  | inr ha =>
    cases Rat.nonneg_total b with
    | inl hb => simpa only [flip_left, Rat.abs_neg] using pos (-a) b ha hb
    | inr hb =>
      simpa only [flip_left, flip_right, Rat.abs_neg] using pos (-a) (-b) ha hb
```

`Rat.nonneg_total a` says that 0 ≤ a or 0 ≤ −a. Splitting on this for a and for b gives four cases:

- a ≥ 0, b ≥ 0: this is `pos a b`.
- In the other three, `pos` is applied with −a, −b or both in place of a, b. `simpa only [...] using ...` then removes the minus signs, using the two helpers and |−q| = |q|.

```lean
/-- Cutting off the negative part brings two rationals no further apart. -/
theorem Rat.abs_max_zero_sub_le (a b : Rat) :
    (max a 0 - max b 0).abs ≤ (a - b).abs := by
  have cut : ∀ q : Rat, max q 0 = if q ≤ 0 then 0 else q := fun _ => rfl
  rw [cut a, cut b]
  unfold Rat.abs
  repeat' split
  all_goals grind
```

Cutting off the negative part brings two numbers no further apart: |max(a, 0) − max(b, 0)| ≤ |a − b|.

- `cut` writes out what `max q 0` is: 0 if q ≤ 0, and q otherwise. It holds by definition (`rfl`).
- After rewriting with it and unfolding `Rat.abs`, the goal contains several case distinctions. `repeat' split` divides until none is left, and `all_goals grind` proves every case.

```lean
end FromScratch
```

Closes the namespace.
