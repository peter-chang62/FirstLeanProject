# Commutative rings

Source: [CommRing.lean](../../FromScratch/FromScratch/Algebra/CommRing.lean)

## Strategy

The package uses no library beyond the one that comes with Lean, so it states for itself what a commutative ring is. It then proves the handful of algebra facts that later files need. It builds on no other file of the package.

**The interface.** A commutative ring is a set R with +, ·, negation, subtraction, 0 and 1, satisfying nine axioms. The right-hand versions x + 0 = x, x + (−x) = 0 and (a + b)c = ac + bc are *not* axioms. They are derived using commutativity.

**Why subtraction is its own operation.** It could be defined as a + (−b). But types such as the integers already have a subtraction, so the interface asks for one and requires `a - b = a + -b`.

**The main tool** is *left cancellation*: if a + b = a + c then b = c. Many identities are proved by it: to show x = y, show that a + x = a + y for a well-chosen a.

**The other tool** is Lean's `ac_rfl`, which checks that two sums (or products) are the same up to order and bracketing. A typical proof here rewrites the subtractions, states the needed reordering as a `regroup` fact proved by `ac_rfl`, and then cancels terms that have become x + (−x).

**The two facts behind the Pythagorean theorem** are `sub_sub_sub_cancel` and `sub_mul_self_add`, used in [its proof](../CoordinateGeometry/PythagoreanSq.md).

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

### The interface

```lean
/-
Commutative rings, built without Mathlib: the interface and the few facts
that follow from it and are needed later.

Builds on nothing else in this package.
-/

namespace FromScratch
```

A comment describing the file, and the namespace. There are no imports.

```lean
/-- A commutative ring. Subtraction is a field of its own, so that instances
keep the subtraction their type already has. -/
class CommRing (R : Type) extends Add R, Mul R, Neg R, Sub R, Zero R, One R where
```

- `class CommRing (R : Type)` declares what it means for R to be a commutative ring.
- `extends Add R, Mul R, Neg R, Sub R, Zero R, One R` says that such a ring comes with an addition, a multiplication, a negation, a subtraction, a zero and a one. So the usual symbols can be written.

```lean
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  neg_add_cancel : ∀ a : R, -a + a = 0
```

The axioms of addition: associativity, commutativity, 0 + a = a, and (−a) + a = 0.

```lean
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
```

The axioms of multiplication: associativity, commutativity, 1 · a = a, and distributivity a(b + c) = ab + ac.

```lean
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b
```

Subtracting b is adding −b. Note that 0 ≠ 1 is not required, so the ring with one element counts.

```lean
namespace CommRing

variable {R : Type} [CommRing R]
```

Opens the namespace `CommRing`, so the facts below are called `CommRing.add_zero` and so on. `variable` says that all of them are about a commutative ring R.

```lean
/-! These instances let `ac_rfl` reorder sums and products. -/

instance : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩
```

- The comment says what these are for.
- Each line registers, in the form Lean's own library understands, that addition or multiplication is associative or commutative. After that `ac_rfl` can use these laws.
- `(α := R)` says which set is meant, and `⟨add_assoc⟩` supplies the proof.

### Basic consequences

```lean
theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]
```

a + 0 = a. Swap the two terms with `add_comm`, then apply `zero_add`.

```lean
theorem add_neg_cancel (a : R) : a + -a = 0 := by
  rw [add_comm, neg_add_cancel]
```

a + (−a) = 0. Swap, then apply `neg_add_cancel`.

```lean
/-- A term can be cancelled from the left of both sides. -/
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h' := congrArg (fun x => -a + x) h
  simpa only [← add_assoc, neg_add_cancel, zero_add] using h'
```

**Left cancellation:** from a + b = a + c follows b = c.

- `{a b c : R}` are implicit, and `h` is the hypothesis.
- `congrArg (fun x => -a + x) h` applies the function "add −a on the left" to both sides of `h`. So `h'` reads (−a) + (a + b) = (−a) + (a + c).
- `simpa only [...] using h'` regroups the two sides to ((−a) + a) + b and ((−a) + a) + c, replaces (−a) + a by 0, and then 0 + b by b and 0 + c by c. What remains of `h'` is b = c, the goal.

```lean
theorem neg_neg (a : R) : - -a = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg_cancel, neg_add_cancel]
```

−(−a) = a.

- `apply add_left_cancel (a := -a)`: it is enough to show that (−a) + (−(−a)) = (−a) + a.
- The `rw` turns both sides into 0.

```lean
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
```

(a + b)c = ac + bc. Commute the left side to c(a + b), expand with `mul_add`, and commute each product back. `mul_comm c a` names which product to swap.

```lean
theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← mul_add, add_zero, add_zero]
```

a · 0 = 0.

- By left cancellation it is enough that a·0 + a·0 = a·0 + 0.
- `← mul_add` (right to left) makes the left side a(0 + 0). The first `add_zero` turns 0 + 0 into 0, and the second turns a·0 + 0 into a·0. Both sides are then a·0.

```lean
theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [← mul_add, add_neg_cancel, add_neg_cancel, mul_zero]
```

a(−b) = −(ab).

- By left cancellation it is enough that ab + a(−b) = ab + (−(ab)).
- The left side becomes a(b + (−b)), then a·0. The right side becomes 0. Then `mul_zero` finishes.

```lean
theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]
```

(−a)b = −(ab). Commute, use `mul_neg`, commute back.

```lean
/-- The negative of a sum is the sum of the negatives. -/
theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  have regroup : a + b + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
  rw [add_neg_cancel, regroup, add_neg_cancel, add_neg_cancel, zero_add]
```

−(a + b) = (−a) + (−b).

- Cancel a + b: it is enough that (a + b) + (−(a + b)) = (a + b) + ((−a) + (−b)).
- `regroup` rearranges the right side into (a + (−a)) + (b + (−b)).
- The left side becomes 0. On the right each bracket becomes 0, and `zero_add` turns 0 + 0 into 0.

```lean
/-- Shifting both ends of a difference by `c` does not change it. -/
theorem sub_sub_sub_cancel (a b c : R) : (a - c) - (b - c) = a - b := by
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have regroup : a + -c + (-b + c) = a + -b + (-c + c) := by ac_rfl
  rw [regroup, neg_add_cancel, add_zero]
```

(a − c) − (b − c) = a − b.

- `simp only` writes every subtraction as adding a negative and pushes the minus signs inwards. The goal becomes (a + (−c)) + ((−b) + c) = a + (−b).
- `regroup` rearranges the left side so that (−c) + c stands together.
- That becomes 0, and `add_zero` removes it.

```lean
theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]
```

0 · a = 0, by commuting and `mul_zero`.

```lean
theorem neg_zero : -(0 : R) = 0 := by
  have h := neg_add_cancel (0 : R)
  rwa [add_zero] at h
```

−0 = 0. `neg_add_cancel 0` says (−0) + 0 = 0, and `add_zero` simplifies its left side to −0.

### Subtraction

```lean
theorem sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]
```

Three short facts, each proved by writing the subtraction as adding a negative and simplifying: a − a = 0, a − 0 = a, and 0 − a = −a.

```lean
theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
```

−(a − b) = b − a. Both subtractions become additions of negatives, `neg_add` and `neg_neg` turn the left side into (−a) + b, and `add_comm` swaps it into b + (−a).

```lean
theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  apply add_left_cancel (a := -b)
  rw [neg_add_cancel, add_comm, ← sub_eq_add_neg, h]
```

If a − b = 0 then a = b.

- Cancel −b: it is enough that (−b) + a = (−b) + b.
- The right side is 0. The left side is commuted to a + (−b), written back as a − b, and then `h` says it is 0.

```lean
/-- Two differences that share a middle term join up. -/
theorem sub_add_sub_cancel (a b c : R) : (a - b) + (b - c) = a - c := by
  simp only [sub_eq_add_neg]
  have regroup : a + -b + (b + -c) = a + -c + (-b + b) := by ac_rfl
  rw [regroup, neg_add_cancel, add_zero]
```

(a − b) + (b − c) = a − c. Write the subtractions as additions, regroup so that (−b) + b stands together, and cancel it.

```lean
theorem add_sub_add_left (a b c : R) : (c + a) - (c + b) = a - b := by
  simp only [sub_eq_add_neg, neg_add]
  have regroup : c + a + (-c + -b) = a + -b + (-c + c) := by ac_rfl
  rw [regroup, neg_add_cancel, add_zero]
```

(c + a) − (c + b) = a − b. The same method: here (−c) + c cancels.

```lean
theorem add_sub_cancel_left (a b : R) : a + b - a = b := by
  rw [sub_eq_add_neg, add_comm a b, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel_left (a b : R) : a - (a + b) = -b := by
  rw [← neg_sub, add_sub_cancel_left]
```

- (a + b) − a = b: after commuting and regrouping, a + (−a) cancels.
- a − (a + b) = −b: `← neg_sub` writes the left side as −((a + b) − a), and the previous fact gives −b.

```lean
theorem add_sub_cancel (a b : R) : a + (b - a) = b := by
  rw [sub_eq_add_neg, add_comm b, ← add_assoc, add_neg_cancel, zero_add]

theorem sub_sub_self (a b : R) : a - (a - b) = b := by
  rw [sub_eq_add_neg, neg_sub, add_sub_cancel]
```

- a + (b − a) = b: the a and −a are brought together and cancel.
- a − (a − b) = b: `neg_sub` turns −(a − b) into b − a, and the previous fact finishes.

### Reflection, inverses and a square

```lean
/-- `y + y - x`, the reflection of `x` through `y`, is as far on one side of
`y` as `x` is on the other. -/
theorem reflect_sub (x y : R) : y + y - x - y = y - x := by
  rw [sub_eq_add_neg (y + y), sub_eq_add_neg _ y,
    sub_eq_add_neg y x]
  have regroup : y + y + -x + -y = (y + -x) + (y + -y) := by ac_rfl
  rw [regroup, add_neg_cancel y, add_zero]
```

(y + y − x) − y = y − x. The number y + y − x is x reflected through y.

- The `rw` turns the three subtractions into additions. Arguments such as `(y + y)` say which one to rewrite; `_` lets Lean fill in.
- `regroup` splits off y + (−y), which cancels.

```lean
/-- A number has at most one inverse. -/
theorem inv_unique {a b c : R} (hb : a * b = 1) (hc : a * c = 1) : b = c :=
  calc b = (a * c) * b := by rw [hc, one_mul]
    _ = c * (a * b) := by rw [mul_comm a c, mul_assoc]
    _ = c := by rw [hb, mul_comm, one_mul]
```

An element has at most one inverse: if ab = 1 and ac = 1 then b = c. The proof is a `calc` chain:

- b = (ac)b, because ac = 1 and 1 · b = b;
- (ac)b = c(ab), by commuting and regrouping;
- c(ab) = c, because ab = 1.

```lean
/-- `(a - b)² + 2ab = a² + b²`, written without numerals or powers. -/
theorem sub_mul_self_add (a b : R) :
    (a - b) * (a - b) + (a * b + a * b) = a * a + b * b := by
```

(a − b)² + (ab + ab) = a² + b². Squares are written as products and 2ab as ab + ab.

```lean
  -- Multiply out first, and only then move the minus signs outwards.
  simp only [sub_eq_add_neg, mul_add, add_mul]
  simp only [mul_neg, neg_mul, neg_neg, mul_comm b a]
```

- The first `simp only` replaces subtraction and multiplies out the brackets.
- The second moves the minus signs outside the products and writes `b * a` as `a * b`.

```lean
  have regroup :
      a * a + -(a * b) + (-(a * b) + b * b) + (a * b + a * b) =
        a * a + b * b + (-(a * b) + a * b) + (-(a * b) + a * b) := by ac_rfl
  rw [regroup, neg_add_cancel, add_zero, add_zero]
```

- The left side is now a² − ab − ab + b² + ab + ab. `regroup` rearranges it as a² + b² + (−ab + ab) + (−ab + ab).
- Each bracket is 0 by `neg_add_cancel`, and the two `add_zero` remove the zeros.

```lean
end CommRing

end FromScratch
```

Closes the two namespaces.
