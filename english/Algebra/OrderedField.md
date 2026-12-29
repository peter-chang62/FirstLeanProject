# Ordered fields

Source: [OrderedField.lean](../../FromScratch/FromScratch/Algebra/OrderedField.lean)

## Strategy

Lengths need more than a ring: they need an order, and division. This file states what an ordered field is and derives what later files use about order, signs and squares. The rationals satisfy the axioms ([Rat.lean](Rat.md)), the project's real numbers are later shown to satisfy them, and the [geometry from axioms](../AxiomaticGeometry/Axioms.md) measures its lengths in an arbitrary ordered field.

**The interface** is a [commutative ring](CommRing.md) with inverses, division, ≤ and <, and ten more axioms: 0 ≠ 1, inverses of non-zero elements, a total order, and compatibility of the order with addition and multiplication. Nothing is said about what 0⁻¹ is.

**Main results:**

- Squares are non-negative, and a non-negative number has at most one non-negative square root.
- A field has no zero divisors.
- The usual rules for combining < and ≤, and for signs of sums, products and inverses.
- For non-negative b, a² ≤ b² implies a ≤ b.

**Recurring ideas.** Order facts come from two axioms: "adding the same number preserves ≤" and "a product of non-negatives is non-negative". A strict inequality a < b means a ≤ b and a ≠ b, so proving one takes two parts. Many proofs split into cases by totality: either 0 ≤ a or a ≤ 0.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

### The interface

```lean
/-
Ordered fields, built without Mathlib: the interface, and what follows from it
about order, signs and squares. The absolute value is in `AbsoluteValue.lean`.

Builds on `CommRing.lean`.
-/
import FromScratch.Algebra.CommRing

namespace FromScratch
```

A comment describing the file, the import of commutative rings, and the namespace.

```lean
/-- An ordered field. Division and `<` are fields of their own, so that
instances keep the ones their type already has. -/
class OrderedField (F : Type) extends CommRing F, Inv F, Div F, LE F, LT F where
```

An ordered field is a commutative ring (`extends CommRing F`) that also has an inverse `a⁻¹`, a division, and the relations ≤ and <.

```lean
  zero_ne_one : (0 : F) ≠ 1
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * a⁻¹ = 1
  div_eq_mul_inv : ∀ a b : F, a / b = a * b⁻¹
```

The field axioms: 0 ≠ 1; a · a⁻¹ = 1 when a ≠ 0; and a / b = a · b⁻¹.

```lean
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ a b c : F, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : F, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  lt_iff : ∀ a b : F, a < b ↔ a ≤ b ∧ a ≠ b
```

The order axioms: ≤ is reflexive, transitive, antisymmetric and total, and a < b means a ≤ b and a ≠ b.

```lean
  add_le_add_left : ∀ a b : F, a ≤ b → ∀ c, c + a ≤ c + b
  mul_nonneg : ∀ a b : F, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
```

How order meets arithmetic: a ≤ b implies c + a ≤ c + b, and a product of two non-negative numbers is non-negative.

```lean
/-! ### Facts that follow from the interface -/

namespace OrderedField

variable {F : Type} [OrderedField F]
```

A section heading, the namespace for the facts below, and the standing assumption that F is an ordered field.

### Signs and squares

```lean
/-- The negative of a number at or below zero is at or above zero. -/
theorem neg_nonneg_of_nonpos {a : F} (h : a ≤ 0) : 0 ≤ -a := by
  have h' := add_le_add_left a 0 h (-a)
  rwa [CommRing.neg_add_cancel, CommRing.add_zero] at h'
```

If a ≤ 0 then 0 ≤ −a.

- `add_le_add_left a 0 h (-a)` adds −a to both sides of a ≤ 0: (−a) + a ≤ (−a) + 0.
- Simplifying both sides gives 0 ≤ −a.

```lean
theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_left 0 b hb a
  rw [CommRing.add_zero] at h
  exact le_trans 0 a (a + b) ha h
```

A sum of non-negative numbers is non-negative. Adding a to 0 ≤ b gives a + 0 ≤ a + b, that is a ≤ a + b. Then 0 ≤ a ≤ a + b, by transitivity.

```lean
/-- A square is never negative. -/
theorem mul_self_nonneg (a : F) : 0 ≤ a * a := by
  cases le_total 0 a with
  | inl h => exact mul_nonneg a a h h
  | inr h =>
    have h' := neg_nonneg_of_nonpos h
    have square := mul_nonneg (-a) (-a) h' h'
    rwa [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg] at square
```

A square is non-negative. `cases le_total 0 a` splits:

- if 0 ≤ a (`inl`), then a · a ≥ 0 as a product of non-negatives;
- if a ≤ 0 (`inr`), then −a ≥ 0, so (−a)(−a) ≥ 0, and the three rewrites show that (−a)(−a) = a · a.

```lean
/-- Two non-negative numbers that add up to zero are both zero. -/
theorem add_eq_zero_of_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have below : a ≤ a + b := by
    have step := add_le_add_left 0 b hb a
    rwa [CommRing.add_zero] at step
  rw [h] at below
  have a_zero : a = 0 := le_antisymm a 0 below ha
  rw [a_zero, CommRing.zero_add] at h
  exact ⟨a_zero, h⟩
```

If a, b ≥ 0 and a + b = 0, then both are 0.

- `below`: a ≤ a + b, obtained as in `add_nonneg`.
- Since a + b = 0, this says a ≤ 0. With 0 ≤ a, antisymmetry gives a = 0.
- Then a + b = 0 reads 0 + b = 0, so b = 0. `⟨a_zero, h⟩` returns both.

```lean
/-- A field has no zero divisors. -/
theorem eq_zero_of_mul_eq_zero {a b : F} (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  calc b = (a * a⁻¹) * b := by rw [mul_inv_cancel a ha, CommRing.one_mul]
    _ = a⁻¹ * (a * b) := by rw [CommRing.mul_comm a a⁻¹, CommRing.mul_assoc]
    _ = 0 := by rw [h, CommRing.mul_zero]
```

If a ≠ 0 and a · b = 0 then b = 0. The chain is b = (a · a⁻¹) b = a⁻¹ (a · b) = 0.

```lean
/-- A number has at most one non-negative square root. -/
theorem mul_self_inj {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a = b * b) :
    a = b := by
```

If a, b ≥ 0 and a² = b² then a = b.

```lean
  -- `(a + b) (a - b) = a² - b²`, which is zero.
  have product : (a + b) * (a - b) = 0 := by
    have expand : (a + b) * (a - b) = a * a - b * b := by
      simp only [CommRing.sub_eq_add_neg, CommRing.mul_add, CommRing.add_mul,
        CommRing.mul_neg, CommRing.neg_add, CommRing.mul_comm b a]
      have regroup : a * a + a * b + (-(a * b) + -(b * b)) =
          a * a + -(b * b) + (a * b + -(a * b)) := by ac_rfl
      rw [regroup, CommRing.add_neg_cancel, CommRing.add_zero]
    rw [expand, h, CommRing.sub_self]
```

First step: (a + b)(a − b) = 0.

- `expand` proves (a + b)(a − b) = a² − b²: multiply out, then regroup so that ab + (−(ab)) cancels.
- The last line of the block rewrites with it, then with a² = b², and gets b² − b² = 0.

```lean
  apply Classical.byContradiction
  intro differ
  -- Otherwise `a - b` is not zero, so `a + b` is, and then both are zero.
  have gap : a - b ≠ 0 := fun e => differ (CommRing.eq_of_sub_eq_zero e)
  rw [CommRing.mul_comm] at product
  have sum := eq_zero_of_mul_eq_zero gap product
  have both := add_eq_zero_of_nonneg ha hb sum
  exact differ (by rw [both.1, both.2])
```

Second step, by contradiction.

- `apply Classical.byContradiction` and `intro differ`: assume a ≠ b and derive something false.
- `gap`: then a − b ≠ 0.
- Since (a − b)(a + b) = 0 (the product, commuted), `eq_zero_of_mul_eq_zero` gives a + b = 0.
- Both a and b are non-negative, so both are 0 (`both.1` and `both.2`). Then a = b, contradicting `differ`.

### Strict inequalities

```lean
/-! ### Strict inequalities -/

theorem lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h := (lt_iff b c).mp hbc
  refine (lt_iff a c).mpr ⟨le_trans a b c hab h.1, fun e => ?_⟩
  -- If `a = c` then `b` is squeezed onto `c`.
  rw [e] at hab
  exact h.2 (le_antisymm b c h.1 hab)
```

If a ≤ b and b < c then a < c.

- `h` unpacks b < c into b ≤ c and b ≠ c.
- `refine (lt_iff a c).mpr ⟨..., fun e => ?_⟩`: to show a < c, give a ≤ c (by transitivity) and show that a = c is impossible.
- If a = c, then `hab` reads c ≤ b. With b ≤ c this gives b = c, which is excluded.

```lean
theorem lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have h := (lt_iff a b).mp hab
  refine (lt_iff a c).mpr ⟨le_trans a b c h.1 hbc, fun e => ?_⟩
  rw [← e] at hbc
  exact h.2 (le_antisymm a b h.1 hbc)
```

If a < b and b ≤ c then a < c. The mirror image: if a = c, then b ≤ a, so a = b.

```lean
theorem lt_trans {a b c : F} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt ((lt_iff a b).mp hab).1 hbc
```

Transitivity of <, from the first of the two mixed rules (`.1` takes the ≤ part of a < b).

```lean
theorem add_le_add {a b c d : F} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  have h1 := add_le_add_left a b hab c
  rw [CommRing.add_comm c a, CommRing.add_comm c b] at h1
  exact le_trans _ _ _ h1 (add_le_add_left c d hcd b)
```

Inequalities can be added: a ≤ b and c ≤ d give a + c ≤ b + d. First a + c ≤ b + c, then b + c ≤ b + d, then transitivity.

```lean
theorem add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) :
    a + c < b + d := by
  have hab' := (lt_iff a b).mp hab
  have hcd' := (lt_iff c d).mp hcd
  -- Adding `a` to `c < d` keeps it strict, because `a` can be cancelled.
  have strict : a + c < a + d :=
    (lt_iff _ _).mpr ⟨add_le_add_left c d hcd'.1 a,
      fun e => hcd'.2 (CommRing.add_left_cancel e)⟩
  exact lt_of_lt_of_le strict (add_le_add hab'.1 (le_refl d))
```

The same for <.

- `strict`: a + c < a + d. The ≤ part is the axiom. They are not equal, because cancelling a would give c = d.
- Then a + d ≤ b + d, and the mixed rule finishes.

### Negation

```lean
/-! ### Negation -/

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h' := add_le_add_left a b h (-a + -b)
  have left : -a + -b + a = -b := by
    rw [CommRing.add_comm (-a), CommRing.add_assoc, CommRing.neg_add_cancel,
      CommRing.add_zero]
  have right : -a + -b + b = -a := by
    rw [CommRing.add_assoc, CommRing.neg_add_cancel, CommRing.add_zero]
  rwa [left, right] at h'
```

Negation reverses the order: a ≤ b gives −b ≤ −a.

- Add (−a) + (−b) to both sides of a ≤ b.
- `left` and `right` simplify the two sides to −b and −a.

### Positive numbers

```lean
/-! ### Positive numbers -/

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b := ((lt_iff a b).mp h).1

theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := ((lt_iff a b).mp h).2

theorem lt_irrefl (a : F) : ¬ a < a := fun h => ne_of_lt h rfl
```

From a < b follow a ≤ b and a ≠ b, the two halves of `lt_iff`. Also, a < a is impossible, because it would require a ≠ a.

```lean
theorem zero_lt_one : (0 : F) < 1 := by
  have h := mul_self_nonneg (1 : F)
  rw [CommRing.one_mul] at h
  exact (lt_iff _ _).mpr ⟨h, zero_ne_one⟩
```

0 < 1. First 0 ≤ 1 · 1 = 1, as a square; and 0 ≠ 1 is an axiom.

```lean
theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add ha hb
  rwa [CommRing.zero_add] at h

theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine (lt_iff _ _).mpr ⟨mul_nonneg a b (le_of_lt ha) (le_of_lt hb), fun e => ?_⟩
  have b_zero := eq_zero_of_mul_eq_zero (Ne.symm (ne_of_lt ha)) e.symm
  exact ne_of_lt hb b_zero.symm
```

- `add_pos`: adding 0 < a and 0 < b gives 0 + 0 < a + b.
- `mul_pos`: the product is ≥ 0. If it were 0, then since a ≠ 0, b would be 0, contradicting 0 < b.

```lean
theorem neg_pos_of_neg {a : F} (h : a < 0) : 0 < -a :=
  (lt_iff _ _).mpr ⟨neg_nonneg_of_nonpos (le_of_lt h), fun e =>
    ne_of_lt h (by rw [← CommRing.neg_neg a, ← e, CommRing.neg_zero])⟩

theorem mul_self_pos {a : F} (h : a ≠ 0) : 0 < a * a :=
  (lt_iff _ _).mpr ⟨mul_self_nonneg a, fun e => h (eq_zero_of_mul_eq_zero h e.symm)⟩
```

- `neg_pos_of_neg`: a < 0 gives 0 < −a. That 0 ≤ −a was shown above; and if −a = 0 then a = −(−a) = 0.
- `mul_self_pos`: if a ≠ 0 then 0 < a². The square is ≥ 0, and it is not 0 because there are no zero divisors.

```lean
theorem mul_right_cancel {a b c : F} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have undo : ∀ x : F, x * c * c⁻¹ = x := fun x => by
    rw [CommRing.mul_assoc, mul_inv_cancel c hc, CommRing.mul_comm, CommRing.one_mul]
  rw [← undo a, ← undo b, h]
```

A non-zero factor can be cancelled on the right. `undo` says x · c · c⁻¹ = x. Writing a as a · c · c⁻¹ and b likewise, the hypothesis a · c = b · c makes the two sides the same.

```lean
/-- A non-zero number or its negative is positive. -/
theorem pos_or_neg_pos {a : F} (h : a ≠ 0) : 0 < a ∨ 0 < -a := by
  cases le_total 0 a with
  | inl ha => exact Or.inl ((lt_iff _ _).mpr ⟨ha, Ne.symm h⟩)
  | inr ha =>
    refine Or.inr ((lt_iff _ _).mpr ⟨neg_nonneg_of_nonpos ha, fun e => h ?_⟩)
    rw [← CommRing.neg_neg a, ← e, CommRing.neg_zero]
```

If a ≠ 0, then a > 0 or −a > 0. If 0 ≤ a, the first holds. If a ≤ 0, then 0 ≤ −a, and −a = 0 would force a = 0, so the second holds.

```lean
/-- If a product and its first factor are positive, so is the second. -/
theorem pos_of_mul_pos_left {a b : F} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  have b_ne : b ≠ 0 := fun e => by
    rw [e, CommRing.mul_zero] at hab
    exact lt_irrefl 0 hab
```

If a > 0 and ab > 0 then b > 0. First, b ≠ 0: if b = 0 then ab = 0, and 0 < 0 is impossible.

```lean
  cases pos_or_neg_pos b_ne with
  | inl h => exact h
  | inr h =>
    -- Otherwise the product and its negative would both be positive.
    have negated := mul_pos ha h
    rw [CommRing.mul_neg] at negated
    have both := add_pos hab negated
    rw [CommRing.add_neg_cancel] at both
    exact absurd both (lt_irrefl 0)
```

Then b > 0 or −b > 0. In the second case a(−b) = −(ab) > 0, so ab + (−(ab)) > 0, that is 0 > 0. `absurd` turns this contradiction into whatever was wanted.

```lean
theorem inv_pos {a : F} (ha : 0 < a) : 0 < a⁻¹ := by
  apply pos_of_mul_pos_left ha
  rw [mul_inv_cancel a (Ne.symm (ne_of_lt ha))]
  exact zero_lt_one
```

If a > 0 then a⁻¹ > 0. By the previous result it is enough that a · a⁻¹ > 0, and a · a⁻¹ = 1.

```lean
/-- Only zero is its own negative. -/
theorem add_self_eq_zero {a : F} (h : a + a = 0) : a = 0 := by
  cases le_total 0 a with
  | inl ha => exact (add_eq_zero_of_nonneg ha ha h).1
  | inr ha =>
    have ha' := neg_nonneg_of_nonpos ha
    have h' : -a + -a = 0 := by rw [← CommRing.neg_add, h, CommRing.neg_zero]
    rw [← CommRing.neg_neg a, (add_eq_zero_of_nonneg ha' ha' h').1, CommRing.neg_zero]
```

If a + a = 0 then a = 0. If a ≥ 0, this is two non-negative numbers adding to 0. If a ≤ 0, apply the same to −a, since (−a) + (−a) = −(a + a) = 0.

### Squares and signs

```lean
/-! ### Squares and signs -/

/-- If `a² ≤ b²` and `b` is not negative, then `a ≤ b`. -/
theorem le_of_mul_self_le {a b : F} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  cases le_total a b with
  | inl hab => exact hab
```

If b ≥ 0 and a² ≤ b² then a ≤ b. If a ≤ b there is nothing to do. Otherwise b ≤ a, and the aim is to show that then a = b.

```lean
  | inr hba =>
    -- If `b ≤ a` then `b² ≤ b a ≤ a²`, so the two squares are equal.
    have ha : 0 ≤ a := le_trans 0 b a hb hba
```

Comment, and `ha`: since 0 ≤ b ≤ a, also 0 ≤ a.

```lean
    have scale : ∀ c : F, 0 ≤ c → c * b ≤ c * a := fun c hc => by
      have gap : 0 ≤ a + -b := by
        have step := add_le_add_left b a hba (-b)
        rwa [CommRing.neg_add_cancel, CommRing.add_comm] at step
      have step := add_le_add_left 0 _ (mul_nonneg c (a + -b) hc gap) (c * b)
      rwa [CommRing.add_zero, ← CommRing.mul_add, CommRing.add_comm a,
        ← CommRing.add_assoc, CommRing.add_neg_cancel, CommRing.zero_add] at step
```

`scale`: for every c ≥ 0, c · b ≤ c · a.

- `gap`: a + (−b) ≥ 0, got by adding −b to b ≤ a.
- So c · (a + (−b)) ≥ 0. Adding c · b to both sides, and simplifying the right side to c · a, gives the claim.

```lean
    have low : b * b ≤ a * b := by
      rw [CommRing.mul_comm a b]
      exact scale b hb
    have same : a * a = b * b :=
      le_antisymm _ _ h (le_trans _ _ _ low (scale a ha))
    rw [mul_self_inj ha hb same]
    exact le_refl b
```

- `low`: b² ≤ ab, which is `scale` with c = b.
- `same`: a² = b². One direction is the hypothesis. For the other, b² ≤ ab ≤ a² (`scale` with c = a).
- By `mul_self_inj`, a = b. The goal becomes b ≤ b.

```lean
end OrderedField

end FromScratch
```

Closes the two namespaces.
