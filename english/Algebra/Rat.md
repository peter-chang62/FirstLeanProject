# The rationals are an ordered field

Source: [Rat.lean](../../FromScratch/FromScratch/Algebra/Rat.lean)

## Strategy

As [Int.lean](Int.md) does for rings, this file shows that the [ordered field](OrderedField.md) axioms are satisfied by something: the rational numbers. Each axiom is taken from Lean's own library. Besides serving as a check, the rationals are the raw material from which the project builds the real numbers.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax used here.

```lean
/-
The rationals are an ordered field, so the interface can be satisfied.

Builds on `OrderedField.lean`.
-/
import FromScratch.Algebra.OrderedField

namespace FromScratch
```

A comment describing the file, the import of ordered fields, and the namespace.

```lean
instance : OrderedField Rat where
```

"The rationals are an ordered field, as follows." The operations and the order are the ones `Rat` already has.

```lean
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  neg_add_cancel := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  sub_eq_add_neg := Rat.sub_eq_add_neg
```

The nine commutative ring axioms, each with the name of its proof in Lean's library.

```lean
  zero_ne_one := by decide
  mul_inv_cancel := Rat.mul_inv_cancel
  div_eq_mul_inv := Rat.div_def
```

- `zero_ne_one := by decide`: 0 ≠ 1 is checked by computing.
- `mul_inv_cancel`: a · a⁻¹ = 1 for a ≠ 0.
- `div_eq_mul_inv`: a / b = a · b⁻¹, which the library calls `Rat.div_def`.

```lean
  le_refl := fun _ => Rat.le_refl
  le_trans := fun _ _ _ => Rat.le_trans
  le_antisymm := fun _ _ => Rat.le_antisymm
  le_total := fun _ _ => Rat.le_total
  lt_iff := fun _ _ => Std.lt_iff_le_and_ne
```

The order axioms: reflexivity, transitivity, antisymmetry, totality, and the meaning of <. The `fun _ => ...` wrappers only adjust how the inputs are passed: the library's versions work them out themselves.

```lean
  add_le_add_left := fun _ _ h _ => Rat.add_le_add_left.mpr h
  mul_nonneg := fun _ _ => Rat.mul_nonneg

end FromScratch
```

- `add_le_add_left`: the library states this as an "if and only if", and `.mpr` picks the direction needed. `h` is the given a ≤ b.
- `mul_nonneg`: a product of non-negative numbers is non-negative.
- The last line closes the namespace.
