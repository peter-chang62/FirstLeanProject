# The integers are a commutative ring

Source: [Int.lean](../../FromScratch/FromScratch/Algebra/Int.lean)

## Strategy

A list of axioms is only worth something if something satisfies it. This file shows that the integers satisfy the [commutative ring](CommRing.md) axioms. Each axiom is a fact that Lean's own library already proves for integers, so the file just points to them. As a result, everything proved about commutative rings holds for the integers.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax used here.

```lean
/-
The integers are a commutative ring, so the interface can be satisfied.

Builds on `CommRing.lean`.
-/
import FromScratch.Algebra.CommRing

namespace FromScratch
```

A comment describing the file, the import of commutative rings, and the namespace.

```lean
instance : CommRing Int where
```

`instance : CommRing Int where` says "the integers are a commutative ring, as follows". The addition, multiplication and other operations are the ones `Int` already has, so only the nine axioms must be supplied.

```lean
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add
```

Each line gives one axiom the name of its proof in Lean's library. For example `add_assoc := Int.add_assoc` proves associativity of addition. The library calls (−a) + a = 0 `Int.add_left_neg`.

```lean
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg

end FromScratch
```

- `Int.sub_eq_add_neg` proves a − b = a + (−b), but expects a and b to be worked out from the context. `fun _ _ =>` accepts the two inputs that the axiom passes and ignores them.
- The last line closes the namespace.
