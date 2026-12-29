# Preparing the model: algebra and coordinates

Source: [Setup.lean](../../../FromScratch/FromScratch/AxiomaticGeometry/Model/Setup.lean)

## Strategy

Proving the axioms in [the model](../Model.md) is computation with coordinates, and much of it is checking polynomial identities. Done by hand, with one rewrite for each law used, this would be very long. Lean comes with an automatic prover, `grind`, that can do such algebra for any type it knows to be a commutative ring.

"Knows" means an instance of `grind`'s *own* notion of commutative ring, which is separate from [the project's](../../Algebra/CommRing.md). Most of this file builds that instance for [the reals](../../Reals/Definition.md), by handing over the laws already proved.

- **Only the ring.** `grind` also has a notion of field, but it requires 0⁻¹ = 0, which the project's [ordered fields](../../Algebra/OrderedField.md) do not promise. So inverses are invisible to `grind`, and the proofs deal with them separately.
- **Only here.** The instance is `scoped`: it is in force inside `namespace Model` and does not affect the rest of the project.

The file ends with three facts about coordinates, the *cross product* u × v = u.x v.y − u.y v.x, and **Lagrange's identity**

> (u · v)² + (u × v)² = (u · u)(v · v),

which [Model/Distance](Distance.md) uses for the triangle inequality.

## Line by line

[Reading Lean](../../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
What the model's proofs share: letting `grind` use the ring structure of the
reals, how coordinates subtract, and Lagrange's identity.

`grind` does the polynomial identities in the model, and nothing else. The
instance that allows it is scoped to `namespace Model`.

Builds on the points of `CoordinateGeometry/` and the reals.
-/
import FromScratch.CoordinateGeometry.Point
import FromScratch.Reals.Definition

namespace FromScratch

namespace Model
```

A comment, two imports (points, and the reals as a commutative ring), and two namespaces.

### The instance for `grind`

```lean
/-! ### Letting `grind` use the ring structure of the reals -/

private noncomputable def power (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => power x n * x
```

`power x n` is xⁿ, defined by cases on n: x⁰ = 1 and xⁿ⁺¹ = xⁿ · x. `grind`'s rings come with natural powers, and the reals had none yet. `private` keeps the name inside this file.

```lean
/-- The reals as one of `grind`'s commutative rings. Only the ring: `grind`'s
fields need `0⁻¹ = 0`, which `OrderedField` does not promise. -/
noncomputable scoped instance grindRing : Lean.Grind.CommRing Real where
```

`grindRing`: the reals are one of `grind`'s commutative rings (`Lean.Grind.CommRing`).

```lean
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  toSub := inferInstance
  natCast := ⟨fun n => Real.ofRat n⟩
  ofNat n := ⟨Real.ofRat (OfNat.ofNat n)⟩
  nsmul := ⟨fun n x => Real.ofRat n * x⟩
  npow := ⟨power⟩
  intCast := ⟨fun i => Real.ofRat i⟩
  zsmul := ⟨fun i x => Real.ofRat i * x⟩
```

The operations.

- `toAdd`, `toMul`, `toNeg`, `toSub := inferInstance`: use the addition, multiplication, negation and subtraction the reals already have.
- `natCast`, `intCast`, `ofNat`: what a natural number, an integer or a numeral such as 2 means as a real. All three go through `Real.ofRat`, the copy of a rational among the reals.
- `nsmul`, `zsmul`: n · x, for a natural number or integer n, is the real n times x.
- `npow`: powers are the `power` above.

```lean
  add_zero := CommRing.add_zero
  add_comm := CommRing.add_comm
  add_assoc := CommRing.add_assoc
  mul_assoc := CommRing.mul_assoc
  mul_one a := (CommRing.mul_comm a 1).trans (CommRing.one_mul a)
  one_mul := CommRing.one_mul
  left_distrib := CommRing.mul_add
  right_distrib := CommRing.add_mul
  zero_mul := CommRing.zero_mul
  mul_zero := CommRing.mul_zero
  mul_comm := CommRing.mul_comm
  pow_zero _ := rfl
  pow_succ _ _ := rfl
```

The ring laws. Each points to the law already proved for [commutative rings](../../Algebra/CommRing.md). `mul_one` is not among those laws, so it is made from two that are: `mul_comm` turns a · 1 into 1 · a, and `.trans` chains that with `one_mul`. The two power laws hold by the definition of `power` (`rfl`).

```lean
  ofNat_succ n := by
    show Real.ofRat ((n + 1 : Nat) : Rat) = Real.ofRat (n : Rat) + Real.ofRat 1
    rw [← Real.ofRat_add, Rat.natCast_add]
    rfl
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := CommRing.neg_add_cancel
  sub_eq_add_neg := CommRing.sub_eq_add_neg
  neg_zsmul i a := by
    show Real.ofRat ((-i : Int) : Rat) * a = -(Real.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, Real.ofRat_neg, CommRing.neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg i := by
    show Real.ofRat ((-i : Int) : Rat) = -Real.ofRat (i : Rat)
    rw [Rat.intCast_neg, Real.ofRat_neg]
```

The remaining laws. `neg_add_cancel` and `sub_eq_add_neg`, about negation and subtraction, are already proved. The others say that numerals and integer multiples behave.

- `ofNat_succ`: the numeral n + 1 is the numeral n plus 1. `show` spells both out as reals coming from rationals, and `ofRat_add` puts the sum back together.
- `neg_zsmul`, `intCast_neg`: a minus sign on the integer can be taken outside.
- The lines with `rfl` hold by how things were just defined.

### Coordinates

```lean
/-! ### Coordinates -/

theorem sub_x (A B : Point Real) : (A - B).x = A.x - B.x := rfl

theorem sub_y (A B : Point Real) : (A - B).y = A.y - B.y := rfl

theorem point_ext {A B : Point Real} (hx : A.x = B.x) (hy : A.y = B.y) :
    A = B := by
  cases A
  cases B
  subst hx hy
  rfl
```

- `sub_x`, `sub_y`: the coordinates of A − B are the differences of the coordinates. This is the definition, so `rfl`.
- `point_ext`: two points with the same x and the same y are equal. `cases` opens each point into its two coordinates, `subst` identifies them, and the two sides are then the same.

```lean
/-- The signed area of the parallelogram on `u` and `v`. -/
def cross (u v : Point Real) : Real := u.x * v.y - u.y * v.x
```

`cross u v`: the signed area of the parallelogram on u and v. It is 0 when u and v are parallel.

```lean
/-- Lagrange's identity: `(u · v)² + (u × v)² = |u|² |v|²`. -/
theorem lagrange (u v : Point Real) :
    dot u v * dot u v + cross u v * cross u v = dot u u * dot v v := by
  simp only [dot, cross]
  grind

end Model

end FromScratch
```

`lagrange`: Lagrange's identity. `simp only [dot, cross]` writes both products out in coordinates, leaving a polynomial identity in four numbers, which `grind` checks. The last lines close the namespaces.
