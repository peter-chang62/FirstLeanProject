# The project in English

These pages explain the Lean proofs for a reader who knows mathematics but not Lean. Each page has a **Strategy** part, saying what a file is for and how its proofs go, and a **Line by line** part, which quotes the whole file and explains it. [Reading Lean](lean-primer.md) explains the syntax and tactics.

The pages for the geometry from axioms are not written yet.

## The overall strategy

The goal is the Pythagorean theorem, proved and checked by Lean. The project proves it in two ways: once with a library, and then three times from scratch.

**With a library.** Mathlib already has the real numbers and inner product spaces, so the theorem takes [a few lines](WithMathlib/Pythagorean.md). This shows the result but hides what it rests on.

**From scratch.** The `FromScratch/` package uses only what comes with Lean, and builds the foundations itself.

1. **State what numbers must do.** A [commutative ring](Algebra/CommRing.md) and an [ordered field](Algebra/OrderedField.md) are written down as lists of axioms, so that a theorem proved from them holds for every set of numbers satisfying them. The [integers](Algebra/Int.md) are a commutative ring, and the [rationals](Algebra/Rat.md) are an ordered field.
2. **Squared distances.** With [points as coordinate pairs](CoordinateGeometry/Point.md), the theorem for [squared distances](CoordinateGeometry/PythagoreanSq.md) is pure algebra. It needs no square roots and holds over any commutative ring.
3. **Lengths.** A length is a square root, and the rationals do not have enough of them. So the project builds [the real numbers](Reals/Definition.md) as [Cauchy sequences](Reals/Cauchy.md) of rationals, shows that they form an [ordered field](Reals/Inverse.md) with [square roots](Reals/Sqrt.md) and are [complete](Reals/Completeness.md), defines [distance](CoordinateGeometry/Distance.md), and gets the theorem [for lengths](CoordinateGeometry/PythagoreanDist.md).
4. **Geometry without coordinates.** In coordinates, what a right angle is has been built into the dot product. So the theorem is proved once more from axioms about points, lines, lengths and similar triangles, in the style of Birkhoff and SMSG.
5. **Are those axioms consistent?** A theorem from contradictory axioms would be worthless. So the last step shows that the coordinate plane over the constructed reals satisfies them.

## Pages, in reading order

| Page | Explains |
| --- | --- |
| [WithMathlib/Pythagorean](WithMathlib/Pythagorean.md) | The short proof using Mathlib |
| [CoordinateGeometry/Point](CoordinateGeometry/Point.md) | Points, dot product, squared distance |
| [CoordinateGeometry/PythagoreanSq](CoordinateGeometry/PythagoreanSq.md) | The theorem for squared distances |
| [Algebra/CommRing](Algebra/CommRing.md) | Commutative rings, which the two pages above rely on |
| [Algebra/Int](Algebra/Int.md) | The integers are a commutative ring |
| [Algebra/OrderedField](Algebra/OrderedField.md) | Ordered fields: order, signs, squares |
| [Algebra/Rat](Algebra/Rat.md) | The rationals are an ordered field |
| [Algebra/AbsoluteValue](Algebra/AbsoluteValue.md) | Absolute value and the triangle inequality |
| [Algebra/Reflection](Algebra/Reflection.md) | Reflections and positions on a line |
| [Reals/RatAbs](Reals/RatAbs.md) | Absolute value of a rational |
| [Reals/Cauchy](Reals/Cauchy.md) | Cauchy sequences of rationals, and when two are the same |
| [Reals/Definition](Reals/Definition.md) | The real numbers, as a commutative ring |
| [Reals/Order](Reals/Order.md) | Positive reals and the order |
| [Reals/Inverse](Reals/Inverse.md) | Inverses: the reals are an ordered field |
| [Reals/Approximation](Reals/Approximation.md) | How close the rationals come to the reals |
| [Reals/Sqrt](Reals/Sqrt.md) | Square roots |
| [Reals/Completeness](Reals/Completeness.md) | Every Cauchy sequence of reals has a limit |
| [CoordinateGeometry/Distance](CoordinateGeometry/Distance.md) | Distance in the real plane |
| [CoordinateGeometry/PythagoreanDist](CoordinateGeometry/PythagoreanDist.md) | The theorem for lengths |

Still to come: [AxiomaticGeometry/](../FromScratch/FromScratch/AxiomaticGeometry/). The tests have no pages.
