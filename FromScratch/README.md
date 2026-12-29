# The Pythagorean theorem from scratch

Three proofs in Lean 4 that use only the library that comes with Lean: no Mathlib, no dependencies at all. The [root README](../README.md) says what each theorem states.

## The name twice

This folder, `FromScratch/`, is a Lake package: it has its own `lakefile.toml` and `lean-toolchain`, so it builds on its own. Inside it, `FromScratch/` is the library, and Lean's module names start with the library's folder, as in `import FromScratch.Reals.Cauchy`. Beside it, `Tests/` is a second library. `FromScratch.lean` and `Tests.lean` are their empty root modules.

## Folders

| Folder | Holds | Uses |
| --- | --- | --- |
| [Algebra/](FromScratch/Algebra/) | Our own `CommRing` and `OrderedField`, facts that follow from them, and `Int` and `Rat` as examples | nothing |
| [Reals/](FromScratch/Reals/) | The reals as Cauchy sequences of rationals: an ordered field with square roots, and complete | `Algebra/` |
| [CoordinateGeometry/](FromScratch/CoordinateGeometry/) | Points, `pythagorean_sq` over any commutative ring, and `pythagorean_dist` for lengths | `Algebra/`; `Distance.lean` and `PythagoreanDist.lean` also `Reals/` |
| [AxiomaticGeometry/](FromScratch/AxiomaticGeometry/) | Axioms without coordinates and `pythagorean_axiomatic`; `Model.lean` and `Model/` show the axioms hold in the coordinate plane | `Algebra/`; the model also `Reals/` and `CoordinateGeometry/` |
| [Tests/](Tests/) | One file for each folder above: the headline statements restated, examples, and axiom checks | what it tests |

So the theorem from the axioms depends on neither coordinates nor the reals, and holds for lengths in any ordered field.

## Files, in reading order

Each file starts with a comment saying what it holds and what it builds on.

| Folder | Files |
| --- | --- |
| `Algebra/` | `CommRing`, `Int`, `OrderedField`, `Rat`, `AbsoluteValue`, `Reflection` |
| `Reals/` | `RatAbs`, `Cauchy`, `Definition`, `Order`, `Inverse`, `Approximation`, `Sqrt`, `Completeness` |
| `CoordinateGeometry/` | `Point`, `PythagoreanSq`, `Distance`, `PythagoreanDist` |
| `AxiomaticGeometry/` | `Axioms`, `Basics`, `Supplement`, `RightAngle`, `Pythagorean` |
| `AxiomaticGeometry/Model` | `Model/Setup`, `Model/Distance`, `Model/Lines`, `Model/Angles`, then `Model` itself |

## Build

```bash
lake build --wfail    # everything, tests included; any warning, `sorry` too, fails
lake test
```

Every `.lean` file under the two libraries is built, imported or not.
