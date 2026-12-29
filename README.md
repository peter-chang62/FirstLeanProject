# The Pythagorean theorem in Lean 4

The same theorem proved with Mathlib, and then three more ways without it.

## What is proved

| Theorem | Says | Where |
| --- | --- | --- |
| `pythagorean` | In any real inner product space, if the legs at `C` are orthogonal then `dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2`. The short proof, using Mathlib. | [WithMathlib/Pythagorean.lean](WithMathlib/Pythagorean.lean) |
| `pythagorean_sq` | For points with coordinates in any commutative ring, the same equation for squared distances. | [PythagoreanSq.lean](FromScratch/FromScratch/CoordinateGeometry/PythagoreanSq.lean) |
| `pythagorean_dist` | For lengths in the coordinate plane, over real numbers built here from the rationals. | [PythagoreanDist.lean](FromScratch/FromScratch/CoordinateGeometry/PythagoreanDist.lean) |
| `pythagorean_axiomatic` | In any plane geometry satisfying axioms with no coordinates (points, lines, lengths, similar triangles). | [Pythagorean.lean](FromScratch/FromScratch/AxiomaticGeometry/Pythagorean.lean) |

The last three use only the library that comes with Lean. The axioms do not contradict each other: the coordinate plane satisfies them ([Model.lean](FromScratch/FromScratch/AxiomaticGeometry/Model.lean)).

No proof uses `sorry` or an axiom beyond Lean's usual `propext`, `Classical.choice` and `Quot.sound`. The tests check this.

## Folders

| Folder | Holds |
| --- | --- |
| [WithMathlib/](WithMathlib/) | The proof with Mathlib and its tests |
| [FromScratch/](FromScratch/README.md) | A separate package with the three proofs without Mathlib |
| [FromScratch/FromScratch/Algebra/](FromScratch/FromScratch/Algebra/) | Our own commutative rings and ordered fields |
| [FromScratch/FromScratch/Reals/](FromScratch/FromScratch/Reals/) | The real numbers, as Cauchy sequences of rationals |
| [FromScratch/FromScratch/CoordinateGeometry/](FromScratch/FromScratch/CoordinateGeometry/) | Points with coordinates, squared distance and distance |
| [FromScratch/FromScratch/AxiomaticGeometry/](FromScratch/FromScratch/AxiomaticGeometry/) | Geometry from axioms, and the model of the axioms |
| [FromScratch/Tests/](FromScratch/Tests/) | Tests, one file for each of the four folders above |
| [english/](english/README.md) | The proofs explained in English, line by line, for readers who know math but not Lean. The geometry from axioms is not covered yet. |
| [docs/](docs/README.md) | Working records of how the project was built. Not needed to read the proofs. |

## Where to start reading

1. [WithMathlib/Pythagorean.lean](WithMathlib/Pythagorean.lean): the theorem in a few lines, when a library does the groundwork.
2. [CoordinateGeometry/Point.lean](FromScratch/FromScratch/CoordinateGeometry/Point.lean), then [PythagoreanSq.lean](FromScratch/FromScratch/CoordinateGeometry/PythagoreanSq.lean): the shortest complete proof from scratch. It needs only [CommRing.lean](FromScratch/FromScratch/Algebra/CommRing.lean).
3. [AxiomaticGeometry/Axioms.lean](FromScratch/FromScratch/AxiomaticGeometry/Axioms.lean), then [Pythagorean.lean](FromScratch/FromScratch/AxiomaticGeometry/Pythagorean.lean): what is assumed, and how the theorem follows. The lemmas it needs are in `Basics.lean`, `Supplement.lean` and `RightAngle.lean`.
4. The reals, in this order: `Cauchy`, `Definition`, `Order`, `Inverse`, `Approximation`, `Sqrt`, then [CoordinateGeometry/Distance.lean](FromScratch/FromScratch/CoordinateGeometry/Distance.lean) and [PythagoreanDist.lean](FromScratch/FromScratch/CoordinateGeometry/PythagoreanDist.lean). `Completeness` shows that the construction gives the whole real line.
5. [AxiomaticGeometry/Model.lean](FromScratch/FromScratch/AxiomaticGeometry/Model.lean): the axioms hold in the coordinate plane.

## Build

You need [elan](https://github.com/leanprover/elan), which installs the Lean version named in `lean-toolchain`.

The proof with Mathlib, from this folder:

```bash
lake exe cache get    # fetch prebuilt Mathlib, once
lake build
lake test
```

The proofs from scratch, which take no dependencies, from `FromScratch/`:

```bash
cd FromScratch
lake build --wfail
lake test
```

Tests are checked while compiling: if a test stops holding, the build fails.
