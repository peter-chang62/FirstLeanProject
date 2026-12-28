# Review: S8 (G6), round 1

A fresh general-purpose agent reviewed the commits after `8de8768`, read-only, with a brief that pointed at the roadmap's S8 section, the gates and the changed files. It regenerated the statement listings itself from exports of the old and new trees.

**Result: 0 blocking, 1 high, 0 medium, 4 low.** No definition, axiom or theorem was found wrong, empty, weakened or lost. All other gates and S8 requirements were confirmed.

| # | Severity | Finding | Outcome |
| --- | --- | --- | --- |
| 1 | high | `CLAUDE.md` was not updated: it names files that moved or no longer exist, so later sessions would be misled | **Open**, waiting for the user's approval |
| 2 | low | The 010 topic README said a `scoped` instance works only inside `namespace Model`; `open FromScratch.Model` activates it too | Fixed |
| 3 | low | `Reflection.lean`'s header named the wrong users and left out one lemma; four headers left an imported `Algebra/` file out of "Builds on" | Fixed |
| 4 | low | Two comments saying the same thing in `Tests/CoordinateGeometry.lean` | Fixed |
| 5 | low | `compare.py` (outside the repository) applied the rename to both listings | Fixed |

After the fixes, both packages build and test, and the statement comparison gives the same result. The reviewer has not re-checked the fixes yet: that happens once finding 1 is fixed.

## Proposed `CLAUDE.md` changes

Line 5, the second half of the paragraph:

```
A small Lean 4 project: the Pythagorean theorem, proved with Mathlib in the root package (sources in `WithMathlib/`), and three more ways in `FromScratch/`, a separate package that uses only the library bundled with Lean. [README.md](README.md) maps the theorems and folders.
```

The two "check one file" commands:

```
lake env lean WithMathlib/PythagoreanTest.lean    # check one file (build its imports first)
lake env lean Tests/Reals.lean        # check one file (build its imports first)
```

The two paragraphs under **Architecture** that describe the packages (the `scratch/` paragraph stays):

```
`WithMathlib/`: `PythagoreanTest.lean` → `Pythagorean.lean` → Mathlib: the proof and its tests. `lakefile.toml` points both libraries there with `srcDir`, so module names have no prefix, and names `PythagoreanTest` as the test driver. There is no executable.

`FromScratch/` (see [FromScratch/README.md](FromScratch/README.md)): folders under `FromScratch/FromScratch/` are named by subject.

- `Algebra/`: our own `CommRing` and `OrderedField`, the absolute value and reflections, with `Int` and `Rat` instances. Uses nothing else.
- `Reals/`: the reals as Cauchy sequences, an `OrderedField` with `sqrt` and completeness (`Real.complete`). Uses `Algebra/`.
- `CoordinateGeometry/`: `pythagorean_sq` (squared distance, any commutative ring) and `pythagorean_dist` (lengths). Uses `Algebra/`; `Distance.lean` also `Reals/`.
- `AxiomaticGeometry/`: geometry axioms without coordinates and `pythagorean_axiomatic`, which use only `Algebra/`. `Model.lean` and `Model/` satisfy the axioms on the real plane as `coordinatePlane`, so they use `Reals/` and `CoordinateGeometry/` too.

`Tests/` has one file for each of the four folders. Both libraries use `globs`, so every `.lean` file in them is built, imported or not. It takes no dependencies; [docs/ROADMAP.md](docs/ROADMAP.md) has its gates and proof style.
```

In **Things to know**, `(in \`PythagoreanTest.lean\`)` becomes `(in \`WithMathlib/PythagoreanTest.lean\`)`.
