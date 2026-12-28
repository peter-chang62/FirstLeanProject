# Implementation: S8, reorganize for readability

The plan is the [roadmap's S8 section](../ROADMAP.md#s8-reorganize-for-readability), approved by the user beforehand.

## Commits

In order, each one building:

1. `Name the from-scratch folders by subject`: `git mv` of every file, imports, and the rename to `pythagorean_axiomatic`.
2. `Split the long files by topic`.
3. `Arrange the tests by subject`.
4. `Move the Mathlib proof into WithMathlib/ and name subjects in comments`, with the package rename to `Pythagoras`.
5. `Add READMEs and point the docs at the new layout`.

The splits and the test regrouping were done by scripts that cut exact line ranges, so no proof was retyped. Comparing the lines of each old file with those of the new ones showed differences only in headers, `private`, `scoped` and one heading.

## Not done

`CLAUDE.md` still describes the old layout. Claude Code's auto mode blocked the command that would have edited it, giving no reason, so it waits for the user's approval.

## Choices the specification left open or got slightly wrong

- `Model.grindRing` is `scoped` in `namespace Model`, the first of the two options offered.
- `sub_x`, `sub_y`, `point_ext` and `dist_ne_zero` lost `private`. The specification also listed `arms_ne_zero` and `dot_arm`, but splitting by section headings leaves all their uses in `Model/Angles.lean`, so they stay private.
- `Algebra/AbsoluteValue.lean` holds `abs` and every lemma about it, including those that sat under other headings. `neg_le_neg` and `le_of_mul_self_le` do not mention `abs` and stayed in `OrderedField.lean`.
- The theorem `dist_reflect_double` went to `AxiomaticGeometry/Pythagorean.lean` with the foot of the altitude, its only user.

## Gate results

Run after `lake clean` in `FromScratch/`.

| Gate | Result |
| --- | --- |
| G1 `lake build --wfail`, `lake test` | pass |
| G2 no `require`, no `import Mathlib` | pass |
| G3 no `sorry`, `axiom`, `native_decide`; axiom checks | pass: the words appear only in section headings, and every axiom check moved over |
| G4 `globs` | pass: a temporary `sorry` in an unimported file made the build fail |
| G5 headline statements restated | pass |
| Statements unchanged | 369 declarations before, 373 after: none removed or changed, and the four added are the helpers that lost `private` |
| Root `lake build`, `lake test`, checking `WithMathlib/PythagoreanTest.lean` | pass; `lake exe runLinter Pythagorean` also passes |
| No `grind` or `omega` in `Algebra/`, `Point.lean`, `SquaredDistance.lean` | pass |
| Relative links in READMEs, roadmap, `CLAUDE.md` | pass, 207 links |

The tests have the same 155 top-level commands before and after.

The statement listing came from a script kept outside the repository. It imports every module and prints each declaration that is not private with its type, its instance and `noncomputable` flags, and for definitions that are not proofs, the body. Before comparing, the one public rename is applied, and the module part of private names is dropped.
