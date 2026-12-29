# Follow-up: name the proof files after the theorem

The user asked that every file holding a Pythagorean proof have "pythagorean" in its name. Two did not.

## Changes

- `CoordinateGeometry/SquaredDistance.lean` renamed to [PythagoreanSq.lean](../../FromScratch/FromScratch/CoordinateGeometry/PythagoreanSq.lean), after its only theorem. Contents unchanged.
- `pythagorean_dist` moved to a new [PythagoreanDist.lean](../../FromScratch/FromScratch/CoordinateGeometry/PythagoreanDist.lean). [Distance.lean](../../FromScratch/FromScratch/CoordinateGeometry/Distance.lean) keeps `dist` and its lemmas, which the model uses, so it keeps its name. It now imports `Point.lean` instead of the squared-distance theorem.
- Imports, READMEs, `CLAUDE.md`, the roadmap and the topic records for 004 and 007 point at the new names. Numbered phase files and the S8 specification keep the old ones.

No statement changed, and the tests that pin them are untouched apart from their imports. This was not a roadmap session, and no separate review agent was run.
