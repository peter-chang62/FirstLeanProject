# 02 Review of the roadmap

My own review, not an independent one. "Major" means blocking or high.

## Round 1: two high findings, both fixed

1. **High.** The interfaces had no subtraction, division or `<`, so the target statements did not compile. Adding them generically is also wrong: on `Rat`, Lean keeps its own minus, and generic lemmas then fail to rewrite (reproduced). Fix: they are now fields of the interfaces.
2. **High.** The gates could pass with a weakened target: the Level 3 axioms were only prose and nothing pinned any statement. Fix: full Lean specifications, plus gate G5.

Smaller fixes made at the same time: the model's zero-length-arm condition; `grind` needing an adapter on our own interface; `globs` on the test library; `lake test` no longer assumed to take `--wfail`; Level 2 counts as complete only after S5.

## Round 2: no blocking or high findings

Checked, by compiling where possible (nothing written to disk):
- The roadmap's Lean blocks compile; the only `sorry` warnings are the three target theorems.
- `CommRing Int` and `OrderedField Rat` can be built from Lean's own lemmas.
- On rationals, the Level 1 theorem applies, `0` and `1` match Lean's own, and the planned tests pass.
- Level 3's proof route re-traced against the written axioms, on paper.

Two smaller gaps fixed: G1 now says why tests are covered; S3 gained the Archimedean gate.

**Not verified:** no theorem is proved in Lean yet. The Level 2 construction and the Level 3 model have only been reasoned through.
