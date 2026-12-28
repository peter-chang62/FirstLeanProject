# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

A small Lean 4 project: the Pythagorean theorem proved twice. The root package uses Mathlib. `FromScratch/` is a separate package that uses only the library bundled with Lean, and is built up over several sessions.

**Before starting non-trivial work, read [docs/README.md](docs/README.md)**, the index of past code sessions.

For the Mathlib-free proof, [docs/ROADMAP.md](docs/ROADMAP.md) is the master plan: read it before starting, and update it before finishing.

## Commands

```bash
lake exe cache get                    # fetch prebuilt Mathlib; run first on a fresh clone
lake build                            # the proof
lake test                             # tests
lake env lean PythagoreanTest.lean    # check one file (build its imports first)
lake exe runLinter Pythagorean        # lint a module
```

The Mathlib-free package has its own build, so run these inside `FromScratch/`; the root commands do not check it:

```bash
cd FromScratch
lake build --wfail                    # library and tests; any warning (including `sorry`) fails
lake test                             # tests
lake env lean Tests/Level1.lean       # check one file (build its imports first)
```

There is no way to run a single test: tests are `example`s and `#guard_msgs` blocks checked at compile time, so the smallest unit is a file.

## Architecture

`PythagoreanTest.lean` → `Pythagorean.lean` → Mathlib: the proof and its tests. `lakefile.toml` names `PythagoreanTest` as the test driver. There is no executable.

`FromScratch/`: `Tests/` → `FromScratch/Real/` (the reals as Cauchy sequences, an `OrderedField`, with `sqrt`, `dist`, `pythagorean_dist` and completeness, `Real.complete`) → `FromScratch/Level1/` (squared distance, `pythagorean_sq`) and `FromScratch/Algebra/` (our own `CommRing` and `OrderedField`, with `Int` and `Rat` instances); `Level1/` also uses `Algebra/`. `Tests/` also covers `FromScratch/Level3/` (geometry axioms without coordinates and `pythagorean_synthetic`, which use only `Algebra/`; `Model.lean` satisfies the axioms on the real plane as `coordinatePlane`, so it uses `Real/` too). Both libraries use `globs`, so every `.lean` file in them is built, imported or not. It takes no dependencies; [docs/ROADMAP.md](docs/ROADMAP.md) has its gates and proof style.

`scratch/` is the user's scratch folder. Leave it alone, even if its contents look wrong or broken. Git ignores it and no library includes it, so `lake build` and `lake test` never check it; nothing tracked may import from it.

## Things to know

- The Mathlib `rev` in `lakefile.toml` is the tag matching `lean-toolchain`. Change both together, along with `FromScratch/lean-toolchain`.
- CI (`.github/workflows/lean_action_ci.yml`) uses `leanprover/lean-action`. It builds only the root package, not `FromScratch/`.
- In tests, `norm_num`/`simp` can rewrite `dist !₂[a, b] !₂[c, d]` into a distance between single coordinates. Use `rw [dist_sq_plane ..]` (in `PythagoreanTest.lean`) before simplifying.
- The "consider adding `module`" build warnings are expected.

## Session documentation

Document each code session in `docs/`, following the layout and naming rules in [docs/README.md](docs/README.md). Work goes plan → implementation → review, often for several rounds, and each phase gets recorded. Skip trivial sessions, such as adding a comment line.

## Model delegation (Opus only)

If you are an Opus model, delegate all menial subtasks to agents running the latest Sonnet model (currently Sonnet 5.6, `claude-sonnet-5-6`). You are the instructor and orchestrator, and you write the final markdown documentation yourself. This keeps the docs readable and detailed enough for the next session, while saving tokens.
