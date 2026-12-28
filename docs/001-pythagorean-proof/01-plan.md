# Plan (2026-12-27)

## Request

"Write me a Lean 4 proof for the Pythagorean theorem. Install Mathlib if needed. Write unit tests."

## Starting point

- Lean and Lake 4.37.1 installed; no dependencies.
- `Main.lean` printed `{hello}`, which no file defined, so `lake build` could not succeed.

## Approved approach

1. Add Mathlib at tag `v4.37.1`, matching the toolchain.
2. Put the theorem in a new `Pythagorean.lean` library, proved by expanding the squared norm.
3. Put compile-time tests in `PythagoreanTest.lean` and set it as `testDriver`.
4. Keep the proof out of `Untitled.lean`.

## Change requested by the user

The first draft added `def hello` to `Untitled/Basic.lean`. The user rejected that: it is a scratch file, to be left alone even if broken. The `Main.lean` problem was then to be reported, not fixed.
