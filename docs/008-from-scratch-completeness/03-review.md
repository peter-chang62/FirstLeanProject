# 03 Review, round 1

A fresh agent on the author's model, read-only, briefed with the roadmap sections, the gates and the changed files.

**No blocking, high or medium findings.**

## Checked

- `IsCauchySeq` and `TendsTo` are the usual definitions, and `abs`, `<`, `-` and `≤` in them are the expected ones. `complete` matches the gate and is not empty.
- A probe showed that a Cauchy hypothesis with real tolerances implies `IsCauchySeq`. With the test that the limit meets every real tolerance, rational tolerances lose nothing.
- The statement of `exists_rat_near` is unchanged.
- G1–G5 pass, also on a clean copy built from scratch.

## Findings

| # | Severity | Finding |
| --- | --- | --- |
| 1 | low | `OrderedField.abs_of_nonneg` and `abs_of_nonpos` were restated among the headline statements in the tests, but had no axiom check. |

## Not verified

That weakening a definition breaks the restated `complete` was checked by reading it, not by changing the code.
