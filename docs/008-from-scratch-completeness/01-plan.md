# 01 Plan (approved): S5: completeness

## Context

S5 of [docs/ROADMAP.md](../ROADMAP.md), the last session of Level 2. S1–S4 built the reals and proved `pythagorean_dist`. The gate: every Cauchy sequence of reals (tolerances `ofRat ε`, `ε > 0`) has a real limit. Without it the construction is not shown to be the real numbers.

## Target statements

```lean
def Real.IsCauchySeq (u : Nat → Real) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → abs (u m - u n) < ofRat ε

def Real.TendsTo (u : Nat → Real) (x : Real) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → abs (u n - x) < ofRat ε

theorem Real.complete {u : Nat → Real} (hu : IsCauchySeq u) : ∃ x, TendsTo u x
```

## Design

Paths are inside `FromScratch/`. No `require`, `sorry`, `axiom` or `native_decide`.

- **`Algebra/OrderedField.lean`** (no `grind`/`omega`): general facts on `<` and `abs`, including the triangle inequality, which S6 can reuse.
- **`Real/Field.lean`**: pull the body of `exists_rat_near` out as a lemma: the terms `ofRat (a.seq n)` get within any `ofRat ε` of `mk a`. The statement of `exists_rat_near` does not change.
- **`Real/Complete.lean`** (new): `ofRat_abs`, the two definitions, `tendsTo_mk`, `complete`, and `tendsTo_unique`. The last is not required by the gate, but shows that `TendsTo` is not something every number satisfies.
- **Proof of `complete`:** choose a rational `qₙ` within `1/(n+1)` of `u n`; `q` is Cauchy by the triangle inequality with `ε/3` each; `u` tends to `mk q`, as `|u n − mk q| ≤ |u n − qₙ| + |qₙ − mk q|`.

## Tests (`Tests/Level2.lean`)

- `complete` restated with both definitions written out, so weakening either breaks the build (G5).
- The limit meets every positive real tolerance, so rational tolerances lose nothing.
- `1/(n+1)` tends to `0`; rationals tend to `√2`, so they have a Cauchy sequence with no rational limit.
- The alternating sequence is not Cauchy; the constant `1` does not tend to `0`.
- Axiom checks for the new headline results (G3).

## Review and records

Gates G1–G5, then G6 by a fresh read-only agent with a neutral brief. Then this folder, the [index](../README.md), the [roadmap](../ROADMAP.md) and `CLAUDE.md`.
