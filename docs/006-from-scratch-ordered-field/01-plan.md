# 01 Plan (approved): S3: the reals as an ordered field

## Context

Session S3 of [docs/ROADMAP.md](../ROADMAP.md). S2 gave `CommRing Real` (Cauchy sequences of rationals modulo "difference tends to 0"). S4 (square roots, Level 2 theorem) and S5 (completeness) need order and inverses, so this session builds `OrderedField Real` against the existing interface in `FromScratch/Algebra/OrderedField.lean`. The interface and `CommRing Real` do not change.

Paths below are inside `FromScratch/`.

## Design

**`FromScratch/Real/Order.lean`** (new, imports `Basic`)
- `CauSeq.Positive a`: some rational `δ > 0` with `δ ≤ a.seq n` from some `N` on. Show it respects `CauSeq.Equiv`, and lift it to `Real.Pos`.
- Four facts about `Pos`: closed under `+` and `×`; `¬ Pos 0`; and `Pos x ∨ x = 0 ∨ Pos (-x)`.
- The last one rests on the key lemma: a Cauchy sequence that does not tend to zero is eventually at least `δ` away from zero, with one fixed sign.
- `x < y := Pos (y - x)` and `x ≤ y := x < y ∨ x = y`. The order laws follow from the four facts and ring algebra.

**`FromScratch/Real/Field.lean`** (new, imports `Order`, `Algebra.OrderedField`)
- For `a` not tending to zero, the termwise reciprocals are Cauchy (using the key lemma and `IsCauchy`), so every `x ≠ 0` has a `y` with `x * y = 1`.
- `x⁻¹` is `0` if `x = 0`, else that `y` by `Classical.choose`. This avoids proving that termwise inversion is well defined on the quotient; inverses are unique anyway. `x / y := x * y⁻¹`.
- `instance : OrderedField Real`, reusing the existing `CommRing Real` as its parent so there is only one ring structure.
- The results the gates ask for:

```lean
theorem Real.inv_zero : (0 : Real)⁻¹ = 0
theorem Real.ofRat_lt (p q : Rat) : ofRat p < ofRat q ↔ p < q
theorem Real.ofRat_le (p q : Rat) : ofRat p ≤ ofRat q ↔ p ≤ q
theorem Real.exists_rat_near (x : Real) {ε : Rat} (hε : 0 < ε) :
    ∃ q : Rat, abs (x - ofRat q) < ofRat ε          -- `FromScratch.abs`
theorem Real.exists_rat_pos_lt {x : Real} (hx : 0 < x) :
    ∃ ε : Rat, 0 < ε ∧ ofRat ε < x                  -- Archimedean
```

- Also `ofRat_inv` and `ofRat_div` (beyond the gates, a few lines each), so `ofRat` is known to preserve all the field operations.

Reuse: `abs_mul_lt_half`, `div_two_mul_pos`, `IsCauchy.bounded`, `TendsZero.of_eq_zero` (`Real/Cauchy.lean`); `Real.sound`, `Real.mk_congr`, the `ofRat_*` lemmas (`Real/Basic.lean`); `Rat.abs_add_le`, `Rat.abs_mul` (`Real/RatAbs.lean`); the `CommRing.*` lemmas (`Algebra/CommRing.lean`).

No changes to `Algebra/` or `Level1/`. No `require`, `sorry`, `axiom` or `native_decide`. `grind`/`omega` are allowed in `Real/`.

## Tests (`Tests/Level2.lean`)

- `OrderedField Real` exists, and its `toCommRing` is `Real.instCommRing` by `rfl`.
- Each theorem above restated as an `example` (G5), with a `#guard_msgs` + `#print axioms` check, including the instance (G3).
- Non-vacuity: `0 < 1`, `¬ (1 : Real) < 0`, `(ofRat 2)⁻¹ = ofRat (1/2)`, and the sequence `1/(n+1)` (every term positive) is **not** a positive real.

## Review and records

1. Gates G1–G5, then G6: a fresh read-only reviewer agent on the same model, with a neutral brief (roadmap S3, the gates, the changed files). Fix and re-review until no blocking or high findings; ask you after three rounds.
2. `docs/006-from-scratch-ordered-field/`: `README.md`, `01-plan.md`, implementation and review phase files; add the row to `docs/README.md`.
3. `docs/ROADMAP.md`: status table, Next session → S4, replace the S3 text with source links while keeping its gates, and change log if anything departs from the plan.
4. `CLAUDE.md`: the architecture line says `Real/` is "a `CommRing` so far"; update it.

No commit unless you ask.

## Verification

In `FromScratch/`:

```bash
lake build --wfail
lake test
```

Plus: searches showing no `require`, `import Mathlib`, `sorry`, `axiom` or `native_decide`; and a `git diff --stat` confirming `Algebra/`, `Level1/` and `scratch/` are untouched.
