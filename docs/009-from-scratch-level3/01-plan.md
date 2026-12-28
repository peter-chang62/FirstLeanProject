# 01 Plan

Approved by the user before any code was written.

## Context

[docs/ROADMAP.md](../ROADMAP.md) S1–S5 are done. S6 adds a Birkhoff/SMSG-style geometry (points, lines, lengths in an ordered field, similar triangles, no coordinates) and proves `pythagorean_synthetic` from it, with no Mathlib. Level 3 stays incomplete until S7 builds a model.

The roadmap's axiom block and theorem statement are used **unchanged**. The proof is a shorter version of the roadmap's route.

## Files

| File | Change |
| --- | --- |
| `FromScratch/FromScratch/Algebra/OrderedField.lean` | New general lemmas (no `grind`/`omega`) |
| `FromScratch/FromScratch/Algebra/CommRing.lean` | `Std.Associative`/`Std.Commutative` for `*`, so `ac_rfl` can reorder products; small identities if needed |
| `FromScratch/FromScratch/Level3/Axioms.lean` | New: `Geometry`, `Geometry.RightAngle`, exactly as in the roadmap; imports only `Algebra/` |
| `FromScratch/FromScratch/Level3/Pythagorean.lean` | New: helper lemmas and `pythagorean_synthetic`; imports `Axioms` and `Algebra/` only |
| `FromScratch/Tests/Level3.lean` | New tests |
| `docs/009-from-scratch-level3/` | Session record (plan, implementation, review, README) |
| `docs/ROADMAP.md`, `docs/README.md`, `CLAUDE.md` | Status, next session (S7), change log, index, `Level3/` in Architecture |

The `lakefile.toml` globs pick up the new files automatically.

**No `grind` bridge.** The roadmap suggests one only if hand algebra gets heavy. This route needs very little algebra, so hand lemmas avoid writing numeral/power instances for `Lean.Grind.CommRing` and avoid any `inv_zero` change to the interface.

## Lemmas to add to `Algebra/`

`mul_pos`, `pos_of_mul_pos_left`, `pos_or_neg_pos` (for `a ≠ 0`), `zero_lt_one`, `inv_pos`, `add_self_eq_zero`, `abs_mul_of_nonneg`, `abs_add_self`, `abs_pos`. Reuse the existing `add_lt_add`, `neg_le_neg`, `abs_neg`, `abs_sub_comm`, `eq_zero_of_abs_eq_zero`, `eq_zero_of_mul_eq_zero`, `CommRing.sub_sub_sub_cancel`, `CommRing.neg_sub`.

## Proof

`On P l` means `∃ s, pt l s = P`. The *reflection* of `pt l x` through `pt l y` is `pt l (y+y−x)`.

1. **Basics:** `pt l` is injective; `A ≠ B → 0 < dist A B`; on a ray there is a point at any positive distance; `angle_ray` for either arm.
2. **Right angle arms are not collinear** (`RightAngle A C B`, `A ≠ C` ⇒ `A` is not on line `CB`): otherwise `angle_ray` and SAS with k = 1 force a point to equal its reflection. This gives `A ≠ B`, so `c > 0`.
3. **Supplements of congruent angles are congruent:** Hilbert's three-SAS argument, after moving the primed points to matching distances. Assumes the third arm point is off the line, which rules out degenerate cases.
4. **Right-angle transfer:** if `∠XYZ ≅ ∠ACB`, `ACB` is right and `Z` is off line `XY`, then `∠ZYX ≅ ∠ZYX'` (`X'` = reflection). Follows from 3 and `angle_swap`; also gives `RightAngle B C A`.
5. **Foot lemma:** with `k = AC/AB`, let `D = pt m (α + k²(β−α))` on line `AB` (`A = pt m α`, `B = pt m β`). SAS gives `CD = k·CB` and `∠ADC ≅ ∠ACB`, so by 4 the angle at `D` is right.
6. Apply 5 again with `A`, `B` swapped, giving `E`. Both `CD` and `CE` equal `ab/c`.
7. **`E = D`:** suppose not. Reflect `C` through `D` to `C'`. By 4 the angle `CDE` is right, so SAS gives `EC' = EC = CD`, hence `CC' = CE + EC'`. `triangle_eq` puts `E` on line `CD`, so `C` is on line `AB`, contradicting 2.
8. **Finish:** `D = E` gives `α + k²(β−α) = β + k'²(α−β)`, so `k² + k'² = 1`. Multiply by `c²`: `b² + a² = c²`.

Step 8 replaces the roadmap's pair of absolute-value equations, and step 7 replaces its "E is halfway" argument. Both go in the change log as a proof-route change.

## Tests (`Tests/Level3.lean`)

- Restate `pythagorean_synthetic` as an `example` (G5), with `RightAngle` pinned by `Iff.rfl`.
- Pin the axioms by building `Geometry.mk` from hypotheses written out in full, so adding, removing or changing a field breaks the build.
- `#guard_msgs` + `#print axioms` on the theorem (G3).

## Verification

In `FromScratch/`:

```bash
lake build --wfail
lake test
```

Also search for `require`, `import Mathlib`, `sorry`, `native_decide`, `axiom` declarations, and `grind`/`omega` in `Algebra/`; confirm `Level3/` imports nothing outside `Algebra/` and `Level3/`.

**G6 review:** a fresh general-purpose agent (not a fork, same model), read-only, with a neutral brief: the roadmap S6 section, the gates and the changed files. Fix and re-check until no blocking or high findings remain; ask you after three unsuccessful rounds.

Nothing is committed unless you ask.
