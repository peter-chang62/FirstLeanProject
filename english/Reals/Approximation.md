# How close the rationals come

Source: [Approximation.lean](../../FromScratch/FromScratch/Reals/Approximation.lean)

## Strategy

Now that the reals are an [ordered field](Inverse.md), they have an [absolute value](../Algebra/AbsoluteValue.md), and one can ask how close a rational comes to a real.

1. The terms of a sequence, seen as reals, get close to the real the sequence stands for.
2. So there are rationals as close as we like to every real.
3. Below every positive real there is a positive rational. This is the Archimedean property.

All tolerances ε here are rationals. By the third fact nothing is lost by that: any positive real tolerance has a positive rational below it.

These facts are used to prove [completeness](Completeness.md).

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here. Two absolute values appear: `abs` is the one of [ordered fields](../Algebra/AbsoluteValue.md), used on reals, and `.abs` is the [rational one](RatAbs.md).

```lean
/-
How close the rationals come to the reals: there are rationals as near as we
like to every real, and some between zero and every positive real.

Builds on `Inverse.lean`, which makes the reals an ordered field, and on
`Algebra/AbsoluteValue.lean`, which then gives them an absolute value.
-/
import FromScratch.Algebra.AbsoluteValue
import FromScratch.Reals.Inverse

namespace FromScratch
```

A comment describing the file, two imports (the absolute value, and inverses), and the namespace.

```lean
namespace Real

/-! ### How close the rationals come -/

/-- The terms of a sequence, seen as reals, get close to the real that the
sequence stands for. -/
theorem eventually_near_mk (a : CauSeq) {ε : Rat} (hε : 0 < ε) :
    ∃ N, ∀ m, N ≤ m → abs (mk a - ofRat (a.seq m)) < ofRat ε := by
  have half : 0 < ε / 2 := by grind
  obtain ⟨N, hN⟩ := a.isCauchy (ε / 2) half
  refine ⟨N, fun m hm => ?_⟩
```

`eventually_near_mk`: for the real x of a sequence a, and any ε > 0, there is an N with |x − a(m)| < ε for all m ≥ N.

- `half`: ε/2 > 0.
- N: from there on, the terms of a differ by less than ε/2.
- Fix m ≥ N.

```lean
  unfold abs
  split
  · refine ⟨ε / 2, half, N, fun n hn => ?_⟩
    have := Rat.bounds_of_abs_lt (hN n m hn hm)
    show ε / 2 ≤ ε + -(a.seq n + -a.seq m)
    grind
  · refine ⟨ε / 2, half, N, fun n hn => ?_⟩
    have := Rat.bounds_of_abs_lt (hN n m hn hm)
    show ε / 2 ≤ ε + - -(a.seq n + -a.seq m)
    grind
```

The goal |x − a(m)| < ε says that ε − |x − a(m)| is positive.

- `unfold abs` and `split` divide into the two cases of the absolute value: x − a(m) or its negative.
- In each case one has to show that the sequence for ε minus that value is [positive](Order.md): its terms are eventually at least some δ. The δ chosen is ε/2, from N on.
- The n-th term is ε − (a(n) − a(m)), or ε + (a(n) − a(m)). Since |a(n) − a(m)| < ε/2, both are at least ε/2.

```lean
/-- There are rationals as close as we like to every real. -/
theorem exists_rat_near (x : Real) {ε : Rat} (hε : 0 < ε) :
    ∃ q : Rat, abs (x - ofRat q) < ofRat ε := by
  refine Quotient.inductionOn x fun a => ?_
  -- A term far enough along the sequence will do.
  obtain ⟨N, hN⟩ := eventually_near_mk a hε
  exact ⟨a.seq N, hN N (Nat.le_refl N)⟩
```

For every real x and every ε > 0 there is a rational q with |x − q| < ε: take a term far enough along a sequence for x.

```lean
/-- The reals are Archimedean: no positive real is below every positive
rational. -/
theorem exists_rat_pos_lt {x : Real} (hx : 0 < x) :
    ∃ ε : Rat, 0 < ε ∧ ofRat ε < x := by
  revert hx
  refine Quotient.inductionOn x fun a hx => ?_
  obtain ⟨δ, hδ, N, hN⟩ := pos_iff.mp hx
  have half : 0 < δ / 2 := by grind
  refine ⟨δ / 2, half, δ / 2, half, N, fun n hn => ?_⟩
  have := hN n hn
  show δ / 2 ≤ a.seq n + -(δ / 2)
  grind

end Real

end FromScratch
```

For every real x > 0 there is a rational ε with 0 < ε < x.

- `revert hx` puts the assumption x > 0 back into the goal, so that it is restated for the sequence a too.
- x is positive, so a(n) ≥ δ from some N on.
- Take ε = δ/2. To show δ/2 < x, one shows that x − δ/2 is positive: its terms a(n) − δ/2 are at least δ/2 from N on.

The last lines close the namespaces.
