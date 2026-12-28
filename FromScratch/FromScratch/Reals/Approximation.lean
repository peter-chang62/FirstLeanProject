/-
How close the rationals come to the reals: there are rationals as near as we
like to every real, and some between zero and every positive real.

Builds on `Inverse.lean`, which makes the reals an ordered field, and on
`Algebra/AbsoluteValue.lean`, which then gives them an absolute value.
-/
import FromScratch.Algebra.AbsoluteValue
import FromScratch.Reals.Inverse

namespace FromScratch

namespace Real

/-! ### How close the rationals come -/

/-- The terms of a sequence, seen as reals, get close to the real that the
sequence stands for. -/
theorem eventually_near_mk (a : CauSeq) {ε : Rat} (hε : 0 < ε) :
    ∃ N, ∀ m, N ≤ m → abs (mk a - ofRat (a.seq m)) < ofRat ε := by
  have half : 0 < ε / 2 := by grind
  obtain ⟨N, hN⟩ := a.isCauchy (ε / 2) half
  refine ⟨N, fun m hm => ?_⟩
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

/-- There are rationals as close as we like to every real. -/
theorem exists_rat_near (x : Real) {ε : Rat} (hε : 0 < ε) :
    ∃ q : Rat, abs (x - ofRat q) < ofRat ε := by
  refine Quotient.inductionOn x fun a => ?_
  -- A term far enough along the sequence will do.
  obtain ⟨N, hN⟩ := eventually_near_mk a hε
  exact ⟨a.seq N, hN N (Nat.le_refl N)⟩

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
