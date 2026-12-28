/-
Square roots of reals. The root of `x` is a sequence of non-negative rationals
whose squares close in on the terms of the sequence for `x`. No completeness is
needed: such a sequence is already Cauchy.

Builds on `Inverse.lean`.
-/
import FromScratch.Reals.Inverse

namespace FromScratch

/-! ### Rational approximations -/

/-- Among the multiples of a step `h`, there is a last one whose square is at
most `c`, provided some multiple has a larger square. -/
theorem exists_last_multiple {c h : Rat} (hc : 0 ≤ c) (N : Nat)
    (past : c < (N * h) * (N * h)) :
    ∃ m : Nat, (m * h) * (m * h) ≤ c ∧ c < (m * h + h) * (m * h + h) := by
  induction N with
  | zero =>
    have zero : ((0 : Nat) : Rat) * h = 0 := Rat.zero_mul h
    rw [zero, Rat.zero_mul] at past
    grind
  | succ N ih =>
    by_cases below : c < (N * h) * (N * h)
    · exact ih below
    · have next : ((N + 1 : Nat) : Rat) * h = N * h + h := by
        push_cast
        grind
      rw [next] at past
      exact ⟨N, Rat.not_lt.mp below, past⟩

/-- A non-negative rational has rational approximate square roots, as good as
we like. -/
theorem exists_rat_sq_near {c ε : Rat} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ s : Rat, 0 ≤ s ∧ (s * s - c).abs ≤ ε := by
  -- A step `h = 1 / (k + 1)` with `h (2 c + 3) ≤ ε`.
  have bound : (0 : Rat) < 2 * c + 3 := by grind
  have tolerance : 0 < ε / (2 * c + 3) := by
    rw [Rat.div_def]
    exact Rat.mul_pos hε (Rat.inv_pos.mpr bound)
  obtain ⟨k, hk⟩ := reciprocal_tendsZero _ tolerance
  have small := hk k (Nat.le_refl k)
  have hpos := reciprocal_pos k
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hpos)] at small
  have cancel : reciprocal k * ((k : Rat) + 1) = 1 := by
    have : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
    exact Rat.div_mul_cancel (by grind)
  generalize reciprocal k = h at small hpos cancel
  have step_bound : h * (2 * c + 3) ≤ ε := by
    have := Rat.mul_lt_mul_of_pos_right small bound
    have e : ε / (2 * c + 3) * (2 * c + 3) = ε := Rat.div_mul_cancel (by grind)
    grind
  have h_le_one : h ≤ 1 := by
    have : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
    have := Rat.mul_le_mul_of_nonneg_left (a := 1) (b := (k : Rat) + 1)
      (by grind) (Rat.le_of_lt hpos)
    grind
  -- Some multiple of `h` is past `c + 1`, so its square is past `c`.
  have past : ∃ N : Nat, c < (N * h) * (N * h) := by
    refine ⟨(c.ceil.toNat + 1) * (k + 1), ?_⟩
    have ceil_nonneg : (0 : Int) ≤ c.ceil := by
      have : (0 : Rat) ≤ (c.ceil : Rat) := Rat.le_trans hc Rat.le_ceil
      exact_mod_cast this
    have large : c ≤ (c.ceil.toNat : Rat) := by
      have e : (c.ceil.toNat : Int) = c.ceil := Int.toNat_of_nonneg ceil_nonneg
      have e' : (c.ceil.toNat : Rat) = (c.ceil : Rat) := by exact_mod_cast e
      rw [e']
      exact Rat.le_ceil
    have value : (((c.ceil.toNat + 1) * (k + 1) : Nat) : Rat) * h =
        (c.ceil.toNat : Rat) + 1 := by
      push_cast
      grind
    rw [value]
    have one_le : (1 : Rat) ≤ (c.ceil.toNat : Rat) + 1 := by grind
    have square := Rat.mul_le_mul_of_nonneg_left one_le
      (c := (c.ceil.toNat : Rat) + 1) (by grind)
    grind
  obtain ⟨N, hN⟩ := past
  obtain ⟨m, low, high⟩ := exists_last_multiple hc N hN
  have m_nonneg : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
  have s_nonneg : 0 ≤ (m : Rat) * h := Rat.mul_nonneg m_nonneg (Rat.le_of_lt hpos)
  generalize (m : Rat) * h = s at low high s_nonneg
  refine ⟨s, s_nonneg, ?_⟩
  have s_le : s ≤ c + 1 := by
    apply Classical.byContradiction
    intro big
    have larger : c + 1 ≤ s := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left larger s_nonneg
    have h2 := Rat.mul_le_mul_of_nonneg_right larger (c := c + 1) (by grind)
    have h3 := Rat.mul_le_mul_of_nonneg_left (a := 1) (b := c + 1) (c := c + 1)
      (by grind) (by grind)
    grind
  -- `(s + h)² - s² = h (2 s + h) ≤ h (2 c + 3) ≤ ε`.
  have gap : h * (2 * s + h) ≤ h * (2 * c + 3) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hpos)
  have nonpos : s * s - c ≤ 0 := by grind
  rw [Rat.abs_of_nonpos nonpos]
  grind

theorem IsCauchy.max_zero {f : Nat → Rat} (hf : IsCauchy f) :
    IsCauchy (fun n => max (f n) 0) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  have h1 := Rat.abs_max_zero_sub_le (f m) (f n)
  have h2 := hN m n hm hn
  grind

/-- Non-negative terms whose squares follow a Cauchy sequence are Cauchy
themselves, because `|a - b|² ≤ |a² - b²|` when `a, b ≥ 0`. -/
theorem IsCauchy.of_sq_near {s c : Nat → Rat} (hc : IsCauchy c)
    (hs : ∀ n, 0 ≤ s n) (near : TendsZero (fun n => s n * s n - c n)) :
    IsCauchy s := by
  intro ε hε
  have third : 0 < ε * ε / 3 := by
    have := Rat.mul_pos hε hε
    grind
  obtain ⟨N, hN⟩ := hc (ε * ε / 3) third
  obtain ⟨M, hM⟩ := near (ε * ε / 3) third
  refine ⟨max N M, fun m n hm hn => ?_⟩
  -- The squares of the two terms are within `ε²` of each other.
  have h1 := Rat.bounds_of_abs_lt (hN m n (by omega) (by omega))
  have h2 := Rat.bounds_of_abs_lt (hM m (by omega))
  have h3 := Rat.bounds_of_abs_lt (hM n (by omega))
  have hm0 := hs m
  have hn0 := hs n
  -- So the terms are within `ε`: otherwise their squares are too far apart.
  have apart : ∀ x y : Rat, 0 ≤ y → ε ≤ x - y → ε * ε ≤ x * x - y * y := by
    intro x y hy gap
    have h4 := Rat.mul_le_mul_of_nonneg_left gap (Rat.le_of_lt hε)
    have h5 := Rat.mul_le_mul_of_nonneg_right (a := ε) (b := x + y) (c := x - y)
      (by grind) (by grind)
    grind
  apply Classical.byContradiction
  intro far
  unfold Rat.abs at far
  split at far
  · have := apart (s m) (s n) hn0 (by grind)
    grind
  · have := apart (s n) (s m) hm0 (by grind)
    grind

namespace Real

/-! ### Square roots -/

/-- Every non-negative real has a non-negative square root. -/
theorem exists_sqrt {x : Real} : 0 ≤ x → ∃ y, 0 ≤ y ∧ y * y = x := by
  refine Quotient.inductionOn x fun a hx => ?_
  -- The `n`-th term squares to within `1 / (n + 1)` of `max (a n) 0`.
  have approx : ∀ n, ∃ s : Rat, 0 ≤ s ∧
      (s * s - max (a.seq n) 0).abs ≤ reciprocal n := by
    intro n
    have nonneg : 0 ≤ max (a.seq n) 0 := by
      have cut : max (a.seq n) 0 = if a.seq n ≤ 0 then 0 else a.seq n := rfl
      rw [cut]
      split <;> grind
    exact exists_rat_sq_near nonneg (reciprocal_pos n)
  let s : Nat → Rat := fun n => Classical.choose (approx n)
  have s_nonneg : ∀ n, 0 ≤ s n := fun n => (Classical.choose_spec (approx n)).1
  have near : TendsZero (fun n => s n * s n - max (a.seq n) 0) := by
    intro ε hε
    obtain ⟨N, hN⟩ := reciprocal_tendsZero ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (s n * s n - max (a.seq n) 0).abs ≤ reciprocal n :=
      (Classical.choose_spec (approx n)).2
    have h2 := hN n hn
    rw [Rat.abs_of_nonneg (Rat.le_of_lt (reciprocal_pos n))] at h2
    grind
  -- As `x ≥ 0`, cutting off the negative terms changes less and less.
  have cut_off : TendsZero (fun n => max (a.seq n) 0 - a.seq n) := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_neg_lt_of_nonneg hx hε
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    have cut : max (a.seq n) 0 = if a.seq n ≤ 0 then 0 else a.seq n := rfl
    show (max (a.seq n) 0 - a.seq n).abs < ε
    rw [cut]
    unfold Rat.abs
    split <;> split <;> grind
  let b : CauSeq := ⟨s, IsCauchy.of_sq_near a.isCauchy.max_zero s_nonneg near⟩
  have square : CauSeq.Equiv (b.mul b) a := by
    have e : (fun n => (b.mul b).seq n - a.seq n) =
        (fun n => (s n * s n - max (a.seq n) 0) +
          (max (a.seq n) 0 - a.seq n)) :=
      funext fun n => by
        show s n * s n - a.seq n = _
        grind
    unfold CauSeq.Equiv
    rw [e]
    exact TendsZero.add near cut_off
  exact ⟨mk b, mk_nonneg s_nonneg, sound square⟩

/-- The non-negative square root, and `0` for a negative number. -/
noncomputable def sqrt (x : Real) : Real :=
  open Classical in
  if h : 0 ≤ x then Classical.choose (exists_sqrt h) else 0

theorem sqrt_nonneg (x : Real) : 0 ≤ sqrt x := by
  unfold sqrt
  split
  · next h => exact (Classical.choose_spec (exists_sqrt h)).1
  · exact le_refl 0

theorem sqrt_mul_sqrt {x : Real} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  have e : sqrt x = Classical.choose (exists_sqrt hx) := dite_eq_left hx
  rw [e]
  exact (Classical.choose_spec (exists_sqrt hx)).2

/-- `sqrt x` is the only non-negative number whose square is `x`. -/
theorem sqrt_unique {x y : Real} (hy : 0 ≤ y) (h : y * y = x) : sqrt x = y := by
  have hx : 0 ≤ x := by
    rw [← h]
    exact OrderedField.mul_self_nonneg y
  refine OrderedField.mul_self_inj (sqrt_nonneg x) hy ?_
  rw [sqrt_mul_sqrt hx, h]

theorem sqrt_of_nonpos {x : Real} (hx : x ≤ 0) : sqrt x = 0 := by
  by_cases h : 0 ≤ x
  · have zero : x = 0 := le_antisymm hx h
    exact sqrt_unique (le_refl 0) (by rw [zero, CommRing.mul_zero])
  · exact dite_eq_right h

end Real

end FromScratch
