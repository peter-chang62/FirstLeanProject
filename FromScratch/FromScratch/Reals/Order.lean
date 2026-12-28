/-
The order on the reals. A real is positive when the terms of its sequence are
eventually above some positive rational. Four facts about positivity (sums,
products, zero, and the three-way split) give the whole order.

Builds on `Definition.lean`.
-/
import FromScratch.Reals.Definition

namespace FromScratch

/-! ### Positive sequences -/

namespace CauSeq

/-- The terms of `a` eventually stay above a fixed positive rational. Asking
only that each term is positive is not enough: `1, 1/2, 1/3, …` is zero. -/
def Positive (a : CauSeq) : Prop :=
  ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n, N ≤ n → δ ≤ a.seq n

/-- Positivity depends only on the number that a sequence stands for. -/
theorem positive_of_equiv {a b : CauSeq} (h : Equiv a b) (ha : Positive a) :
    Positive b := by
  obtain ⟨δ, hδ, N, hN⟩ := ha
  have half : 0 < δ / 2 := by grind
  obtain ⟨M, hM⟩ := h (δ / 2) half
  refine ⟨δ / 2, half, max N M, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := Rat.bounds_of_abs_lt (hM n (by omega))
  grind

/-- A Cauchy sequence that does not tend to zero ends up on one side of zero,
a fixed distance away. -/
theorem positive_or_negative {a : CauSeq} (h : ¬ TendsZero a.seq) :
    Positive a ∨ Positive (neg a) := by
  -- Some tolerance `ε` is missed by terms arbitrarily far along.
  have missed : ∃ ε : Rat, 0 < ε ∧ ∀ N, ∃ n, N ≤ n ∧ ε ≤ (a.seq n).abs := by
    simpa only [TendsZero, Classical.not_forall, not_exists, Rat.not_lt,
      exists_prop] using h
  obtain ⟨ε, hε, often⟩ := missed
  have half : 0 < ε / 2 := by grind
  obtain ⟨N, hN⟩ := a.isCauchy (ε / 2) half
  obtain ⟨k, hk, big⟩ := often N
  -- Every term from `N` on is within `ε / 2` of `a k`, which is far from zero.
  by_cases sign : 0 ≤ a.seq k
  · rw [Rat.abs_of_nonneg sign] at big
    refine Or.inl ⟨ε / 2, half, N, fun n hn => ?_⟩
    have := Rat.bounds_of_abs_lt (hN n k hn hk)
    grind
  · have negative : a.seq k ≤ 0 := by grind
    rw [Rat.abs_of_nonpos negative] at big
    refine Or.inr ⟨ε / 2, half, N, fun n hn => ?_⟩
    have := Rat.bounds_of_abs_lt (hN n k hn hk)
    show ε / 2 ≤ -a.seq n
    grind

end CauSeq

namespace Real

/-! ### Positive reals -/

/-- A real is positive if any, and so every, sequence for it is. -/
def Pos : Real → Prop :=
  Quotient.lift (s := CauSeq.setoid) CauSeq.Positive fun _ _ h =>
    propext ⟨CauSeq.positive_of_equiv h,
      CauSeq.positive_of_equiv (CauSeq.equiv_symm h)⟩

theorem pos_add {x y : Real} : Pos x → Pos y → Pos (x + y) := by
  refine Quotient.inductionOn₂ x y fun a b ha hb => ?_
  obtain ⟨δ, hδ, N, hN⟩ := ha
  obtain ⟨γ, hγ, M, hM⟩ := hb
  refine ⟨δ + γ, by grind, max N M, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hM n (by omega)
  show δ + γ ≤ a.seq n + b.seq n
  grind

theorem pos_mul {x y : Real} : Pos x → Pos y → Pos (x * y) := by
  refine Quotient.inductionOn₂ x y fun a b ha hb => ?_
  obtain ⟨δ, hδ, N, hN⟩ := ha
  obtain ⟨γ, hγ, M, hM⟩ := hb
  refine ⟨δ * γ, Rat.mul_pos hδ hγ, max N M, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hM n (by omega)
  have ha0 : 0 ≤ a.seq n := by grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hγ))
    (Rat.mul_le_mul_of_nonneg_left h2 ha0)

theorem not_pos_zero : ¬ Pos 0 := by
  intro ⟨δ, hδ, N, hN⟩
  have h : δ ≤ 0 := hN N (Nat.le_refl N)
  grind

/-- A sequence that tends to zero stands for zero. -/
theorem mk_eq_zero {a : CauSeq} (h : TendsZero a.seq) : mk a = 0 := by
  have e : (fun n => a.seq n - (CauSeq.const 0).seq n) = a.seq :=
    funext fun n => by
      show a.seq n - 0 = a.seq n
      grind
  have null : CauSeq.Equiv a (CauSeq.const 0) := by
    unfold CauSeq.Equiv
    rw [e]
    exact h
  exact sound null

/-- Every real is positive, zero, or the negative of a positive one. -/
theorem pos_trichotomy (x : Real) : Pos x ∨ x = 0 ∨ Pos (-x) := by
  refine Quotient.inductionOn x fun a => ?_
  by_cases h : TendsZero a.seq
  · exact Or.inr (Or.inl (mk_eq_zero h))
  · cases CauSeq.positive_or_negative h with
    | inl hp => exact Or.inl hp
    | inr hn => exact Or.inr (Or.inr hn)

/-! ### The order -/

instance : LT Real := ⟨fun x y => Pos (y - x)⟩
instance : LE Real := ⟨fun x y => x < y ∨ x = y⟩

/-- The positive reals are the ones above zero. -/
theorem pos_iff {x : Real} : 0 < x ↔ Pos x := by
  show Pos (x - 0) ↔ Pos x
  rw [CommRing.sub_zero]

theorem le_refl (x : Real) : x ≤ x := Or.inr rfl

theorem le_trans {x y z : Real} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  cases hxy with
  | inr e => rw [e]; exact hyz
  | inl hxy =>
    cases hyz with
    | inr e => rw [← e]; exact Or.inl hxy
    | inl hyz =>
      have h : Pos ((z - y) + (y - x)) := pos_add hyz hxy
      rw [CommRing.sub_add_sub_cancel] at h
      exact Or.inl h

theorem le_antisymm {x y : Real} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  cases hxy with
  | inr e => exact e
  | inl hxy =>
    cases hyx with
    | inr e => exact e.symm
    | inl hyx =>
      -- `y - x` and `x - y` cannot both be positive, as they add up to zero.
      have h : Pos ((y - x) + (x - y)) := pos_add hxy hyx
      rw [CommRing.sub_add_sub_cancel, CommRing.sub_self] at h
      exact absurd h not_pos_zero

theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  rcases pos_trichotomy (y - x) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (CommRing.eq_of_sub_eq_zero h).symm)
  · rw [CommRing.neg_sub] at h
    exact Or.inr (Or.inl h)

theorem lt_iff (x y : Real) : x < y ↔ x ≤ y ∧ x ≠ y := by
  constructor
  · intro h
    refine ⟨Or.inl h, fun e => ?_⟩
    have h' : Pos (y - x) := h
    rw [e, CommRing.sub_self] at h'
    exact not_pos_zero h'
  · intro ⟨hle, hne⟩
    cases hle with
    | inl h => exact h
    | inr e => exact absurd e hne

theorem add_le_add_left {x y : Real} (h : x ≤ y) (z : Real) : z + x ≤ z + y := by
  cases h with
  | inr e => exact Or.inr (by rw [e])
  | inl h =>
    refine Or.inl ?_
    show Pos ((z + y) - (z + x))
    rw [CommRing.add_sub_add_left]
    exact h

theorem mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  cases hx with
  | inr e => exact Or.inr (by rw [← e, CommRing.zero_mul])
  | inl hx =>
    cases hy with
    | inr e => exact Or.inr (by rw [← e, CommRing.mul_zero])
    | inl hy => exact Or.inl (pos_iff.mpr (pos_mul (pos_iff.mp hx) (pos_iff.mp hy)))

/-! ### The order, seen in the terms of a sequence -/

/-- A sequence with no negative term stands for a non-negative real. -/
theorem mk_nonneg {a : CauSeq} (h : ∀ n, 0 ≤ a.seq n) : 0 ≤ mk a := by
  cases le_total 0 (mk a) with
  | inl le => exact le
  | inr le =>
    cases le with
    | inr zero => exact Or.inr zero.symm
    | inl negative =>
      -- The terms of `0 - a` would be eventually above some `δ > 0`.
      obtain ⟨δ, hδ, N, hN⟩ := negative
      have above : δ ≤ 0 + -a.seq N := hN N (Nat.le_refl N)
      have := h N
      grind

/-- Conversely, the terms for a non-negative real are eventually above `-ε`,
though they may all be negative. -/
theorem eventually_neg_lt_of_nonneg {a : CauSeq} (h : 0 ≤ mk a) {ε : Rat}
    (hε : 0 < ε) : ∃ N, ∀ n, N ≤ n → -ε < a.seq n := by
  cases h with
  | inl positive =>
    obtain ⟨δ, hδ, N, hN⟩ := pos_iff.mp positive
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    grind
  | inr zero =>
    have null : CauSeq.Equiv (CauSeq.const 0) a := exact zero
    obtain ⟨N, hN⟩ := null ε hε
    refine ⟨N, fun n hn => ?_⟩
    have close : (0 - a.seq n).abs < ε := hN n hn
    have := Rat.bounds_of_abs_lt close
    grind

/-! ### The embedding of the rationals keeps the order -/

theorem pos_ofRat (q : Rat) : Pos (ofRat q) ↔ 0 < q := by
  constructor
  · intro ⟨δ, hδ, N, hN⟩
    have h : δ ≤ q := hN N (Nat.le_refl N)
    grind
  · intro h
    exact ⟨q, h, 0, fun _ _ => Rat.le_refl⟩

theorem ofRat_lt (p q : Rat) : ofRat p < ofRat q ↔ p < q := by
  show Pos (ofRat q - ofRat p) ↔ p < q
  rw [← ofRat_sub, pos_ofRat]
  grind

theorem ofRat_le (p q : Rat) : ofRat p ≤ ofRat q ↔ p ≤ q := by
  show ofRat p < ofRat q ∨ ofRat p = ofRat q ↔ p ≤ q
  rw [ofRat_lt]
  constructor
  · intro h
    cases h with
    | inl h => exact Rat.le_of_lt h
    | inr h =>
      rw [ofRat_injective h]
      exact Rat.le_refl
  · intro h
    by_cases e : p = q
    · exact Or.inr (by rw [e])
    · exact Or.inl (by grind)

end Real

end FromScratch
