/-
Inverses of reals, which makes them an ordered field.

Builds on `Order.lean` and the `OrderedField` interface.
-/
import FromScratch.Algebra.OrderedField
import FromScratch.Reals.Order

namespace FromScratch

/-- Reciprocals of a Cauchy sequence are Cauchy, provided its terms eventually
stay a fixed distance `δ` away from zero. -/
theorem IsCauchy.inv {f : Nat → Rat} (hf : IsCauchy f) {δ : Rat} (hδ : 0 < δ)
    {N : Nat} (away : ∀ n, N ≤ n → δ ≤ (f n).abs) :
    IsCauchy (fun n => (f n)⁻¹) := by
  intro ε hε
  obtain ⟨M, hM⟩ := hf (ε * δ * δ) (Rat.mul_pos (Rat.mul_pos hε hδ) hδ)
  refine ⟨max N M, fun m n hm hn => ?_⟩
  have hδi : 0 < δ⁻¹ := Rat.inv_pos.mpr hδ
  have cancel : δ⁻¹ * δ = 1 := Rat.inv_mul_cancel δ (by grind)
  -- Far enough along, no term is zero, and no reciprocal is larger than `1 / δ`.
  have small : ∀ k, N ≤ k → f k ≠ 0 ∧ ((f k)⁻¹).abs ≤ δ⁻¹ := by
    intro k hk
    have far := away k hk
    have nonzero : f k ≠ 0 := by
      intro h
      rw [h, Rat.abs_zero] at far
      grind
    refine ⟨nonzero, Rat.le_of_mul_le_mul_right ?_ hδ⟩
    have one : (1 : Rat).abs = 1 := Rat.abs_of_nonneg (by decide)
    have h := Rat.mul_le_mul_of_nonneg_left far
      (Rat.abs_nonneg (x := (f k)⁻¹))
    rw [← Rat.abs_mul, Rat.inv_mul_cancel _ nonzero, one] at h
    rwa [cancel]
  obtain ⟨hm0, hmB⟩ := small m (by omega)
  obtain ⟨hn0, hnB⟩ := small n (by omega)
  have e : (f m)⁻¹ - (f n)⁻¹ = (f n - f m) * ((f m)⁻¹ * (f n)⁻¹) := by grind
  have bound : ((f m)⁻¹ * (f n)⁻¹).abs ≤ δ⁻¹ * δ⁻¹ := by
    rw [Rat.abs_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hmB Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left hnB (Rat.le_of_lt hδi))
  have h1 := Rat.mul_le_mul_of_nonneg_left bound
    (Rat.abs_nonneg (x := f n - f m))
  have h2 := Rat.mul_lt_mul_of_pos_right (hM n m (by omega) (by omega))
    (Rat.mul_pos hδi hδi)
  have h3 : ε * δ * δ * (δ⁻¹ * δ⁻¹) = ε := by grind
  rw [e, Rat.abs_mul]
  grind

namespace Real

/-! ### Inverses -/

/-- Every real other than zero has an inverse. -/
theorem exists_mul_eq_one {x : Real} : x ≠ 0 → ∃ y, x * y = 1 := by
  refine Quotient.inductionOn x fun a hx => ?_
  have nonnull : ¬ TendsZero a.seq := fun h => hx (mk_eq_zero h)
  have away : ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n, N ≤ n → δ ≤ (a.seq n).abs := by
    cases CauSeq.positive_or_negative nonnull with
    | inl hp =>
      obtain ⟨δ, hδ, N, hN⟩ := hp
      refine ⟨δ, hδ, N, fun n hn => ?_⟩
      have h := hN n hn
      rw [Rat.abs_of_nonneg (by grind)]
      exact h
    | inr hm =>
      obtain ⟨δ, hδ, N, hN⟩ := hm
      refine ⟨δ, hδ, N, fun n hn => ?_⟩
      have h : δ ≤ -a.seq n := hN n hn
      rw [Rat.abs_of_nonpos (by grind)]
      exact h
  obtain ⟨δ, hδ, N, hN⟩ := away
  let b : CauSeq := ⟨fun n => (a.seq n)⁻¹, a.isCauchy.inv hδ hN⟩
  -- From `N` on, each term of the product is exactly `1`.
  have unit : CauSeq.Equiv (a.mul b) (CauSeq.const 1) := by
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    have nonzero : a.seq n ≠ 0 := by
      intro h
      have far := hN n hn
      rw [h, Rat.abs_zero] at far
      grind
    show (a.seq n * (a.seq n)⁻¹ - 1).abs < ε
    have e : (1 : Rat) - 1 = 0 := by grind
    rw [Rat.mul_inv_cancel _ nonzero, e, Rat.abs_zero]
    exact hε
  exact ⟨mk b, sound unit⟩

/-- The inverse, with `0⁻¹ = 0`. Noncomputable: whether a real is zero cannot
be decided. -/
noncomputable instance : Inv Real :=
  ⟨fun x => open Classical in
    if h : x = 0 then 0 else Classical.choose (exists_mul_eq_one h)⟩

noncomputable instance : Div Real := ⟨fun x y => x * y⁻¹⟩

theorem inv_zero : (0 : Real)⁻¹ = 0 := dite_eq_left rfl

theorem mul_inv_cancel (x : Real) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have e : x⁻¹ = Classical.choose (exists_mul_eq_one hx) := dite_eq_right hx
  rw [e]
  exact Classical.choose_spec (exists_mul_eq_one hx)

/-! ### The reals are an ordered field -/

noncomputable instance : OrderedField Real where
  toCommRing := Real.instCommRing
  toInv := inferInstance
  toDiv := inferInstance
  toLE := inferInstance
  toLT := inferInstance
  zero_ne_one := Real.zero_ne_one
  mul_inv_cancel := Real.mul_inv_cancel
  div_eq_mul_inv _ _ := rfl
  le_refl := Real.le_refl
  le_trans _ _ _ := Real.le_trans
  le_antisymm _ _ := Real.le_antisymm
  le_total := Real.le_total
  lt_iff := Real.lt_iff
  add_le_add_left _ _ h z := Real.add_le_add_left h z
  mul_nonneg _ _ := Real.mul_nonneg

/-! ### The embedding of the rationals keeps inverses -/

theorem ofRat_inv (q : Rat) : ofRat q⁻¹ = (ofRat q)⁻¹ := by
  by_cases hq : q = 0
  · rw [hq, Rat.inv_zero, ofRat_zero, inv_zero]
  · have nonzero : ofRat q ≠ 0 := fun h => hq (ofRat_injective h)
    refine CommRing.inv_unique ?_ (mul_inv_cancel _ nonzero)
    rw [← ofRat_mul, Rat.mul_inv_cancel q hq, ofRat_one]

theorem ofRat_div (p q : Rat) : ofRat (p / q) = ofRat p / ofRat q := by
  rw [Rat.div_def, ofRat_mul, ofRat_inv]
  rfl

end Real

end FromScratch
