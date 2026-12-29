# Inverses: the reals are an ordered field

Source: [Inverse.lean](../../FromScratch/FromScratch/Reals/Inverse.lean)

## Strategy

The last thing missing is 1/x for x ≠ 0.

**Idea.** If x ≠ 0, the terms of its sequence are eventually a fixed distance δ away from 0 ([the key lemma](Order.md)). From then on their reciprocals exist and are at most 1/δ.

1. If a Cauchy sequence f is eventually at least δ away from 0, then 1/f is Cauchy. Far enough along,

   1/f(m) − 1/f(n) = (f(n) − f(m)) · (1/f(m) · 1/f(n)),

   and the last factor is at most 1/δ² in size. So making f vary by less than εδ² makes 1/f vary by less than ε.
2. The product of a and its sequence of reciprocals is eventually exactly 1. So x has an inverse.
3. Choose that inverse, setting 0⁻¹ = 0, and define x / y as x · y⁻¹.
4. Put everything together: the reals are an [ordered field](../Algebra/OrderedField.md). Every theorem proved for ordered fields now holds for them.
5. The rationals keep their inverses and quotients.

The early terms of a sequence may be 0. This does no harm: Lean's rationals set 0⁻¹ = 0, and only the behaviour from some point on matters.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
Inverses of reals, which makes them an ordered field.

Builds on `Order.lean` and the `OrderedField` interface.
-/
import FromScratch.Algebra.OrderedField
import FromScratch.Reals.Order

namespace FromScratch
```

A comment describing the file, two imports (the interface for ordered fields, and the order on reals), and the namespace.

```lean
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
```

`IsCauchy.inv`: if f is Cauchy, δ > 0, and |f(n)| ≥ δ for all n ≥ N (`away`), then the sequence of reciprocals is Cauchy.

- M is chosen so that f varies by less than εδ².
- The index that will work for 1/f is `max N M`.
- `hδi`: 1/δ > 0. `cancel`: (1/δ) · δ = 1.

```lean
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
```

`small`: for k ≥ N, f(k) ≠ 0 and |1/f(k)| ≤ 1/δ.

- If f(k) were 0, then δ ≤ |f(k)| = 0.
- For the bound, `Rat.le_of_mul_le_mul_right` lets us compare both sides after multiplying by δ.
- |1/f(k)| · δ ≤ |1/f(k)| · |f(k)| = |(1/f(k)) · f(k)| = 1.

```lean
  obtain ⟨hm0, hmB⟩ := small m (by omega)
  obtain ⟨hn0, hnB⟩ := small n (by omega)
  have e : (f m)⁻¹ - (f n)⁻¹ = (f n - f m) * ((f m)⁻¹ * (f n)⁻¹) := by grind
  have bound : ((f m)⁻¹ * (f n)⁻¹).abs ≤ δ⁻¹ * δ⁻¹ := by
    rw [Rat.abs_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hmB Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left hnB (Rat.le_of_lt hδi))
```

- `small` is applied to m and to n.
- `e`: the identity from the strategy.
- `bound`: |1/f(m) · 1/f(n)| ≤ (1/δ) · (1/δ).

```lean
  have h1 := Rat.mul_le_mul_of_nonneg_left bound
    (Rat.abs_nonneg (x := f n - f m))
  have h2 := Rat.mul_lt_mul_of_pos_right (hM n m (by omega) (by omega))
    (Rat.mul_pos hδi hδi)
  have h3 : ε * δ * δ * (δ⁻¹ * δ⁻¹) = ε := by grind
  rw [e, Rat.abs_mul]
  grind
```

- `h1`: |f(n) − f(m)| times the left side of `bound` is at most |f(n) − f(m)| times (1/δ)².
- `h2`: |f(n) − f(m)| · (1/δ)² < εδ² · (1/δ)².
- `h3`: the right side is ε.

Rewriting the goal with `e` and splitting the absolute value of the product, `grind` chains the three.

### Inverses

```lean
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
```

Every real x ≠ 0 has a y with x · y = 1. Take a sequence a for x.

- `nonnull`: a does not tend to zero, or else x would be 0.
- `away`: there are δ > 0 and N with |a(n)| ≥ δ from N on. By the key lemma a or −a is eventually at least δ, and in either case |a(n)| is.

```lean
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
```

- b is the sequence of reciprocals of a, a Cauchy sequence by `IsCauchy.inv`.
- `unit`: a · b is equivalent to the constant sequence 1. For n ≥ N the term is nonzero, so a(n) · (1/a(n)) − 1 = 1 − 1 = 0.
- So y is the class of b.

```lean
/-- The inverse, with `0⁻¹ = 0`. Noncomputable: whether a real is zero cannot
be decided. -/
noncomputable instance : Inv Real :=
  ⟨fun x => open Classical in
    if h : x = 0 then 0 else Classical.choose (exists_mul_eq_one h)⟩

noncomputable instance : Div Real := ⟨fun x y => x * y⁻¹⟩
```

The inverse of x:

- if x = 0, it is 0;
- otherwise it is a y with x · y = 1. `Classical.choose` picks one out of the statement that such a y exists.

Choosing like this is not a computation, hence `noncomputable`. Division is defined as x · y⁻¹.

```lean
theorem inv_zero : (0 : Real)⁻¹ = 0 := dite_eq_left rfl

theorem mul_inv_cancel (x : Real) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have e : x⁻¹ = Classical.choose (exists_mul_eq_one hx) := dite_eq_right hx
  rw [e]
  exact Classical.choose_spec (exists_mul_eq_one hx)
```

0⁻¹ = 0: the first branch of the definition applies (`dite_eq_left`).

x · x⁻¹ = 1 for x ≠ 0: the second branch applies (`dite_eq_right`), and `Classical.choose_spec` is the property of the chosen y.

### The reals are an ordered field

```lean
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
```

This registers `Real` as an ordered field. Each line fills one field of the [interface](../Algebra/OrderedField.md):

- `toCommRing`, `toInv`, `toDiv`, `toLE`, `toLT`: the ring structure and the operations already defined. `inferInstance` means "the one already registered". `Real.instCommRing` is the name Lean gave to the unnamed `instance : CommRing Real` in [Definition.lean](Definition.md).
- The other lines are the axioms, each proved above or in [Order.lean](Order.md). `div_eq_mul_inv` is the definition of division, so `rfl` proves it.

The underscores are inputs that are passed over because the named theorem finds them by itself.

### The rationals keep their inverses

```lean
/-! ### The embedding of the rationals keeps inverses -/

theorem ofRat_inv (q : Rat) : ofRat q⁻¹ = (ofRat q)⁻¹ := by
  by_cases hq : q = 0
  · rw [hq, Rat.inv_zero, ofRat_zero, inv_zero]
  · have nonzero : ofRat q ≠ 0 := fun h => hq (ofRat_injective h)
    refine CommRing.inv_unique ?_ (mul_inv_cancel _ nonzero)
    rw [← ofRat_mul, Rat.mul_inv_cancel q hq, ofRat_one]
```

The inverse of a rational, taken among the reals, is its inverse among the rationals.

- If q = 0, both sides are 0.
- Otherwise `ofRat q` is not 0. Inverses are unique (`CommRing.inv_unique`), so it is enough that the real of q⁻¹ is also an inverse of `ofRat q`: the product is the real of q · q⁻¹ = 1.

```lean
theorem ofRat_div (p q : Rat) : ofRat (p / q) = ofRat p / ofRat q := by
  rw [Rat.div_def, ofRat_mul, ofRat_inv]
  rfl

end Real

end FromScratch
```

The same for quotients, since p / q = p · q⁻¹ in both. The last lines close the namespaces.
