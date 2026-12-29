# The order on the reals

Source: [Order.lean](../../FromScratch/FromScratch/Reals/Order.lean)

## Strategy

To compare reals it is enough to know which ones are positive: x < y means that y − x is positive.

**When is a sequence positive?** When its terms are eventually at least δ, for some fixed rational δ > 0. It is not enough that every term is positive: 1, 1/2, 1/3, … has positive terms and stands for 0.

1. Show that positivity depends only on the real a sequence stands for, so it makes sense for reals.
2. Prove four facts about positive reals: sums and products of positive reals are positive; 0 is not positive; and every x is positive, zero, or has −x positive. The last uses the key lemma: a Cauchy sequence that does not tend to zero is eventually a fixed distance away from 0, on one side of it.
3. Define < and ≤, and derive from the four facts all the order axioms of an [ordered field](../Algebra/OrderedField.md). The one thing still missing for an ordered field is division, in [Inverse.lean](Inverse.md).
4. Record how the order looks on sequences (a sequence with no negative term is ≥ 0, and a partial converse), and that the rationals keep their order.

**The key lemma.** If a Cauchy sequence f does not tend to zero, then for some ε > 0 there are terms arbitrarily far out with |f(n)| ≥ ε. Take N from which the terms differ by less than ε/2, and one such term f(k) with k ≥ N. If f(k) ≥ 0, every term from N on is above ε/2; if not, every one is below −ε/2.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
The order on the reals. A real is positive when the terms of its sequence are
eventually above some positive rational. Four facts about positivity (sums,
products, zero, and the three-way split) give the whole order.

Builds on `Definition.lean`.
-/
import FromScratch.Reals.Definition

namespace FromScratch
```

A comment describing the file, the import of the [reals](Definition.md), and the namespace.

### Positive sequences

```lean
/-! ### Positive sequences -/

namespace CauSeq

/-- The terms of `a` eventually stay above a fixed positive rational. Asking
only that each term is positive is not enough: `1, 1/2, 1/3, …` is zero. -/
def Positive (a : CauSeq) : Prop :=
  ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n, N ≤ n → δ ≤ a.seq n
```

`Positive a`: there are a δ > 0 and an N with a(n) ≥ δ for all n ≥ N. It is in the namespace `CauSeq`, so it is a property of Cauchy sequences.

```lean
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
```

If a ~ b and a is positive, then b is positive.

- a(n) ≥ δ from N on.
- a − b tends to zero, so from M on |a(n) − b(n)| < δ/2.
- Past both, b(n) ≥ δ − δ/2. So δ/2 is the new δ. `h2` turns the bound on the absolute value into bounds on both sides.

```lean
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
```

The key lemma: if a does not tend to zero, then a or −a is positive.

- `missed` states what "does not tend to zero" means: some ε > 0 is such that for every N there is an n ≥ N with |a(n)| ≥ ε. `simpa only [...] using h` gets this from `h` by writing out the definition and moving the "not" inwards: "not for all" becomes "there exists … not".
- `often` is the second half of `missed`.
- N: from there on, terms differ by less than ε/2.
- k ≥ N is a term with |a(k)| ≥ ε (`big`).

```lean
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
```

Now split on the sign of a(k).

- If a(k) ≥ 0, then a(k) ≥ ε. Every a(n) with n ≥ N is within ε/2 of it, so a(n) ≥ ε/2: a is positive (`Or.inl`).
- If not, then a(k) ≤ 0 and −a(k) ≥ ε. In the same way −a(n) ≥ ε/2 from N on: −a is positive (`Or.inr`). `show` restates the goal about `neg a` as a statement about its n-th term.

```lean
end CauSeq
```

Closes the namespace `CauSeq`.

### Positive reals

```lean
namespace Real

/-! ### Positive reals -/

/-- A real is positive if any, and so every, sequence for it is. -/
def Pos : Real → Prop :=
  Quotient.lift (s := CauSeq.setoid) CauSeq.Positive fun _ _ h =>
    propext ⟨CauSeq.positive_of_equiv h,
      CauSeq.positive_of_equiv (CauSeq.equiv_symm h)⟩
```

`Pos x`: the real x is positive. It is defined on representatives with `Quotient.lift`, so it must give the same answer for equivalent sequences. `positive_of_equiv` gives each direction of the "if and only if", and `propext` says that two statements which imply each other are equal.

```lean
theorem pos_add {x y : Real} : Pos x → Pos y → Pos (x + y) := by
  refine Quotient.inductionOn₂ x y fun a b ha hb => ?_
  obtain ⟨δ, hδ, N, hN⟩ := ha
  obtain ⟨γ, hγ, M, hM⟩ := hb
  refine ⟨δ + γ, by grind, max N M, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hM n (by omega)
  show δ + γ ≤ a.seq n + b.seq n
  grind
```

The sum of positive reals is positive: if a(n) ≥ δ and b(n) ≥ γ, then a(n) + b(n) ≥ δ + γ, once n is past both starting points.

```lean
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
```

The product of positive reals is positive, with δγ as the new δ. Since a(n) ≥ δ > 0: δγ ≤ a(n)·γ ≤ a(n)·b(n).

```lean
theorem not_pos_zero : ¬ Pos 0 := by
  intro ⟨δ, hδ, N, hN⟩
  have h : δ ≤ 0 := hN N (Nat.le_refl N)
  grind
```

0 is not positive: all its terms are 0, so they are not at least δ > 0.

```lean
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
```

A sequence that tends to zero stands for the real 0. `e` says that a − 0 is the same sequence as a, so a is equivalent to the constant 0.

```lean
/-- Every real is positive, zero, or the negative of a positive one. -/
theorem pos_trichotomy (x : Real) : Pos x ∨ x = 0 ∨ Pos (-x) := by
  refine Quotient.inductionOn x fun a => ?_
  by_cases h : TendsZero a.seq
  · exact Or.inr (Or.inl (mk_eq_zero h))
  · cases CauSeq.positive_or_negative h with
    | inl hp => exact Or.inl hp
    | inr hn => exact Or.inr (Or.inr hn)
```

Every real x is positive, zero, or has −x positive.

- Take a sequence a for x.
- If a tends to zero, x = 0.
- Otherwise the key lemma says that a or −a is positive.

### The order

```lean
/-! ### The order -/

instance : LT Real := ⟨fun x y => Pos (y - x)⟩
instance : LE Real := ⟨fun x y => x < y ∨ x = y⟩
```

x < y means y − x is positive. x ≤ y means x < y or x = y.

```lean
/-- The positive reals are the ones above zero. -/
theorem pos_iff {x : Real} : 0 < x ↔ Pos x := by
  show Pos (x - 0) ↔ Pos x
  rw [CommRing.sub_zero]
```

0 < x exactly when x is positive: 0 < x says that x − 0 is positive.

```lean
theorem le_refl (x : Real) : x ≤ x := Or.inr rfl
```

x ≤ x, by the "or equal" half.

```lean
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
```

Transitivity. If either inequality is an equality, substitute it. If both are strict, (z − y) + (y − x) is a sum of positives, and it equals z − x.

```lean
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
```

Antisymmetry. If x < y and y < x, then (y − x) + (x − y) would be positive. But it equals 0, which is not.

```lean
theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  rcases pos_trichotomy (y - x) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (CommRing.eq_of_sub_eq_zero h).symm)
  · rw [CommRing.neg_sub] at h
    exact Or.inr (Or.inl h)
```

Any two reals can be compared. Apply trichotomy to y − x: positive means x < y; zero means x = y; and −(y − x) = x − y positive means y < x. `rcases ... with h | h | h` splits into these three cases.

```lean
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
```

x < y exactly when x ≤ y and x ≠ y. `constructor` splits "if and only if" into its two directions.

- Forward: x = y would make y − x = 0 positive.
- Backward: of "x < y or x = y", the second is ruled out.

```lean
theorem add_le_add_left {x y : Real} (h : x ≤ y) (z : Real) : z + x ≤ z + y := by
  cases h with
  | inr e => exact Or.inr (by rw [e])
  | inl h =>
    refine Or.inl ?_
    show Pos ((z + y) - (z + x))
    rw [CommRing.add_sub_add_left]
    exact h
```

If x ≤ y then z + x ≤ z + y, since (z + y) − (z + x) = y − x.

```lean
theorem mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  cases hx with
  | inr e => exact Or.inr (by rw [← e, CommRing.zero_mul])
  | inl hx =>
    cases hy with
    | inr e => exact Or.inr (by rw [← e, CommRing.mul_zero])
    | inl hy => exact Or.inl (pos_iff.mpr (pos_mul (pos_iff.mp hx) (pos_iff.mp hy)))
```

If x ≥ 0 and y ≥ 0 then xy ≥ 0. If one of them is 0 the product is 0. Otherwise both are positive, so the product is.

### The order, seen in the terms

```lean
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
```

If no term of a is negative, then the real a stands for is ≥ 0. Either 0 ≤ a already, or a ≤ 0. If a = 0 there is nothing to do. If a < 0, then the terms of 0 − a are eventually at least δ > 0, so a term of a is negative, contrary to the assumption.

```lean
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
```

The converse is weaker: if the real is ≥ 0, then for every ε > 0 the terms are eventually above −ε. They need not become non-negative: −1, −1/2, −1/3, … stands for 0.

- If the real is positive, the terms are eventually at least δ > 0.
- If it is 0, the terms are eventually within ε of 0.

### The rationals keep their order

```lean
/-! ### The embedding of the rationals keeps the order -/

theorem pos_ofRat (q : Rat) : Pos (ofRat q) ↔ 0 < q := by
  constructor
  · intro ⟨δ, hδ, N, hN⟩
    have h : δ ≤ q := hN N (Nat.le_refl N)
    grind
  · intro h
    exact ⟨q, h, 0, fun _ _ => Rat.le_refl⟩
```

The rational q is positive as a real exactly when q > 0. In one direction, q itself must be at least some δ > 0. In the other, take δ = q.

```lean
theorem ofRat_lt (p q : Rat) : ofRat p < ofRat q ↔ p < q := by
  show Pos (ofRat q - ofRat p) ↔ p < q
  rw [← ofRat_sub, pos_ofRat]
  grind
```

p < q as reals exactly when p < q as rationals: the difference of the reals is the real of q − p.

```lean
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
```

The same for ≤. It combines the previous theorem with the fact that `ofRat` is one-to-one. The last lines close the namespaces.
