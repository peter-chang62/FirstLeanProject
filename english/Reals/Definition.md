# The real numbers

Source: [Definition.lean](../../FromScratch/FromScratch/Reals/Definition.lean)

## Strategy

A **real number** is a class of [Cauchy sequences](Cauchy.md), two sequences being in the same class when their difference tends to zero. In Lean this is a *quotient*. Lean's notation for it is explained under [Quotients](../lean-primer.md#quotients).

1. Define the reals as the quotient, and a rational q as the class of the constant sequence q, q, q, …
2. Define +, − and × on classes by doing them to representatives. This is allowed because [Cauchy.lean](Cauchy.md) showed that equivalent inputs give equivalent results.
3. Show that the reals form a [commutative ring](../Algebra/CommRing.md). Each law holds because it holds for the rationals in every term.
4. Show that the rationals sit inside the reals: the map q ↦ real keeps +, − and ×, and is one-to-one. In particular 0 ≠ 1.

This file gives a commutative ring only. The order comes in [Order.lean](Order.md), and division in [Inverse.lean](Inverse.md).

The type is called `Real`. It is the project's own, `FromScratch.Real`, not one from a library.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here.

```lean
/-
The real numbers: Cauchy sequences of rationals, up to "the difference tends
to zero". They form a commutative ring containing a copy of the rationals.

Builds on `Cauchy.lean` and `Algebra/CommRing.lean`.
-/
import FromScratch.Algebra.CommRing
import FromScratch.Reals.Cauchy

namespace FromScratch
```

A comment describing the file, two imports (commutative rings, and Cauchy sequences), and the namespace.

```lean
/-- A real number. -/
def Real : Type := Quotient CauSeq.setoid
```

`Real` is the quotient of the Cauchy sequences by their equivalence relation: its elements are the classes.

```lean
namespace Real

/-- The real number that a Cauchy sequence stands for. -/
def mk (a : CauSeq) : Real := Quotient.mk CauSeq.setoid a
```

`mk a` is the class of the sequence `a`, the real number that `a` stands for.

```lean
/-- Equivalent sequences give the same real number. -/
theorem sound {a b : CauSeq} (h : CauSeq.Equiv a b) : mk a = mk b :=
  Quotient.sound h
```

Equivalent sequences give the same real.

```lean
/-- Only equivalent sequences give the same real number. -/
theorem exact {a b : CauSeq} (h : mk a = mk b) : CauSeq.Equiv a b :=
  Quotient.exact h
```

And the converse: if two sequences give the same real, they are equivalent.

```lean
/-- The rationals inside the reals. -/
def ofRat (q : Rat) : Real := mk (CauSeq.const q)
```

`ofRat q`: the rational q as a real, the class of q, q, q, …

```lean
instance : Zero Real := ⟨ofRat 0⟩
instance : One Real := ⟨ofRat 1⟩
```

The symbols `0` and `1` for reals mean `ofRat 0` and `ofRat 1`.

```lean
instance : Add Real :=
  ⟨Quotient.lift₂ (s₁ := CauSeq.setoid) (s₂ := CauSeq.setoid)
    (fun a b => mk (a.add b))
    (fun _ _ _ _ ha hb => sound (CauSeq.add_equiv ha hb))⟩
```

Addition. `Quotient.lift₂` defines a function of two classes from a function of two representatives. It is given:

- the function, `fun a b => mk (a.add b)`: add the sequences and take the class;
- the proof that the choice of representatives does not matter: equivalent inputs give the same real (`sound` with `CauSeq.add_equiv`).

The `(s₁ := ...)` and `(s₂ := ...)` say which equivalence relation to use for each input.

```lean
instance : Neg Real :=
  ⟨Quotient.lift (s := CauSeq.setoid) (fun a => mk a.neg)
    (fun _ _ ha => sound (CauSeq.neg_equiv ha))⟩
```

Negation, the same way for one argument (`Quotient.lift`).

```lean
instance : Mul Real :=
  ⟨Quotient.lift₂ (s₁ := CauSeq.setoid) (s₂ := CauSeq.setoid)
    (fun a b => mk (a.mul b))
    (fun _ _ _ _ ha hb => sound (CauSeq.mul_equiv ha hb))⟩
```

Multiplication, the same way, using `CauSeq.mul_equiv`.

```lean
instance : Sub Real := ⟨fun x y => x + -y⟩
```

Subtraction: x − y means x + (−y).

```lean
/-- To show two sequences give the same real, it is enough that they agree
term by term. -/
theorem mk_congr {a b : CauSeq} (h : ∀ n, a.seq n = b.seq n) : mk a = mk b :=
  sound (CauSeq.equiv_of_seq_eq h)
```

A shortcut: two sequences with the same terms give the same real.

```lean
/-- Each ring law holds for reals because it holds for the rationals in every
term of the sequences. -/
instance : CommRing Real where
  add_assoc x y z :=
    Quotient.inductionOn₃ x y z fun _ _ _ => mk_congr fun _ => Rat.add_assoc _ _ _
  add_comm x y :=
    Quotient.inductionOn₂ x y fun _ _ => mk_congr fun _ => Rat.add_comm _ _
  zero_add x :=
    Quotient.inductionOn x fun _ => mk_congr fun _ => Rat.zero_add _
  neg_add_cancel x :=
    Quotient.inductionOn x fun _ => mk_congr fun _ => Rat.neg_add_cancel _
  mul_assoc x y z :=
    Quotient.inductionOn₃ x y z fun _ _ _ => mk_congr fun _ => Rat.mul_assoc _ _ _
  mul_comm x y :=
    Quotient.inductionOn₂ x y fun _ _ => mk_congr fun _ => Rat.mul_comm _ _
  one_mul x :=
    Quotient.inductionOn x fun _ => mk_congr fun _ => Rat.one_mul _
  mul_add x y z :=
    Quotient.inductionOn₃ x y z fun _ _ _ => mk_congr fun _ => Rat.mul_add _ _ _
  sub_eq_add_neg _ _ := rfl
```

**The reals are a commutative ring.** Each line proves one law of the [interface](../Algebra/CommRing.md), and all follow one pattern, shown here for associativity of addition:

- `Quotient.inductionOn₃ x y z`: to prove the law for all reals x, y, z, it is enough to prove it for the classes of any three sequences.
- `mk_congr`: for that, it is enough that the two resulting sequences agree term by term.
- `Rat.add_assoc`: and in each term, it is the same law for rationals.

The last law, x − y = x + (−y), is the definition of subtraction, so `rfl` proves it.

### The rationals inside the reals

```lean
/-! ### The embedding of the rationals keeps the ring structure -/

theorem ofRat_zero : ofRat 0 = 0 := rfl

theorem ofRat_one : ofRat 1 = 1 := rfl
```

The 0 and 1 of the reals are the rationals 0 and 1. This is the definition, so `rfl` proves it.

```lean
theorem ofRat_add (p q : Rat) : ofRat (p + q) = ofRat p + ofRat q :=
  mk_congr fun _ => rfl

theorem ofRat_mul (p q : Rat) : ofRat (p * q) = ofRat p * ofRat q :=
  mk_congr fun _ => rfl

theorem ofRat_neg (q : Rat) : ofRat (-q) = -ofRat q :=
  mk_congr fun _ => rfl

theorem ofRat_sub (p q : Rat) : ofRat (p - q) = ofRat p - ofRat q :=
  mk_congr fun _ => Rat.sub_eq_add_neg p q
```

`ofRat` keeps +, ×, negation and subtraction. In the first three the two sequences have identical terms by definition. For subtraction the terms are p − q on one side and p + (−q) on the other, which `Rat.sub_eq_add_neg` equates.

```lean
/-- Different rationals stay different as reals. -/
theorem ofRat_injective {p q : Rat} (h : ofRat p = ofRat q) : p = q := by
  -- The constant difference `p - q` tends to zero, so it must be zero.
  have null : CauSeq.Equiv (CauSeq.const p) (CauSeq.const q) := exact h
  by_cases hpq : p - q = 0
  · grind
  · -- Otherwise its own size is a tolerance that it never gets below.
    obtain ⟨N, hN⟩ := null (p - q).abs (Rat.abs_pos_iff.mpr hpq)
    have self : (p - q).abs < (p - q).abs := hN N (Nat.le_refl N)
    exact absurd self Rat.lt_irrefl
```

If p and q give the same real then p = q.

- `null`: the constant sequences p and q are equivalent, so the constant p − q tends to zero.
- If p − q = 0, then p = q.
- Otherwise |p − q| > 0, so it can be used as the tolerance ε. Past some N the terms must be below it: |p − q| < |p − q|. That is impossible (`Rat.lt_irrefl`, and `absurd` draws the conclusion).

```lean
theorem zero_ne_one : (0 : Real) ≠ 1 := by
  intro h
  exact absurd (ofRat_injective (p := 0) (q := 1) h) (by decide)

end Real

end FromScratch
```

0 ≠ 1 among the reals. If they were equal, the rationals 0 and 1 would be equal, which `by decide` shows is false. The last lines close the namespaces.
