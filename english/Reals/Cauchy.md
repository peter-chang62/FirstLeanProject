# Cauchy sequences of rationals

Source: [Cauchy.lean](../../FromScratch/FromScratch/Reals/Cauchy.lean)

## Strategy

A real number can be approximated by rationals as closely as we like. So the project *takes* a real number to be such a sequence of approximations. A sequence f of rationals is a **Cauchy sequence** if for every ε > 0 there is an N with |f(m) − f(n)| < ε whenever m, n ≥ N.

Many sequences approximate the same number. Two of them count as the same when their difference **tends to zero**. This file prepares everything needed to say that, and [Definition.lean](Definition.md) then forms the real numbers.

1. Define "Cauchy" and "tends to zero". All tolerances ε are rationals, since nothing else exists yet.
2. Show that sequences tending to zero can be negated, added, and multiplied by a bounded sequence.
3. Show that 1, 1/2, 1/3, … tends to zero.
4. Show that a Cauchy sequence is bounded, and that constants, negatives, sums and products of Cauchy sequences are Cauchy.
5. Show that "the difference tends to zero" is an equivalence relation, and that the operations respect it.

**The arguments.**

- *Sum.* Make each sequence vary by less than ε/2, and use the triangle inequality.
- *Bounded.* Take N such that the terms from N on differ from each other by less than 1. They are then within 1 of f(N), and there are only finitely many earlier terms.
- *Product.* Let |f| ≤ A and |g| ≤ B. Write f(m)g(m) − f(n)g(n) = f(m)(g(m) − g(n)) + (f(m) − f(n))g(n). Make g vary by less than ε/(2A), and f by less than ε/(2B). Each of the two parts is then below ε/2.
- *The relation respects products.* The same identity, ab − a′b′ = a(b − b′) + (a − a′)b′: each part is a bounded sequence times one that tends to zero.

## Line by line

[Reading Lean](../lean-primer.md) explains the syntax and tactics used here. A sequence of rationals is written `f : Nat → Rat`, a function from the natural numbers to the rationals, and `f n` is its n-th term.

```lean
/-
Cauchy sequences of rationals, the raw material for the real numbers: when two
of them count as the same, and why sums, negatives and products stay Cauchy.

Builds on `RatAbs.lean`.
-/
import FromScratch.Reals.RatAbs

namespace FromScratch
```

A comment describing the file, the import of the [facts about |q|](RatAbs.md), and the namespace.

### The two definitions

```lean
/-- The terms of `f` get and stay arbitrarily close to each other. -/
def IsCauchy (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → (f m - f n).abs < ε
```

`IsCauchy f`: for every ε > 0 there is an N such that for all m, n ≥ N, |f(m) − f(n)| < ε.

```lean
/-- The terms of `f` get and stay arbitrarily close to zero. -/
def TendsZero (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → (f n).abs < ε
```

`TendsZero f`: for every ε > 0 there is an N such that for all n ≥ N, |f(n)| < ε.

```lean
/-- A product is below `ε / 2` if one factor is at most `B` in size and the
other is below `ε / (2 B)`. -/
theorem abs_mul_lt_half {x y B ε : Rat} (hB : 0 < B) (hx : x.abs ≤ B)
    (hy : y.abs < ε / (2 * B)) : (x * y).abs < ε / 2 := by
  have h1 : x.abs * y.abs ≤ B * y.abs :=
    Rat.mul_le_mul_of_nonneg_right hx Rat.abs_nonneg
  have h2 : B * y.abs < B * (ε / (2 * B)) := Rat.mul_lt_mul_of_pos_left hy hB
  have h3 : B * (ε / (2 * B)) = ε / 2 := by grind
  rw [Rat.abs_mul]
  grind
```

A lemma for the two product results below: if |x| ≤ B with B > 0, and |y| < ε/(2B), then |xy| < ε/2.

- `h1`: |x| · |y| ≤ B · |y|.
- `h2`: B · |y| < B · (ε/(2B)).
- `h3`: B · (ε/(2B)) = ε/2.

`Rat.abs_mul` turns |xy| into |x| · |y|, and `grind` chains the three.

```lean
/-- The tolerance used for one factor of a product is positive. -/
theorem div_two_mul_pos {ε B : Rat} (hε : 0 < ε) (hB : 0 < B) : 0 < ε / (2 * B) := by
  rw [Rat.div_def]
  exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind))
```

ε/(2B) is positive when ε and B are. `Rat.div_def` writes the quotient as ε · (2B)⁻¹, a product of two positive numbers.

### Sequences that tend to zero

```lean
/-! ### Sequences that tend to zero -/

namespace TendsZero
```

A section heading. Inside `namespace TendsZero`, each theorem's full name starts with `TendsZero.`, as in `TendsZero.add`.

```lean
theorem of_eq_zero {f : Nat → Rat} (h : ∀ n, f n = 0) : TendsZero f := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  rw [h n, Rat.abs_zero]
  exact hε
```

A sequence whose terms are all 0 tends to zero.

- `intro ε hε`: let ε > 0 be given.
- `refine ⟨0, fun n _ => ?_⟩`: choose N = 0. It remains to show |f(n)| < ε for each n. The `_` stands for the fact n ≥ N, which is not needed.
- f(n) = 0, and |0| = 0 < ε.

```lean
theorem neg {f : Nat → Rat} (hf : TendsZero f) : TendsZero (fun n => -f n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Rat.abs_neg]
  exact hN n hn
```

If f tends to zero, so does −f: the same N works, since |−f(n)| = |f(n)|. `obtain ⟨N, hN⟩ := hf ε hε` takes out the N that `hf` provides for this ε, together with its property `hN`.

```lean
theorem add {f g : Nat → Rat} (hf : TendsZero f) (hg : TendsZero g) :
    TendsZero (fun n => f n + g n) := by
  intro ε hε
  have half : 0 < ε / 2 := by grind
  obtain ⟨N, hN⟩ := hf (ε / 2) half
  obtain ⟨M, hM⟩ := hg (ε / 2) half
  refine ⟨max N M, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hM n (by omega)
  have h3 := Rat.abs_add_le (f n) (g n)
  grind
```

If f and g tend to zero, so does f + g.

- Take N for f and M for g, each with tolerance ε/2.
- The new index is `max N M`, so that both apply. `omega` shows that n ≥ max(N, M) implies n ≥ N and n ≥ M.
- |f(n) + g(n)| ≤ |f(n)| + |g(n)| < ε/2 + ε/2.

```lean
/-- A bounded sequence times one that tends to zero tends to zero. -/
theorem bounded_mul {f g : Nat → Rat} {B : Rat} (hB : 0 < B)
    (hf : ∀ n, (f n).abs ≤ B) (hg : TendsZero g) :
    TendsZero (fun n => f n * g n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hg (ε / (2 * B)) (div_two_mul_pos hε hB)
  refine ⟨N, fun n hn => ?_⟩
  have h := abs_mul_lt_half hB (hf n) (hN n hn)
  grind
```

If f is bounded by B > 0 and g tends to zero, then f · g tends to zero. Take N such that |g(n)| < ε/(2B). The lemma above then gives |f(n) g(n)| < ε/2, which is below ε.

```lean
theorem mul_bounded {f g : Nat → Rat} {B : Rat} (hB : 0 < B)
    (hf : TendsZero f) (hg : ∀ n, (g n).abs ≤ B) :
    TendsZero (fun n => f n * g n) := by
  have swap : (fun n => f n * g n) = (fun n => g n * f n) :=
    funext fun n => Rat.mul_comm _ _
  rw [swap]
  exact bounded_mul hB hg hf

end TendsZero
```

The same with the factors the other way round. `swap` says that the sequences f · g and g · f are equal: `funext` proves two functions equal by proving it at every n. The last line closes the namespace.

### The sequence 1, 1/2, 1/3, …

```lean
/-! ### The tolerances `1, 1/2, 1/3, …` -/

/-- `reciprocal n` is `1 / (n + 1)`: never zero, but tending to it. -/
def reciprocal (n : Nat) : Rat := 1 / ((n : Rat) + 1)
```

`reciprocal n` is 1/(n + 1). The `(n : Rat)` turns the natural number n into a rational.

```lean
theorem reciprocal_pos (n : Nat) : 0 < reciprocal n := by
  have : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
  unfold reciprocal
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (by grind)
```

Every `reciprocal n` is positive.

- `this` says 0 ≤ n as a rational. It is the same fact about natural numbers, `Nat.zero_le n`, and `exact_mod_cast` carries it across.
- 1/(n + 1) = (n + 1)⁻¹, and the inverse of a positive number is positive.

```lean
theorem reciprocal_tendsZero : TendsZero reciprocal := by
  intro ε hε
  -- Any `n` past `1 / ε` will do.
  refine ⟨(1 / ε).ceil.toNat, fun n hn => ?_⟩
  have h1 : 1 / ε ≤ ((1 / ε).ceil : Rat) := Rat.le_ceil
  have h2 : (1 / ε).ceil ≤ (n : Int) := by omega
  have h3 : ((1 / ε).ceil : Rat) ≤ (n : Rat) := by exact_mod_cast h2
  have hn0 : (0 : Rat) < (n : Rat) + 1 := by
    have : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
    grind
```

`reciprocal` tends to zero. Given ε, choose N as 1/ε rounded up (`ceil`), turned into a natural number (`toNat`). Then for n ≥ N:

- `h1`: 1/ε ≤ ⌈1/ε⌉.
- `h2`, `h3`: ⌈1/ε⌉ ≤ n, first as a statement about integers and then about rationals.
- `hn0`: n + 1 > 0.

```lean
  rw [Rat.abs_of_nonneg (Rat.le_of_lt (reciprocal_pos n))]
  apply Rat.lt_of_mul_lt_mul_right (c := (n : Rat) + 1) _ (Rat.le_of_lt hn0)
  have cancel_n : reciprocal n * ((n : Rat) + 1) = 1 := Rat.div_mul_cancel (by grind)
  have cancel_ε : 1 / ε * ε = 1 := Rat.div_mul_cancel (by grind)
  have larger : 1 / ε < (n : Rat) + 1 := by grind
  have := Rat.mul_lt_mul_of_pos_left larger hε
  grind
```

- The absolute value can be dropped, as `reciprocal n` is positive.
- `apply Rat.lt_of_mul_lt_mul_right ...`: to show 1/(n + 1) < ε, it is enough to show the inequality after multiplying both sides by n + 1.
- `cancel_n`: (1/(n + 1)) · (n + 1) = 1. So the left side becomes 1.
- `cancel_ε`: (1/ε) · ε = 1.
- `larger`: 1/ε < n + 1. Multiplying by ε gives 1 < ε · (n + 1), which is the goal.

### Cauchy sequences are bounded

```lean
/-! ### Cauchy sequences are bounded, and closed under the operations -/

/-- Finitely many terms have a common bound. -/
theorem bounded_prefix (f : Nat → Rat) (N : Nat) :
    ∃ B : Rat, ∀ n, n ≤ N → (f n).abs ≤ B := by
  induction N with
  | zero =>
    refine ⟨(f 0).abs, fun n hn => ?_⟩
    have : n = 0 := by omega
    subst this
    exact Rat.le_refl
```

Any finitely many terms f(0), …, f(N) have a common bound B. (This needs nothing about f.) The proof is by induction on N.

For N = 0, take B = |f(0)|. The only n ≤ 0 is 0; `subst this` replaces n by 0 everywhere.

```lean
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    -- The new bound is the larger of the old one and the new term.
    have larger : ∃ C : Rat, B ≤ C ∧ (f (N + 1)).abs ≤ C := by
      cases Rat.le_total (a := B) (b := (f (N + 1)).abs) with
      | inl h => exact ⟨_, h, Rat.le_refl⟩
      | inr h => exact ⟨B, Rat.le_refl, h⟩
    obtain ⟨C, hBC, hfC⟩ := larger
    refine ⟨C, fun n hn => ?_⟩
    by_cases h : n ≤ N
    · exact Rat.le_trans (hB n h) hBC
    · have : n = N + 1 := by omega
      subst this
      exact hfC
```

For the step, `ih` gives a bound B for the terms up to N.

- `larger`: there is a C that is at least B and at least |f(N+1)|. It is whichever of the two is bigger (`Rat.le_total` compares them).
- For n ≤ N the term is at most B ≤ C. Otherwise n = N + 1, and the term is at most C by choice.

```lean
namespace IsCauchy

theorem bounded {f : Nat → Rat} (hf : IsCauchy f) :
    ∃ B : Rat, 0 < B ∧ ∀ n, (f n).abs ≤ B := by
  -- From `N` on, every term is within `1` of `f N`.
  obtain ⟨N, hN⟩ := hf 1 (by decide)
  obtain ⟨B, hB⟩ := bounded_prefix f N
  have hBN := hB N (Nat.le_refl N)
  have hN0 : 0 ≤ (f N).abs := Rat.abs_nonneg
  refine ⟨B + 1, by grind, fun n => ?_⟩
  by_cases h : n ≤ N
  · have := hB n h
    grind
  · have h1 := hN n N (by omega) (Nat.le_refl N)
    have h2 := Rat.abs_add_le (f n - f N) (f N)
    have e : f n - f N + f N = f n := by grind
    rw [e] at h2
    grind
```

`IsCauchy.bounded`: a Cauchy sequence has a bound B > 0 valid for all terms.

- Take N for the tolerance 1. `by decide` checks that 0 < 1.
- B bounds the terms up to N. The new bound is B + 1. It is positive because B ≥ |f(N)| ≥ 0.
- If n ≤ N, then |f(n)| ≤ B.
- If n > N, then |f(n) − f(N)| < 1, so |f(n)| ≤ |f(n) − f(N)| + |f(N)| < 1 + B.

Being in the namespace `IsCauchy`, this theorem can be written `hf.bounded` for `hf : IsCauchy f`.

### Cauchy sequences are closed under the operations

```lean
theorem const (q : Rat) : IsCauchy (fun _ => q) := by
  intro ε hε
  refine ⟨0, fun _ _ _ _ => ?_⟩
  have e : q - q = 0 := by grind
  rw [e, Rat.abs_zero]
  exact hε
```

A constant sequence is Cauchy: |q − q| = 0 < ε.

```lean
theorem neg {f : Nat → Rat} (hf : IsCauchy f) : IsCauchy (fun n => -f n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  have e : -f m - -f n = -(f m - f n) := by grind
  rw [e, Rat.abs_neg]
  exact hN m n hm hn
```

If f is Cauchy, so is −f: (−f(m)) − (−f(n)) = −(f(m) − f(n)), which has the same absolute value.

```lean
theorem add {f g : Nat → Rat} (hf : IsCauchy f) (hg : IsCauchy g) :
    IsCauchy (fun n => f n + g n) := by
  intro ε hε
  have half : 0 < ε / 2 := by grind
  obtain ⟨N, hN⟩ := hf (ε / 2) half
  obtain ⟨M, hM⟩ := hg (ε / 2) half
  refine ⟨max N M, fun m n hm hn => ?_⟩
  have h1 := hN m n (by omega) (by omega)
  have h2 := hM m n (by omega) (by omega)
  have h3 := Rat.abs_add_le (f m - f n) (g m - g n)
  have e : f m - f n + (g m - g n) = f m + g m - (f n + g n) := by grind
  rw [e] at h3
  grind
```

The sum of two Cauchy sequences is Cauchy. As for null sequences, take each tolerance ε/2 and the larger index. The equation `e` regroups (f(m) − f(n)) + (g(m) − g(n)) as the difference of the sums, so that the triangle inequality applies to it.

```lean
theorem mul {f g : Nat → Rat} (hf : IsCauchy f) (hg : IsCauchy g) :
    IsCauchy (fun n => f n * g n) := by
  intro ε hε
  obtain ⟨A, hA, hfA⟩ := hf.bounded
  obtain ⟨B, hB, hgB⟩ := hg.bounded
  -- Each factor is made to vary little compared with the size of the other.
  obtain ⟨N, hN⟩ := hf (ε / (2 * B)) (div_two_mul_pos hε hB)
  obtain ⟨M, hM⟩ := hg (ε / (2 * A)) (div_two_mul_pos hε hA)
  refine ⟨max N M, fun m n hm hn => ?_⟩
  have h1 := abs_mul_lt_half hA (hfA m) (hM m n (by omega) (by omega))
  have h2 := abs_mul_lt_half hB (hgB n) (hN m n (by omega) (by omega))
  rw [Rat.mul_comm] at h2
  have h3 := Rat.abs_add_le (f m * (g m - g n)) ((f m - f n) * g n)
  have e : f m * (g m - g n) + (f m - f n) * g n = f m * g m - f n * g n := by grind
  rw [e] at h3
  grind
```

The product of two Cauchy sequences is Cauchy.

- A and B are bounds for f and g.
- N makes f vary by less than ε/(2B), and M makes g vary by less than ε/(2A).
- `h1`: |f(m)(g(m) − g(n))| < ε/2.
- `h2`: |g(n)(f(m) − f(n))| < ε/2, and `rw [Rat.mul_comm] at h2` swaps the two factors.
- `e` is the identity from the strategy, and the triangle inequality `h3` finishes.

```lean
end IsCauchy
```

Closes the namespace `IsCauchy`.

### Cauchy sequences as objects

```lean
/-! ### Cauchy sequences as objects -/

/-- A Cauchy sequence of rationals. -/
structure CauSeq where
  seq : Nat → Rat
  isCauchy : IsCauchy seq
```

A `CauSeq` bundles a sequence `seq` with a proof `isCauchy` that it is Cauchy. So `a.seq n` is the n-th term of `a`.

```lean
namespace CauSeq

/-- The sequence that is always `q`. -/
def const (q : Rat) : CauSeq := ⟨fun _ => q, IsCauchy.const q⟩

def add (a b : CauSeq) : CauSeq :=
  ⟨fun n => a.seq n + b.seq n, a.isCauchy.add b.isCauchy⟩

def neg (a : CauSeq) : CauSeq := ⟨fun n => -a.seq n, a.isCauchy.neg⟩

def mul (a b : CauSeq) : CauSeq :=
  ⟨fun n => a.seq n * b.seq n, a.isCauchy.mul b.isCauchy⟩
```

The constant sequence, and the sum, negative and product of sequences, term by term. Each is written `⟨terms, proof that they are Cauchy⟩`, and the proofs are the theorems just shown.

```lean
/-- Two sequences stand for the same number if their difference tends to zero. -/
def Equiv (a b : CauSeq) : Prop := TendsZero (fun n => a.seq n - b.seq n)
```

`Equiv a b`: the sequence a(n) − b(n) tends to zero. The pages write this a ~ b.

```lean
theorem equiv_of_seq_eq {a b : CauSeq} (h : ∀ n, a.seq n = b.seq n) : Equiv a b :=
  TendsZero.of_eq_zero fun n => by
    have := h n
    grind

theorem equiv_refl (a : CauSeq) : Equiv a a := equiv_of_seq_eq fun _ => rfl
```

Sequences with the same terms are equivalent, since their difference is 0 everywhere. So every sequence is equivalent to itself (`equiv_refl`).

```lean
theorem equiv_symm {a b : CauSeq} (h : Equiv a b) : Equiv b a := by
  have e : (fun n => b.seq n - a.seq n) = (fun n => -(a.seq n - b.seq n)) :=
    funext fun n => by grind
  unfold Equiv
  rw [e]
  exact TendsZero.neg h
```

Symmetry: b − a = −(a − b) term by term, and the negative of a null sequence is null. `unfold Equiv` shows the definition, and `rw [e]` replaces one sequence by the other.

```lean
theorem equiv_trans {a b c : CauSeq} (hab : Equiv a b) (hbc : Equiv b c) :
    Equiv a c := by
  have e : (fun n => a.seq n - c.seq n) =
      (fun n => (a.seq n - b.seq n) + (b.seq n - c.seq n)) :=
    funext fun n => by grind
  unfold Equiv
  rw [e]
  exact TendsZero.add hab hbc
```

Transitivity: a − c = (a − b) + (b − c), a sum of two null sequences.

```lean
instance setoid : Setoid CauSeq :=
  ⟨Equiv, ⟨equiv_refl, equiv_symm, equiv_trans⟩⟩
```

A `Setoid CauSeq` is an equivalence relation on Cauchy sequences, together with the proof that it is one. This registers `Equiv` with its three properties, which Lean needs in order to form the quotient in [Definition.lean](Definition.md).

### The operations respect equivalence

```lean
/-! The operations give equivalent results on equivalent sequences. -/

theorem add_equiv {a a' b b' : CauSeq} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (add a b) (add a' b') := by
  have e : (fun n => (add a b).seq n - (add a' b').seq n) =
      (fun n => (a.seq n - a'.seq n) + (b.seq n - b'.seq n)) :=
    funext fun n => by simp only [add]; grind
  unfold Equiv
  rw [e]
  exact TendsZero.add ha hb
```

If a ~ a′ and b ~ b′ then a + b ~ a′ + b′: the difference of the sums is (a − a′) + (b − b′). `simp only [add]` replaces `add` by its definition.

```lean
theorem neg_equiv {a a' : CauSeq} (ha : Equiv a a') : Equiv (neg a) (neg a') := by
  have e : (fun n => (neg a).seq n - (neg a').seq n) =
      (fun n => -(a.seq n - a'.seq n)) :=
    funext fun n => by simp only [neg]; grind
  unfold Equiv
  rw [e]
  exact TendsZero.neg ha
```

If a ~ a′ then −a ~ −a′.

```lean
theorem mul_equiv {a a' b b' : CauSeq} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (mul a b) (mul a' b') := by
  obtain ⟨A, hA, haA⟩ := a.isCauchy.bounded
  obtain ⟨B, hB, hbB⟩ := b'.isCauchy.bounded
  have e : (fun n => (mul a b).seq n - (mul a' b').seq n) =
      (fun n => a.seq n * (b.seq n - b'.seq n) + (a.seq n - a'.seq n) * b'.seq n) :=
    funext fun n => by simp only [mul]; grind
  unfold Equiv
  rw [e]
  exact TendsZero.add (TendsZero.bounded_mul hA haA hb)
    (TendsZero.mul_bounded hB ha hbB)
```

If a ~ a′ and b ~ b′ then ab ~ a′b′.

- A bounds a, and B bounds b′.
- `e` writes ab − a′b′ as a(b − b′) + (a − a′)b′.
- The first part is bounded times null (`bounded_mul`), the second null times bounded (`mul_bounded`), and their sum is null.

```lean
end CauSeq

end FromScratch
```

Closes the two namespaces.
