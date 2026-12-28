/-
Cauchy sequences of rationals, the raw material for the real numbers: when two
of them count as the same, and why sums, negatives and products stay Cauchy.

Builds on `RatAbs.lean`.
-/
import FromScratch.Reals.RatAbs

namespace FromScratch

/-- The terms of `f` get and stay arbitrarily close to each other. -/
def IsCauchy (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → (f m - f n).abs < ε

/-- The terms of `f` get and stay arbitrarily close to zero. -/
def TendsZero (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → (f n).abs < ε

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

/-- The tolerance used for one factor of a product is positive. -/
theorem div_two_mul_pos {ε B : Rat} (hε : 0 < ε) (hB : 0 < B) : 0 < ε / (2 * B) := by
  rw [Rat.div_def]
  exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind))

/-! ### Sequences that tend to zero -/

namespace TendsZero

theorem of_eq_zero {f : Nat → Rat} (h : ∀ n, f n = 0) : TendsZero f := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  rw [h n, Rat.abs_zero]
  exact hε

theorem neg {f : Nat → Rat} (hf : TendsZero f) : TendsZero (fun n => -f n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Rat.abs_neg]
  exact hN n hn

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

/-- A bounded sequence times one that tends to zero tends to zero. -/
theorem bounded_mul {f g : Nat → Rat} {B : Rat} (hB : 0 < B)
    (hf : ∀ n, (f n).abs ≤ B) (hg : TendsZero g) :
    TendsZero (fun n => f n * g n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hg (ε / (2 * B)) (div_two_mul_pos hε hB)
  refine ⟨N, fun n hn => ?_⟩
  have h := abs_mul_lt_half hB (hf n) (hN n hn)
  grind

theorem mul_bounded {f g : Nat → Rat} {B : Rat} (hB : 0 < B)
    (hf : TendsZero f) (hg : ∀ n, (g n).abs ≤ B) :
    TendsZero (fun n => f n * g n) := by
  have swap : (fun n => f n * g n) = (fun n => g n * f n) :=
    funext fun n => Rat.mul_comm _ _
  rw [swap]
  exact bounded_mul hB hg hf

end TendsZero

/-! ### The tolerances `1, 1/2, 1/3, …` -/

/-- `reciprocal n` is `1 / (n + 1)`: never zero, but tending to it. -/
def reciprocal (n : Nat) : Rat := 1 / ((n : Rat) + 1)

theorem reciprocal_pos (n : Nat) : 0 < reciprocal n := by
  have : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
  unfold reciprocal
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (by grind)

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
  rw [Rat.abs_of_nonneg (Rat.le_of_lt (reciprocal_pos n))]
  apply Rat.lt_of_mul_lt_mul_right (c := (n : Rat) + 1) _ (Rat.le_of_lt hn0)
  have cancel_n : reciprocal n * ((n : Rat) + 1) = 1 := Rat.div_mul_cancel (by grind)
  have cancel_ε : 1 / ε * ε = 1 := Rat.div_mul_cancel (by grind)
  have larger : 1 / ε < (n : Rat) + 1 := by grind
  have := Rat.mul_lt_mul_of_pos_left larger hε
  grind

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

theorem const (q : Rat) : IsCauchy (fun _ => q) := by
  intro ε hε
  refine ⟨0, fun _ _ _ _ => ?_⟩
  have e : q - q = 0 := by grind
  rw [e, Rat.abs_zero]
  exact hε

theorem neg {f : Nat → Rat} (hf : IsCauchy f) : IsCauchy (fun n => -f n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  have e : -f m - -f n = -(f m - f n) := by grind
  rw [e, Rat.abs_neg]
  exact hN m n hm hn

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

end IsCauchy

/-! ### Cauchy sequences as objects -/

/-- A Cauchy sequence of rationals. -/
structure CauSeq where
  seq : Nat → Rat
  isCauchy : IsCauchy seq

namespace CauSeq

/-- The sequence that is always `q`. -/
def const (q : Rat) : CauSeq := ⟨fun _ => q, IsCauchy.const q⟩

def add (a b : CauSeq) : CauSeq :=
  ⟨fun n => a.seq n + b.seq n, a.isCauchy.add b.isCauchy⟩

def neg (a : CauSeq) : CauSeq := ⟨fun n => -a.seq n, a.isCauchy.neg⟩

def mul (a b : CauSeq) : CauSeq :=
  ⟨fun n => a.seq n * b.seq n, a.isCauchy.mul b.isCauchy⟩

/-- Two sequences stand for the same number if their difference tends to zero. -/
def Equiv (a b : CauSeq) : Prop := TendsZero (fun n => a.seq n - b.seq n)

theorem equiv_of_seq_eq {a b : CauSeq} (h : ∀ n, a.seq n = b.seq n) : Equiv a b :=
  TendsZero.of_eq_zero fun n => by
    have := h n
    grind

theorem equiv_refl (a : CauSeq) : Equiv a a := equiv_of_seq_eq fun _ => rfl

theorem equiv_symm {a b : CauSeq} (h : Equiv a b) : Equiv b a := by
  have e : (fun n => b.seq n - a.seq n) = (fun n => -(a.seq n - b.seq n)) :=
    funext fun n => by grind
  unfold Equiv
  rw [e]
  exact TendsZero.neg h

theorem equiv_trans {a b c : CauSeq} (hab : Equiv a b) (hbc : Equiv b c) :
    Equiv a c := by
  have e : (fun n => a.seq n - c.seq n) =
      (fun n => (a.seq n - b.seq n) + (b.seq n - c.seq n)) :=
    funext fun n => by grind
  unfold Equiv
  rw [e]
  exact TendsZero.add hab hbc

instance setoid : Setoid CauSeq :=
  ⟨Equiv, ⟨equiv_refl, equiv_symm, equiv_trans⟩⟩

/-! The operations give equivalent results on equivalent sequences. -/

theorem add_equiv {a a' b b' : CauSeq} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (add a b) (add a' b') := by
  have e : (fun n => (add a b).seq n - (add a' b').seq n) =
      (fun n => (a.seq n - a'.seq n) + (b.seq n - b'.seq n)) :=
    funext fun n => by simp only [add]; grind
  unfold Equiv
  rw [e]
  exact TendsZero.add ha hb

theorem neg_equiv {a a' : CauSeq} (ha : Equiv a a') : Equiv (neg a) (neg a') := by
  have e : (fun n => (neg a).seq n - (neg a').seq n) =
      (fun n => -(a.seq n - a'.seq n)) :=
    funext fun n => by simp only [neg]; grind
  unfold Equiv
  rw [e]
  exact TendsZero.neg ha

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

end CauSeq

end FromScratch
