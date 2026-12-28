/-
The real numbers: Cauchy sequences of rationals, up to "the difference tends
to zero". They form a commutative ring containing a copy of the rationals.

Builds on `Cauchy.lean` and `Algebra/CommRing.lean`.
-/
import FromScratch.Algebra.CommRing
import FromScratch.Reals.Cauchy

namespace FromScratch

/-- A real number. -/
def Real : Type := Quotient CauSeq.setoid

namespace Real

/-- The real number that a Cauchy sequence stands for. -/
def mk (a : CauSeq) : Real := Quotient.mk CauSeq.setoid a

/-- Equivalent sequences give the same real number. -/
theorem sound {a b : CauSeq} (h : CauSeq.Equiv a b) : mk a = mk b :=
  Quotient.sound h

/-- Only equivalent sequences give the same real number. -/
theorem exact {a b : CauSeq} (h : mk a = mk b) : CauSeq.Equiv a b :=
  Quotient.exact h

/-- The rationals inside the reals. -/
def ofRat (q : Rat) : Real := mk (CauSeq.const q)

instance : Zero Real := ⟨ofRat 0⟩
instance : One Real := ⟨ofRat 1⟩

instance : Add Real :=
  ⟨Quotient.lift₂ (s₁ := CauSeq.setoid) (s₂ := CauSeq.setoid)
    (fun a b => mk (a.add b))
    (fun _ _ _ _ ha hb => sound (CauSeq.add_equiv ha hb))⟩

instance : Neg Real :=
  ⟨Quotient.lift (s := CauSeq.setoid) (fun a => mk a.neg)
    (fun _ _ ha => sound (CauSeq.neg_equiv ha))⟩

instance : Mul Real :=
  ⟨Quotient.lift₂ (s₁ := CauSeq.setoid) (s₂ := CauSeq.setoid)
    (fun a b => mk (a.mul b))
    (fun _ _ _ _ ha hb => sound (CauSeq.mul_equiv ha hb))⟩

instance : Sub Real := ⟨fun x y => x + -y⟩

/-- To show two sequences give the same real, it is enough that they agree
term by term. -/
theorem mk_congr {a b : CauSeq} (h : ∀ n, a.seq n = b.seq n) : mk a = mk b :=
  sound (CauSeq.equiv_of_seq_eq h)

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

/-! ### The embedding of the rationals keeps the ring structure -/

theorem ofRat_zero : ofRat 0 = 0 := rfl

theorem ofRat_one : ofRat 1 = 1 := rfl

theorem ofRat_add (p q : Rat) : ofRat (p + q) = ofRat p + ofRat q :=
  mk_congr fun _ => rfl

theorem ofRat_mul (p q : Rat) : ofRat (p * q) = ofRat p * ofRat q :=
  mk_congr fun _ => rfl

theorem ofRat_neg (q : Rat) : ofRat (-q) = -ofRat q :=
  mk_congr fun _ => rfl

theorem ofRat_sub (p q : Rat) : ofRat (p - q) = ofRat p - ofRat q :=
  mk_congr fun _ => Rat.sub_eq_add_neg p q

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

theorem zero_ne_one : (0 : Real) ≠ 1 := by
  intro h
  exact absurd (ofRat_injective (p := 0) (q := 1) h) (by decide)

end Real

end FromScratch
