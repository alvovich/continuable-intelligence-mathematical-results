import RealAlgebraicEffective.AlgebraicCode
import RealAlgebraicEffective.CompiledDecision
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Data.Quot

/-! # An executable extensional coefficient field

Quotient operations act on the supplied finite code directly. No representative is chosen.
Only the real-valued interpretation is noncomputable; data decisions use rational QE.
-/

namespace RealAlgebraicEffective.AlgebraicField
open AlgebraicCode

instance codeSetoid : Setoid Code where
  r a b := value a = value b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev Carrier := Quotient codeSetoid

def ofCode (a : Code) : Carrier := ⟦a⟧
noncomputable def real : Carrier → ℝ := Quotient.lift value (fun _ _ h => h)

theorem real_ofCode (a : Code) : real (ofCode a) = value a := rfl

theorem real_injective : Function.Injective real := by
  intro a b
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  intro h
  exact Quotient.sound (show value _ = value _ from h)

def rational (q : ℚ) : Carrier := ofCode (AlgebraicCode.rational q)

theorem real_rational (q : ℚ) : real (rational q) = (q : ℝ) := value_rational q

instance : Zero Carrier := ⟨rational 0⟩
instance : One Carrier := ⟨rational 1⟩
instance : Add Carrier := ⟨Quotient.map₂ AlgebraicCode.add (by
  intro a b hab c d hcd
  change value (AlgebraicCode.add a c) = value (AlgebraicCode.add b d)
  change value a = value b at hab
  change value c = value d at hcd
  simp only [value_add, hab, hcd])⟩
instance : Mul Carrier := ⟨Quotient.map₂ AlgebraicCode.mul (by
  intro a b hab c d hcd
  change value (AlgebraicCode.mul a c) = value (AlgebraicCode.mul b d)
  change value a = value b at hab
  change value c = value d at hcd
  simp only [value_mul, hab, hcd])⟩
instance : Neg Carrier := ⟨Quotient.map AlgebraicCode.neg (by
  intro a b hab
  change value (AlgebraicCode.neg a) = value (AlgebraicCode.neg b)
  simpa only [value_neg] using congrArg Neg.neg hab)⟩
instance : Inv Carrier := ⟨Quotient.map AlgebraicCode.inv (by
  intro a b hab
  change value (AlgebraicCode.inv a) = value (AlgebraicCode.inv b)
  simpa only [value_inv] using congrArg Inv.inv hab)⟩
instance : Sub Carrier := ⟨fun a b => a + -b⟩
instance : NatCast Carrier := ⟨fun n => rational (n : ℚ)⟩
instance : IntCast Carrier := ⟨fun n => rational (n : ℚ)⟩
instance : SMul ℕ Carrier := ⟨nsmulRec⟩
instance : SMul ℤ Carrier := ⟨zsmulRec⟩
instance : Pow Carrier ℕ := ⟨fun a n => npowRec n a⟩

@[simp] theorem real_zero : real 0 = 0 := by exact_mod_cast real_rational 0
@[simp] theorem real_one : real 1 = 1 := by exact_mod_cast real_rational 1
@[simp] theorem real_add (a b : Carrier) : real (a + b) = real a + real b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact value_add _ _
@[simp] theorem real_mul (a b : Carrier) : real (a * b) = real a * real b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact value_mul _ _
@[simp] theorem real_neg (a : Carrier) : real (-a) = -real a := by
  induction a using Quotient.inductionOn
  exact value_neg _
@[simp] theorem real_inv (a : Carrier) : real a⁻¹ = (real a)⁻¹ := by
  induction a using Quotient.inductionOn
  exact value_inv _
@[simp] theorem real_sub (a b : Carrier) : real (a - b) = real a - real b := by
  change real (a + -b) = _
  rw [real_add, real_neg, sub_eq_add_neg]
@[simp] theorem real_natCast (n : ℕ) : real (n : Carrier) = (n : ℝ) := by
  exact_mod_cast real_rational (n : ℚ)
@[simp] theorem real_intCast (n : ℤ) : real (n : Carrier) = (n : ℝ) := by
  exact_mod_cast real_rational (n : ℚ)

theorem real_nsmul (n : ℕ) (a : Carrier) : real (n • a) = n • real a := by
  change real (nsmulRec n a) = _
  induction n with
  | zero => exact real_zero
  | succ n ih => simp only [nsmulRec, real_add, ih, succ_nsmul]

theorem real_zsmul (n : ℤ) (a : Carrier) : real (n • a) = n • real a := by
  cases n with
  | ofNat n => exact real_nsmul n a
  | negSucc n =>
    change real (-nsmulRec (n + 1) a) = _
    rw [real_neg, negSucc_zsmul]
    exact congrArg Neg.neg (real_nsmul (n + 1) a)

theorem real_pow (a : Carrier) (n : ℕ) : real (a ^ n) = real a ^ n := by
  change real (npowRec n a) = _
  induction n with
  | zero => exact real_one
  | succ n ih => simp only [npowRec, real_mul, ih, pow_succ]

instance : CommRing Carrier where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  natCast := fun n => rational (n : ℚ)
  intCast := fun n => rational (n : ℚ)
  add_assoc a b c := real_injective (by simp only [real_add, add_assoc])
  zero_add a := real_injective (by simp only [real_add, real_zero, zero_add])
  add_zero a := real_injective (by simp only [real_add, real_zero, add_zero])
  add_comm a b := real_injective (by simp only [real_add, add_comm])
  mul_assoc a b c := real_injective (by simp only [real_mul, mul_assoc])
  one_mul a := real_injective (by simp only [real_mul, real_one, one_mul])
  mul_one a := real_injective (by simp only [real_mul, real_one, mul_one])
  mul_comm a b := real_injective (by simp only [real_mul, mul_comm])
  zero_mul a := real_injective (by simp only [real_mul, real_zero, zero_mul])
  mul_zero a := real_injective (by simp only [real_mul, real_zero, mul_zero])
  left_distrib a b c := real_injective (by simp only [real_add, real_mul, mul_add])
  right_distrib a b c := real_injective (by simp only [real_add, real_mul, add_mul])
  neg_add_cancel a := real_injective (by simp only [real_add, real_neg, real_zero, neg_add_cancel])
  natCast_zero := real_injective (by simp [real_rational])
  natCast_succ n := real_injective (by simp [real_rational])
  intCast_ofNat n := real_injective (by simp [real_rational])
  intCast_negSucc n := real_injective (by simp [real_rational])

instance : Nontrivial Carrier := ⟨⟨0, 1, fun h => by
  have := congrArg real h
  simp only [real_zero, real_one, zero_ne_one] at this⟩⟩

instance : CharZero Carrier := ⟨fun m n h => by
  have he := congrArg real h
  simpa only [real_natCast, Nat.cast_inj] using he⟩

instance : Field Carrier where
  __ := (inferInstance : CommRing Carrier)
  __ := (inferInstance : Nontrivial Carrier)
  inv := Inv.inv
  mul_inv_cancel a ha := real_injective <| by
    rw [real_mul, real_inv, real_one]
    exact mul_inv_cancel₀ (fun h => ha (real_injective (h.trans real_zero.symm)))
  inv_zero := real_injective <| by rw [real_inv, real_zero, inv_zero]
  nnqsmul := _
  qsmul := _

def equalBool : Carrier → Carrier → Bool := Quotient.lift₂ AlgebraicCode.equal (by
  intro a b c d hab hcd
  apply Bool.eq_iff_iff.mpr
  simp only [equal_correct]
  exact congrArg₂ Eq hab hcd |>.to_iff)

def lessBool : Carrier → Carrier → Bool := Quotient.lift₂ AlgebraicCode.less (by
  intro a b c d hab hcd
  apply Bool.eq_iff_iff.mpr
  simp only [less_correct]
  exact congrArg₂ LT.lt hab hcd |>.to_iff)

theorem equalBool_correct (a b : Carrier) : equalBool a b = true ↔ a = b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact (equal_correct _ _).trans
    ⟨fun h => Quotient.sound (show value _ = value _ from h), fun h => Quotient.exact h⟩

theorem lessBool_correct (a b : Carrier) : lessBool a b = true ↔ real a < real b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact less_correct _ _

instance : DecidableEq Carrier := fun a b =>
  if h : equalBool a b = true then isTrue ((equalBool_correct a b).mp h)
  else isFalse (fun he => h ((equalBool_correct a b).mpr he))
instance : LE Carrier := ⟨fun a b => lessBool b a = false⟩
instance : LT Carrier := ⟨fun a b => lessBool a b = true⟩
instance : DecidableLE Carrier := fun _ _ => inferInstanceAs (Decidable (_ = false))
instance : DecidableLT Carrier := fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem real_le (a b : Carrier) : real a ≤ real b ↔ a ≤ b := by
  change _ ↔ lessBool b a = false
  rw [← Bool.not_eq_true, lessBool_correct, not_lt]
theorem real_lt (a b : Carrier) : real a < real b ↔ a < b := (lessBool_correct a b).symm

instance : LinearOrder Carrier where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl a := (real_le a a).mp le_rfl
  le_trans a b c hab hbc := (real_le a c).mp (le_trans ((real_le _ _).mpr hab)
    ((real_le _ _).mpr hbc))
  le_antisymm a b hab hba := real_injective (le_antisymm ((real_le _ _).mpr hab)
    ((real_le _ _).mpr hba))
  lt_iff_le_not_ge a b := by
    rw [← real_lt, ← real_le, ← real_le]
    exact lt_iff_le_not_ge
  le_total a b := (le_total (real a) (real b)).imp ((real_le _ _).mp) ((real_le _ _).mp)
  toDecidableLE := inferInstance
  toDecidableEq := inferInstance
  toDecidableLT := inferInstance

noncomputable def embedding : Carrier →+* ℝ where
  toFun := real
  map_zero' := real_zero
  map_one' := real_one
  map_add' := real_add
  map_mul' := real_mul

theorem embedding_strictMono : StrictMono embedding := fun _ _ h => (real_lt _ _).mpr h

noncomputable instance : Algebra Carrier ℝ := embedding.toAlgebra

theorem algebraMap_strictMono : StrictMono (algebraMap Carrier ℝ) := embedding_strictMono

/-- The accepted arbitrary-input QE now consumes this computed coefficient field. -/
theorem decision_correct {n : ℕ} (p : CompiledInput.FormulaInput Carrier n) (x : Fin n → Carrier) :
    p.decideExact x = some true ↔ p.raw.meaning.Holds (real ∘ x) :=
  p.decideExact_correct algebraMap_strictMono x

end RealAlgebraicEffective.AlgebraicField
