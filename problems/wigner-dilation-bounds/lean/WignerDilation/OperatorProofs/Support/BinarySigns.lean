import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic

/-! # Exact uniform first and second moments of binary signs -/

namespace WignerDilation.OperatorProofs.Support.BinarySigns

open scoped BigOperators

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The sign of a binary coordinate. -/
def sign (b : d → Bool) (a : d) : ℝ := if b a then 1 else -1

/-- Flipping one coordinate is a permutation of the actual binary cube. -/
def flip (a : d) : Equiv.Perm (d → Bool) :=
  Equiv.piCongrRight (fun i => if i = a then Equiv.boolNot else Equiv.refl Bool)

omit [Fintype d] in
@[simp] theorem sign_flip_same (a : d) (b : d → Bool) : sign (flip a b) a = -sign b a := by
  cases hb : b a <;> simp [sign, flip, Equiv.piCongrRight_apply, Equiv.boolNot, hb]

omit [Fintype d] in
@[simp] theorem sign_flip_ne (a c : d) (h : c ≠ a) (b : d → Bool) :
    sign (flip a b) c = sign b c := by
  simp [sign, flip, Equiv.piCongrRight_apply, h]

omit [Fintype d] [DecidableEq d] in
@[simp] theorem sign_sq (b : d → Bool) (a : d) : sign b a ^ 2 = 1 := by
  cases hb : b a <;> simp [sign, hb]

/-- Every coordinate has exactly zero uniform sign mean. -/
theorem sum_sign (a : d) : (∑ b : d → Bool, sign b a) = 0 := by
  have h := Equiv.sum_comp (flip a) (fun b => sign b a)
  simp only [sign_flip_same, Finset.sum_neg_distrib] at h
  linarith

/-- Distinct coordinates are orthogonal, while each diagonal second moment is one. -/
theorem sum_sign_product (a c : d) :
    (∑ b : d → Bool, sign b a * sign b c) =
      if a = c then (Fintype.card (d → Bool) : ℝ) else 0 := by
  by_cases h : a = c
  · subst c
    simp [← pow_two]
  · have hh := Equiv.sum_comp (flip a) (fun b => sign b a * sign b c)
    simp only [sign_flip_same, sign_flip_ne a c (Ne.symm h), neg_mul,
      Finset.sum_neg_distrib] at hh
    rw [if_neg h]
    linarith

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The mean of a vector-valued signed combination is zero. -/
theorem sum_combination (v : d → V) :
    (∑ b : d → Bool, ∑ a, sign b a • v a) = 0 := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_sign, zero_smul, Finset.sum_const_zero]

/-- A sign moment extracts exactly its own vector coefficient. -/
theorem sum_sign_combination (v : d → V) (a : d) :
    (∑ b : d → Bool, sign b a • (∑ c, sign b c • v c)) =
      (Fintype.card (d → Bool) : ℝ) • v a := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_sign_product, ite_smul, zero_smul]
  simp

/-- Binary marginals and first sign moments are equivalent once the total weight is one. -/
theorem marginal_sign_identity (W : (d → Bool) → V) (a : d) :
    (∑ b, sign b a • W b) = (2 : ℝ) • (∑ b, if b a then W b else 0) - ∑ b, W b := by
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases hb : b a <;> simp [sign, hb, two_smul ℝ]

end WignerDilation.OperatorProofs.Support.BinarySigns
