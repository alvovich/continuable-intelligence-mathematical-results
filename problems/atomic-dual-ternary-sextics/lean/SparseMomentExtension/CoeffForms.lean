import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Real.Basic

/-! # Coefficients of a polynomial with distinct exponents -/

open MvPolynomial
open scoped BigOperators

namespace SparseMomentExtension

variable {κ : Type*}

/-- Assemble a polynomial from finitely many distinct exponent coefficients. -/
noncomputable def polynomialOf {I : Type*} [Fintype I] (exp : I → κ →₀ ℕ) :
    (I → ℝ) →ₗ[ℝ] MvPolynomial κ ℝ where
  toFun c := ∑ i, monomial (exp i) (c i)
  map_add' a b := by simp [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a b := by simp [Pi.smul_apply, Finset.smul_sum, smul_monomial]

theorem polynomialOf_coeff {I : Type*} [Fintype I] (exp : I → κ →₀ ℕ)
    (hexp : Function.Injective exp) (c : I → ℝ) (i : I) :
    coeff (exp i) (polynomialOf exp c) = c i := by
  classical
  change coeff (exp i) (∑ j, monomial (exp j) (c j)) = c i
  rw [coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hune : exp j ≠ exp i := fun he ↦ hj (hexp he)
    simp [coeff_monomial, hune]
  · simp

end SparseMomentExtension
