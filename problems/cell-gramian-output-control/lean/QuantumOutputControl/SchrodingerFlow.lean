import QuantumOutputControl.FundamentalSolution
import QuantumOutputControl.Quantum
import Mathlib.Analysis.Calculus.Deriv.Star

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The actual integral evolution starts at the identity. -/
theorem fundamental_initial {A : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (U : FundamentalSolution A a b) : U.sol a = 1 := by
  simpa using U.sol_eq a ⟨le_rfl, hab⟩

theorem fundamental_inverse_initial {A : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (U : FundamentalSolution A a b) : U.inv a = 1 := by
  simpa using U.inv_eq a ⟨le_rfl, hab⟩

/-- An integrable skew-adjoint generator has an actual unitary evolution. -/
theorem fundamental_unitary_of_skew_adjoint {A : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (U : FundamentalSolution A a b) (hA : ∀ᵐ t, t ∈ Icc a b → (A t)ᴴ = -A t) :
    ∀ t ∈ Icc a b, (U.sol t)ᴴ * U.sol t = 1 := by
  have hAc : AbsolutelyContinuousOnInterval (fun t ↦ (U.sol t)ᴴ) a b :=
    U.sol_absCont.clm_comp (starL' ℝ (A := Matrix n n ℂ)).toContinuousLinearMap
  have hprod := hAc.mul_ring U.sol_absCont
  have hd : ∀ᵐ t, t ∈ uIcc a b →
      HasDerivAt (fun s ↦ (U.sol s)ᴴ * U.sol s) 0 t := by
    filter_upwards [U.sol_hasDerivAt, hA] with t ht hst hmem
    rw [uIcc_of_le hab] at hmem
    have h := (ht hmem).star.mul (ht hmem)
    change HasDerivAt (fun s ↦ (U.sol s)ᴴ * U.sol s)
      ((-(A t * U.sol t))ᴴ * U.sol t + (U.sol t)ᴴ * (-(A t * U.sol t))) t at h
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hst hmem] at h
    rw [show -((U.sol t)ᴴ * -A t) * U.sol t + (U.sol t)ᴴ * -(A t * U.sol t) = 0 by
      noncomm_ring] at h
    exact h
  obtain ⟨c, hc⟩ := hprod.const_of_ae_hasDerivAt_zero hd
  have hc₀ : c = 1 := by
    have h := hc a left_mem_uIcc
    rw [fundamental_initial hab U, Matrix.conjTranspose_one, Matrix.one_mul] at h
    exact h.symm
  intro t ht
  have htu : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  exact (hc t htu).trans hc₀

/-- In a skew-adjoint evolution the actual inverse is the conjugate transpose. -/
theorem fundamental_inverse_eq_conjTranspose {A : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (U : FundamentalSolution A a b) (hA : ∀ᵐ t, t ∈ Icc a b → (A t)ᴴ = -A t)
    {t : ℝ} (ht : t ∈ Icc a b) : U.inv t = (U.sol t)ᴴ := by
  calc
    _ = ((U.sol t)ᴴ * U.sol t) * U.inv t := by
      rw [fundamental_unitary_of_skew_adjoint hab U hA t ht, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, U.sol_mul_inv t ht, Matrix.mul_one]

/-- A unitary propagator has operator norm at most one. -/
theorem fundamental_norm_le_one {A : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (U : FundamentalSolution A a b) (hA : ∀ᵐ t, t ∈ Icc a b → (A t)ᴴ = -A t)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖U.sol t‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (U.sol t)
  rw [fundamental_unitary_of_skew_adjoint hab U hA t ht, ← Matrix.diagonal_one,
    Matrix.l2_opNorm_diagonal] at h
  have h1 : ‖(1 : n → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i ↦ by simp)
  have hsq : ‖U.sol t‖ * ‖U.sol t‖ ≤ 1 := h.symm.trans_le h1
  nlinarith [norm_nonneg (U.sol t)]

end

end QuantumOutputControl
