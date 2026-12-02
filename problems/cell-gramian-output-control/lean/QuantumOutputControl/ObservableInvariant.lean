import QuantumOutputControl.Expectations
import QuantumOutputControl.Witness

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral
open scoped Matrix.Norms.L2Operator Interval Kronecker

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An observable commuting almost everywhere with the generator is preserved by the
actual integral evolution, without a premise on the form of the propagator. -/
theorem fundamental_preserves_commuting_observable {A : ℝ → Matrix n n ℂ} {a b : ℝ}
    (hab : a ≤ b) (U : FundamentalSolution A a b)
    (hA : ∀ᵐ t, t ∈ Icc a b → (A t)ᴴ = -A t) (O : Matrix n n ℂ)
    (hO : ∀ᵐ t, t ∈ Icc a b → A t * O = O * A t) :
    ∀ t ∈ Icc a b, (U.sol t)ᴴ * O * U.sol t = O := by
  let B (t : ℝ) := (U.sol t)ᴴ * O
  have hAc : AbsolutelyContinuousOnInterval (fun t ↦ (U.sol t)ᴴ) a b :=
    U.sol_absCont.clm_comp (starL' ℝ (A := Matrix n n ℂ)).toContinuousLinearMap
  have hB : AbsolutelyContinuousOnInterval B a b :=
    hAc.clm_comp ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip O)
  have hP := hB.mul_ring U.sol_absCont
  have hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun s ↦ B s * U.sol s) 0 t := by
    filter_upwards [U.sol_hasDerivAt, hA, hO] with t hu ha ho ht
    rw [uIcc_of_le hab] at ht
    have hDer := (hu ht).star.mul (hasDerivAt_const t O)
    change HasDerivAt B ((-(A t * U.sol t))ᴴ * O + (U.sol t)ᴴ * 0) t at hDer
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, ha ht, Matrix.mul_neg, neg_neg,
      Matrix.mul_zero, add_zero] at hDer
    have hp := hDer.mul (hu ht)
    have he : (U.sol t)ᴴ * A t * O * U.sol t + B t * -(A t * U.sol t) = 0 := by
      change (U.sol t)ᴴ * A t * O * U.sol t + ((U.sol t)ᴴ * O) * -(A t * U.sol t) = 0
      calc
        _ = (U.sol t)ᴴ * (A t * O - O * A t) * U.sol t := by noncomm_ring
        _ = _ := by rw [ho ht, sub_self, Matrix.mul_zero, Matrix.zero_mul]
    rw [he] at hp
    exact hp
  obtain ⟨v, hv⟩ := hP.const_of_ae_hasDerivAt_zero hd
  have hi := hv a left_mem_uIcc
  have hv₀ : v = O := by
    simpa only [B, fundamental_initial hab U, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one] using hi.symm
  intro t ht
  exact (hv t (by rwa [uIcc_of_le hab])).trans hv₀

/-- The missing third-qubit observable is invariant along the actual two-channel trajectory. -/
theorem two_channel_actual_observable_invariant {T : ℝ} (hT : 0 ≤ T)
    (u v : ℝ → ℝ)
    (U : FundamentalSolution
      (fun t ↦ Complex.I • (retainedHamiltonian (u t) (v t) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 T)
    (h : ∀ᵐ t, t ∈ Icc 0 T →
      (retainedHamiltonian (u t) (v t) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
        retainedHamiltonian (u t) (v t) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∀ t ∈ Icc 0 T, (U.sol t)ᴴ * missingOutput * U.sol t = missingOutput := by
  apply fundamental_preserves_commuting_observable hT U (schrodinger_coefficient_skew h)
  exact Eventually.of_forall fun t _ ↦ by
    rw [Matrix.smul_mul, Matrix.mul_smul, retained_hamiltonian_commutes]

private theorem pauliY_hermitian : pauliYᴴ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY]

private theorem pauliZ_hermitian : pauliZᴴ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

/-- The literal retained-channel Hamiltonian is Hermitian for all real amplitudes. -/
theorem retained_hamiltonian_hermitian (u v : ℝ) :
    (retainedHamiltonian u v ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      retainedHamiltonian u v ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [retainedHamiltonian, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, pauliY_hermitian, pauliZ_hermitian]

/-- The actual integral trajectory preserves the missing output for all real control functions
for which the original integrable evolution is defined. -/
theorem real_two_channel_actual_observable_invariant {T : ℝ} (hT : 0 ≤ T) (u v : ℝ → ℝ)
    (U : FundamentalSolution
      (fun t ↦ Complex.I • (retainedHamiltonian (u t) (v t) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 T) :
    ∀ t ∈ Icc 0 T, (U.sol t)ᴴ * missingOutput * U.sol t = missingOutput :=
  two_channel_actual_observable_invariant hT u v U
    (Eventually.of_forall fun t _ ↦ retained_hamiltonian_hermitian (u t) (v t))

end

end QuantumOutputControl
