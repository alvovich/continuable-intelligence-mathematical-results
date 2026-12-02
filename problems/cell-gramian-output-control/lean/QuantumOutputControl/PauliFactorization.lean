import QuantumOutputControl.ObservableInvariant

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Interval Kronecker

noncomputable section

private def tensorIdentity : Matrix PairQubit PairQubit ℂ →L[ℝ]
    Matrix TripleQubit TripleQubit ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M ↦ M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    map_add' := fun A B ↦ Matrix.add_kronecker A B _
    map_smul' := fun r A ↦ Matrix.smul_kronecker r A _ }

private theorem tensorIdentity_mul (A B : Matrix PairQubit PairQubit ℂ) :
    tensorIdentity (A * B) = tensorIdentity A * tensorIdentity B := by
  change (A * B) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The actual integral evolution on the full system is the tensor extension of the
two-qubit evolution whenever the coefficient acts on only those factors. -/
theorem actual_tensor_propagator_factorization {A : ℝ → Matrix PairQubit PairQubit ℂ}
    {T : ℝ} (hT : 0 ≤ T) (X : FundamentalSolution A 0 T)
    (Y : FundamentalSolution (fun t ↦ tensorIdentity (A t)) 0 T) :
    ∀ t ∈ Icc 0 T, Y.sol t = X.sol t ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let Z (t : ℝ) := tensorIdentity (X.sol t)
  have hz : AbsolutelyContinuousOnInterval Z 0 T := X.sol_absCont.clm_comp tensorIdentity
  have hG := Y.inv_absCont.mul_ring hz
  have hd : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (fun s ↦ Y.inv s * Z s) 0 t := by
    filter_upwards [X.sol_hasDerivAt, Y.inv_hasDerivAt] with t hx hy ht
    rw [uIcc_of_le hT] at ht
    have htx : HasDerivAt Z (tensorIdentity (-(A t * X.sol t))) t :=
      tensorIdentity.hasFDerivAt.comp_hasDerivAt t (hx ht)
    rw [map_neg, tensorIdentity_mul] at htx
    have hyt := (hy ht).mul htx
    change HasDerivAt (fun s ↦ Y.inv s * Z s)
      (Y.inv t * tensorIdentity (A t) * Z t + Y.inv t * -(tensorIdentity (A t) * Z t)) t at hyt
    rw [show Y.inv t * tensorIdentity (A t) * Z t +
        Y.inv t * -(tensorIdentity (A t) * Z t) = 0 by noncomm_ring] at hyt
    exact hyt
  obtain ⟨c, hc⟩ := hG.const_of_ae_hasDerivAt_zero hd
  have hZ0 : Z 0 = 1 := by
    change tensorIdentity (X.sol 0) = 1
    rw [fundamental_initial hT X]
    exact Matrix.one_kronecker_one
  have hc₀ : c = 1 := by
    have hh := hc 0 left_mem_uIcc
    rw [fundamental_inverse_initial hT Y, hZ0, Matrix.one_mul] at hh
    exact hh.symm
  intro t ht
  have hI := (hc t (by rwa [uIcc_of_le hT])).trans hc₀
  calc
    Y.sol t = Y.sol t * (Y.inv t * Z t) := by rw [hI, Matrix.mul_one]
    _ = Z t := by rw [← Matrix.mul_assoc, Y.sol_mul_inv t ht, Matrix.one_mul]

private theorem cast_tensor_evolution_sol
    {A B : ℝ → Matrix TripleQubit TripleQubit ℂ} {T : ℝ}
    (h : A = B) (X : FundamentalSolution A 0 T) :
    (h ▸ X : FundamentalSolution B 0 T).sol = X.sol := by
  subst B
  rfl

/-- Factorization for the literal two retained controls in the Pauli example. -/
theorem two_channel_literal_factorization {T : ℝ} (hT : 0 ≤ T) (u v : ℝ → ℝ)
    (hI : IntervalIntegrable (fun t ↦ Complex.I • retainedHamiltonian (u t) (v t)) volume 0 T)
    (Y : FundamentalSolution
      (fun t ↦ Complex.I • (retainedHamiltonian (u t) (v t) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 T) :
    ∃ X : FundamentalSolution (fun t ↦ Complex.I • retainedHamiltonian (u t) (v t)) 0 T,
      ∀ t ∈ Icc 0 T, Y.sol t = X.sol t ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨X⟩ := exists_fundamentalSolution hT hI
  have hCoeff : (fun t ↦ Complex.I • (retainedHamiltonian (u t) (v t) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
      fun t ↦ tensorIdentity (Complex.I • retainedHamiltonian (u t) (v t)) := by
    funext t
    change _ = (Complex.I • retainedHamiltonian (u t) (v t)) ⊗ₖ _
    exact (Matrix.smul_kronecker Complex.I _ _).symm
  let Z : FundamentalSolution (fun t ↦ tensorIdentity
    (Complex.I • retainedHamiltonian (u t) (v t))) 0 T := hCoeff ▸ Y
  have hZ : Z.sol = Y.sol := cast_tensor_evolution_sol hCoeff Y
  refine ⟨X, fun t ht ↦ (congrFun hZ t).symm.trans ?_⟩
  exact actual_tensor_propagator_factorization hT X Z t ht

/-- Square-integrable real amplitudes give the actual tensor factorization without a
separate integrability assumption on the matrix coefficient. -/
theorem two_channel_l2_factorization {T : ℝ} (hT : 0 ≤ T) (u v : ℝ → ℝ)
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T)))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T)))
    (Y : FundamentalSolution
      (fun t ↦ Complex.I • (retainedHamiltonian (u t) (v t) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 T) :
    ∃ X : FundamentalSolution (fun t ↦ Complex.I • retainedHamiltonian (u t) (v t)) 0 T,
      ∀ t ∈ Icc 0 T, Y.sol t = X.sol t ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply two_channel_literal_factorization hT u v _ Y
  have hI : IntervalIntegrable (fun t ↦ retainedHamiltonian (u t) (v t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, IntegrableOn]
    have hu' := (hu.integrable one_le_two).smul_const (pauliY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    have hv' := (hv.integrable one_le_two).smul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliY)
    exact ((integrable_const (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ)).add hu').add hv'
  exact hI.smul Complex.I

end

end QuantumOutputControl
